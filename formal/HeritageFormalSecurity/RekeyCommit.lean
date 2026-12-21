/-!
# P07 in Heritage 1.0: rekey with two commit points, repeated and concurrent rotations

Abstract model. Base: two commit points, with the complete-candidate rule,
early Share A, Level 2 during a key rotation with its rollback rule (RLB), and
abort cleanup. Lifecycle facts of the deployed design: K's states run from
the prepared candidate through K's activation and K's record of the database
switch to the commit;
activation requires a proposed generation equal to the active one plus one;
the database saga moves forward only, and each of its transitions except
the safety hold consumes K's exact signed receipt for it.

Two stores keep a current generation: K and the Heritage database.

Steps and guards in the model:
- K: one rotation at a time per owner (`pending`); activation once per
  rotation and only for active + 1.
- K's receipt (`kaReceipt`): K records the database switch for the rotation
  (`kaHAct`) and issues its receipt (`rcpt`). The client asks for it once the
  database holds the candidate with its Share A (receipt request).
- The database switch (`dbActivate`) is a separate step: it consumes the
  receipt and reads nothing of K's state. The receipt can be lost before it
  is applied (`lose`: the device holding it is lost).
- After K's activation the database neither drops nor replaces its candidate
  (forward-only saga, one operation per owner): `dbPrepare` and `abort` take
  effect only before it. Abort ends the rotation (abort cleanup).
- K serves Level 2 for the active generation and, while a rotation is pending
  after K's activation and before K's receipt, for the generation that
  activation superseded. Once the receipt exists, a request
  for the superseded generation is refused with the receipt (RLB).
- Owner Level 2: the client reserves at K the generation the database reports
  as current (`l2Reserve`); K's commit (`l2Commit`) decides from K's records
  only, under the owner lock: before K's activation it aborts the rotation;
  with the superseded generation and no receipt it rolls back (K returns that
  generation to active, the candidate is dropped, the database keeps its
  current generation); with the superseded generation once the receipt exists
  it refuses with the receipt; with the active generation once the receipt
  exists it completes the rotation. Each accepted commit releases the Level 2
  Share B once (`released`).
- Not modelled here: the activation term of the L2W base keeps the latest
  activation, also one rolled back; a time rule.
- Not modelled here: the database's live-authority intents and its
  safety hold. In the deployed design a hold on the rotation sets the owner head to
  held, and H's Level 2 reservation then refuses.

Steps carry their own generation number, so any interleaving of any number of
rotations, with stale or competing numbers, is a trace.
-/

namespace HeritageFormalSecurity.RekeyCommit

structure St where
  pending : Bool
  kaActivated : Bool
  kaHAct : Bool
  kaActive : Nat
  kaPrev : Nat
  dbCurrent : Nat
  dbCandidate : Option Nat
  shares : List Nat
  l2 : Option Nat
  rcpt : Option Nat
  released : Nat
  deriving DecidableEq, Repr

/-- K accepts a Level 2 reservation for generation `g`. -/
def serves (s : St) (g : Nat) : Bool :=
  g == s.kaActive || (s.pending && s.kaActivated && !s.kaHAct && g == s.kaPrev)

/-- K refuses a Level 2 for `g` with its receipt (RLB). -/
def refuses (s : St) (g : Nat) : Bool :=
  s.pending && s.kaActivated && s.kaHAct && g == s.kaPrev

inductive Step
  | kaStart
  | dbPrepare (n : Nat)
  | register (n : Nat)
  | kaActivate (n : Nat)
  | kaReceipt (n : Nat)
  | lose
  | dbActivate (n : Nat)
  | commit (n : Nat)
  | abort
  | l2Reserve (g : Nat)
  | l2Commit
  deriving DecidableEq, Repr

/-- K's commit of an owner Level 2 reserved for generation `g`. It reads K's
records only. -/
def l2End (s : St) (g : Nat) : St :=
  let s' := { s with l2 := none }
  if refuses s g then { s' with rcpt := some s.kaActive }
  else if serves s g = false then s'
  else if s.pending = false then { s' with released := s.released + 1 }
  else if s.kaActivated = false then
    { s' with pending := false, dbCandidate := none, released := s.released + 1 }
  else if g = s.kaActive then
    if s.kaHAct then
      { s' with pending := false, kaActivated := false, kaHAct := false, dbCandidate := none,
                rcpt := none, released := s.released + 1 }
    else s'
  else
    { s' with kaActive := g, pending := false, kaActivated := false, dbCandidate := none,
              released := s.released + 1 }

def step (s : St) : Step → St
  | .kaStart => if s.pending then s else { s with pending := true, kaActivated := false, kaHAct := false }
  | .dbPrepare n => if s.kaActivated then s else { s with dbCandidate := some n }
  | .register n => if s.dbCandidate = some n then { s with shares := n :: s.shares } else s
  | .kaActivate n =>
      if s.pending ∧ s.kaActivated = false ∧ n = s.kaActive + 1
      then { s with kaPrev := s.kaActive, kaActive := n, kaActivated := true } else s
  | .kaReceipt n =>
      if s.kaActivated ∧ s.kaActive = n ∧ s.dbCandidate = some n ∧ s.shares.contains n
      then { s with kaHAct := true, rcpt := some n } else s
  | .lose => { s with rcpt := none }
  | .dbActivate n =>
      if s.dbCandidate = some n ∧ s.shares.contains n ∧ s.rcpt = some n
      then { s with dbCurrent := n, dbCandidate := none, rcpt := none } else s
  | .commit n =>
      if s.pending ∧ s.dbCurrent = n ∧ s.kaActive = n ∧ s.shares.contains n
      then { s with pending := false, kaActivated := false, kaHAct := false, rcpt := none } else s
  | .abort =>
      if s.kaActivated then s else { s with pending := false, dbCandidate := none }
  | .l2Reserve g =>
      if g = s.dbCurrent then
        if serves s g then { s with l2 := some g }
        else if refuses s g then { s with rcpt := some s.kaActive }
        else s
      else s
  | .l2Commit => match s.l2 with
      | none => s
      | some g => l2End s g

def run (s : St) : List Step → St
  | [] => s
  | x :: t => run (step s x) t

def start : St := ⟨false, false, false, 1, 0, 1, none, [1], none, none, 0⟩

/-- Level 2 reserves the database's current generation at once. -/
def ready (s : St) : Bool := s.shares.contains s.dbCurrent && serves s s.dbCurrent

/-- Level 2 is usable: at once, or after K's refusal with its receipt and the
database's switch with that receipt. -/
def usable (s : St) : Bool :=
  ready s || (refuses s s.dbCurrent &&
    ready (step (step s (.l2Reserve s.dbCurrent)) (.dbActivate s.kaActive)))

/-- One owner Level 2 attempt by the client: reserve the database's current
generation; if K refuses with its receipt, the database applies it and the
client reserves again; then K's commit. -/
def attempt (s : St) : St :=
  let s1 := step s (.l2Reserve s.dbCurrent)
  if serves s s.dbCurrent then step s1 .l2Commit
  else
    let s2 := step s1 (.dbActivate s.kaActive)
    step (step s2 (.l2Reserve s2.dbCurrent)) .l2Commit

/-- The invariant, by phase of the rotation at K. -/
def Inv (s : St) : Prop :=
  s.shares.contains s.dbCurrent = true ∧ (∀ g, s.l2 = some g → g ≤ s.dbCurrent) ∧
  (∀ n, s.rcpt = some n → n = s.kaActive) ∧
  match s.kaActivated, s.kaHAct with
  | false, false => s.dbCurrent = s.kaActive ∧ s.rcpt = none
  | true, false => s.pending = true ∧ s.kaActive = s.kaPrev + 1 ∧ s.dbCurrent = s.kaPrev ∧ s.rcpt = none
  | true, true => s.pending = true ∧ s.kaActive = s.kaPrev + 1 ∧
      (s.dbCurrent = s.kaActive ∨
        (s.dbCurrent = s.kaPrev ∧ s.dbCandidate = some s.kaActive ∧ s.shares.contains s.kaActive = true))
  | false, true => False

theorem inv_start : Inv start := by
  refine ⟨by decide, ?_, ?_, ⟨rfl, rfl⟩⟩ <;> intro _ h <;> cases h

/-- Closes the invariant for every step from one phase. -/
local macro "inv_tac " x:ident : tactic =>
  `(tactic| (cases $x:ident <;> simp only [step, l2End, serves, refuses] <;> (repeat' split) <;>
             (try simp only [Inv]) <;> (try simp_all) <;> (try omega) <;> (repeat' split) <;>
             (try simp_all) <;> (try omega)))

theorem inv_step (s : St) (x : Step) (h : Inv s) : Inv (step s x) := by
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨h1, h9, h8, hph⟩ := h
  simp only at h1 h9 h8 hph
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, hr⟩ := hph; subst hd hr; inv_tac x
  · obtain ⟨hp, hn, hd, hr⟩ := hph; subst hp hn hd hr; inv_tac x
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn; inv_tac x
    all_goals intro g hg; have := h9 g hg; omega

theorem inv_run (xs : List Step) : ∀ s, Inv s → Inv (run s xs) := by
  induction xs with
  | nil => intro s h; exact h
  | cons x xs ih => intro s h; exact ih _ (inv_step s x h)

theorem inv_usable (s : St) (h : Inv s) : usable s = true := by
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨h1, -, -, hph⟩ := h
  simp only at h1 hph
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, -⟩ := hph; subst hd; simp_all [usable, ready, serves]
  · obtain ⟨hp, hn, hd, -⟩ := hph; subst hp hn hd; simp_all [usable, ready, serves]
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn
    rcases hd with e | ⟨e, hc, hs⟩
    · subst e; simp_all [usable, ready, serves]
    · subst e hc; simp_all [usable, ready, serves, refuses, step]

theorem attempt_of_inv (s : St) (h : Inv s) :
    (attempt s).released = s.released + 1 ∧ (attempt s).pending = false ∧
      (attempt s).dbCurrent = (attempt s).kaActive := by
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨h1, -, -, hph⟩ := h
  simp only at h1 hph
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, -⟩ := hph; subst hd
    cases p <;> simp_all [attempt, step, serves, refuses, l2End]
  · obtain ⟨hp, hn, hd, -⟩ := hph; subst hp hn hd
    simp_all [attempt, step, serves, refuses, l2End]
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn
    rcases hd with e | ⟨e, hc, hs⟩
    · subst e; simp_all [attempt, step, serves, refuses, l2End]
    · subst e hc; simp_all [attempt, step, serves, refuses, l2End]

/-- RLB: once K has recorded the database switch for the rotation, no
Level 2 commit returns K to another generation. -/
theorem no_rollback_after_receipt (s : St) (g : Nat) (h : s.kaHAct = true) :
    (l2End s g).kaActive = s.kaActive := by
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  simp only at h; subst h
  unfold l2End
  repeat' split
  all_goals simp_all [serves, refuses]

/-- P07 in Heritage 1.0: from the start, at every point of every trace (any number of
rotations, repeated or interleaved, with any generation numbers, interrupted
at any point, with K's receipt lost before the database applies it, with owner
Level 2 reserved, refused and committed at any point, also during a rotation),
owner Level 2 is usable: at once, or after K's refusal with its receipt and
the database's switch with that receipt. -/
theorem rekey_commit_usable (xs : List Step) : usable (run start xs) = true :=
  inv_usable _ (inv_run xs start inv_start)

/-- Between rotations the two stores agree on the current generation. -/
theorem rekey_commit_agree (xs : List Step) (h : (run start xs).pending = false) :
    (run start xs).dbCurrent = (run start xs).kaActive := by
  have hi := inv_run xs start inv_start
  generalize run start xs = s at hi h
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := hi
  simp only at h hph ⊢
  subst h
  cases ka <;> cases ha <;> simp_all

/-- Level 2 during a key rotation with RLB: from every point of every trace, one owner Level 2
attempt (at most one retry, after K's refusal with its receipt) releases the
Level 2 Share B exactly once, leaves no rotation pending, and leaves the two
stores on the same generation. -/
theorem rekey_commit_level2 (xs : List Step) :
    (attempt (run start xs)).released = (run start xs).released + 1 ∧
      (attempt (run start xs)).pending = false ∧
      (attempt (run start xs)).dbCurrent = (attempt (run start xs)).kaActive :=
  attempt_of_inv _ (inv_run xs start inv_start)

/-- One rotation at a time: a Level 2 during a pending rotation ends it (abort,
rollback, or the rotation's completion after K's receipt). -/
theorem level2_ends_rotation (xs : List Step) : (attempt (run start xs)).pending = false :=
  (rekey_commit_level2 xs).2.1

/-- After a rollback K issues no receipt for that rotation, so the database
cannot switch to its candidate. -/
example :
    let s := run start
      [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .l2Reserve 1, .l2Commit,
       .kaReceipt 2, .dbActivate 2]
    s.kaActive = 1 ∧ s.dbCurrent = 1 ∧ s.pending = false ∧ s.rcpt = none ∧ s.released = 1 := by
  decide

/-- K's receipt is lost with the device before the database applies it: K
refuses the superseded generation with its receipt, the database switches,
and the retry completes the rotation. -/
example :
    let s := run start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .kaReceipt 2, .lose]
    ready s = false ∧ refuses s s.dbCurrent = true ∧
      (attempt s).released = 1 ∧ (attempt s).dbCurrent = 2 ∧ (attempt s).kaActive = 2 := by
  decide

/-- Two rotations in sequence, then a third interleaved with a stale and a
competing one: still usable, and the stores agree at the end. -/
example :
    let s := run start
      [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .kaReceipt 2, .dbActivate 2, .commit 2,
       .kaStart, .dbPrepare 3, .register 3, .kaStart, .dbPrepare 9, .kaActivate 9,
       .register 9, .dbPrepare 3, .kaActivate 3, .kaReceipt 9, .dbActivate 9, .dbPrepare 4,
       .kaReceipt 3, .dbActivate 3, .commit 3]
    s.dbCurrent = 3 ∧ s.kaActive = 3 ∧ s.pending = false ∧ usable s = true := by
  decide

/-- The rollback without K's check of its own receipt. -/
def rollbackUnchecked (s : St) : St :=
  { s with kaActive := s.kaPrev, pending := false, kaActivated := false, dbCandidate := none, l2 := none }

/-- RLB is needed: if the database applies K's receipt between the
Level 2 reservation and K's commit, a rollback leaves Level 2 unusable. The
model's K refuses that commit with its receipt, and the retry completes. -/
theorem rollback_needs_receipt_check :
    let s := run start
      [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .l2Reserve 1, .kaReceipt 2, .dbActivate 2]
    s.l2 = some s.kaPrev ∧
      usable (rollbackUnchecked s) = false ∧
      (step s .l2Commit).kaActive = 2 ∧ usable (step s .l2Commit) = true ∧
      (attempt (step s .l2Commit)).released = 1 := by
  decide

/-- A receipt can predate the first reservation, or arrive between
reservation and commit. In both cases the refusal returns the receipt
without releasing a share. Applying it, reserving the active generation
and committing once ends the pending rotation. The steps below are
consecutive. This is a generation-level property, not a timing bound. -/
theorem rekey_receipt_retry (xs : List Step) (reserved : Bool) :
    let s := run start xs
    s.kaHAct = true →
    (if reserved then s.l2 = some s.kaPrev else s.dbCurrent = s.kaPrev) →
    let refused := step s (if reserved then .l2Commit else .l2Reserve s.dbCurrent)
    let switched := step refused (.dbActivate s.kaActive)
    let retry := step switched (.l2Reserve s.kaActive)
    let done := step retry .l2Commit
    refused.released = s.released ∧ refused.rcpt = some s.kaActive ∧
      retry.l2 = some s.kaActive ∧ done.released = s.released + 1 ∧
      done.pending = false ∧ done.dbCurrent = s.kaActive ∧ done.kaActive = s.kaActive := by
  have inv := inv_run xs start inv_start
  generalize run start xs = s at inv ⊢
  rcases s with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨current, _, _, phases⟩ := inv
  dsimp only
  intro receipt src
  subst ha
  cases ka <;> simp only at phases
  obtain ⟨hp, hn, hd⟩ := phases
  subst hp hn
  rcases hd with e | ⟨e, hc, hs⟩
  · subst e
    cases reserved
    · simp only [Bool.false_eq_true, ↓reduceIte] at src
      omega
    · by_cases same : cand = some (prev + 1) <;> simp_all [step, serves, refuses, l2End]
  · subst e hc
    cases reserved <;> simp_all [step, serves, refuses, l2End]

/-- Reachable instances of the two entry conditions, including a lost receipt. -/
example :
    let before := run start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2]
    let early := run before [.kaReceipt 2, .lose]
    let late := run before [.l2Reserve 1, .kaReceipt 2, .lose]
    early.kaHAct = true ∧ early.dbCurrent = early.kaPrev ∧ early.l2 = none ∧
      late.kaHAct = true ∧ late.l2 = some late.kaPrev ∧ late.rcpt = none := by
  decide

end HeritageFormalSecurity.RekeyCommit
