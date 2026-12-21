import HeritageFormalSecurity.RekeyCommit

/-!
# P07 in Heritage 1.0 with the rotation's safety hold

Abstract model of the rotation's safety hold and of two corrections.

Base: `RekeyCommit` (rollback rule RLB). This module adds the owner head's
safety hold at H for a rotation, Part 1 (the client reconciles the hold) and
Part 2 (Level 2 ends a held rotation, inside RLB).

Facts of the deployed code:
- H accepts the safety hold from any non-terminal state without K's receipt
  and sets the owner head to held.
- Every other H transition consumes K's receipt for that operation:
  H switches generation only with K's receipt.
- While the head is on hold, H refuses the Level 2 reservation (it requires
  a current head), new key operations and check-ins; the worker treats the
  owner as unavailable and retries the distribution job without limit.
- The only exit is a reconcile function of the database; no client calls it.

The model. `HSt` is `RekeyCommit.St` with:
- `ep`: K's epoch, one per rotation (the operation id);
- `held`: H's head on safety hold, with the epoch of the held operation.

Two rule sets:
- `code`: the deployed code. No client reconciles. H's Level 2 reservation requires
  a current head. H's saga is terminal on hold.
- `fixed`: Part 1 and Part 2:
  - Part 1 with the journal (`resume`): K's reconcile receipt, H resumes the
    saga at the held state.
  - Part 1 without the journal (`terminate`): K's phase-checked termination,
    from K's records only, under the owner lock: before K's activation abort;
    activated without K's record of the database switch, rollback; once recorded, K's receipt
    again (no rollback, no cleanup).
  - Part 2: H's Level 2 reservation is accepted on a held head; K's Level 2
    commit decides as in `RekeyCommit.l2End`.
  - H applies K's durable decision, or K's receipt, to the held operation
    (`hApply`): bound to the operation's epoch, replayable, idempotent. With
    K's receipt H switches without a device (device-independent completion).

Each step is one K transaction or one H transaction (the owner lock), so every
interleaving, and every restart after a commit boundary, is a trace.

`RekeyCommit.l2End` folds the deletion of H's candidate into K's decision. Here
H's application deletes it again; the invariant shows this is idempotent.

Not modelled: the time gate of L2W (`Level2Wait`, `Level2Machine`), identities and
authority (the model's steps are authorized), K's own hold of the candidate
(it changes no decision here: K decides from its records under the lock), a
hold placed by the Level 2 attempt on its own candidate (the PSWE closure closes it,
`PsweClosure`).
-/

namespace HeritageFormalSecurity.RekeyHold

open HeritageFormalSecurity.RekeyCommit

inductive Rule
  | code
  | fixed
  deriving DecidableEq, Repr

structure HSt where
  b : St
  ep : Nat
  held : Option Nat
  deriving DecidableEq, Repr

inductive HStep
  /-- A step of `RekeyCommit`: rotation, receipt, switch, commit, abort, Level 2. -/
  | base (x : Step)
  /-- H puts the pending rotation on hold, without K's receipt. -/
  | hold
  /-- Part 1 with the journal: K's reconcile receipt; H resumes the saga. -/
  | resume
  /-- Part 1 without the journal: K's phase-checked termination. -/
  | terminate
  /-- H applies K's durable decision, or K's receipt, to the held operation. -/
  | hApply
  deriving DecidableEq, Repr

/-- H's own steps of the saga. H's saga is terminal on hold. -/
def hSide : Step → Bool
  | .dbPrepare _ | .register _ | .dbActivate _ | .commit _ | .abort => true
  | _ => false

def isReserve : Step → Bool
  | .l2Reserve _ => true
  | _ => false

/-- K has ended the rotation of epoch `e` (K's durable record). -/
def kEnded (s : HSt) (e : Nat) : Bool := decide (e < s.ep) || (e == s.ep && !s.b.pending)

/-- A step of the base model; K opens a new epoch when a rotation starts. -/
def lift (s : HSt) (b' : St) : HSt :=
  { s with b := b', ep := if !s.b.pending && b'.pending then s.ep + 1 else s.ep }

/-- K's phase-checked termination, from K's records only. -/
def kTerminate (b : St) : St :=
  if b.pending = false then b
  else if b.kaActivated = false then { b with pending := false, dbCandidate := none }
  else if b.kaHAct = false then
    { b with kaActive := b.kaPrev, pending := false, kaActivated := false, dbCandidate := none }
  else { b with rcpt := some b.kaActive }

/-- H applies K's receipt against its expected state: it switches generation
(no device needed), or, already on that generation, it only leaves the hold. -/
def applyRcpt (s : HSt) : HSt :=
  match s.b.rcpt with
  | some n =>
      if s.b.dbCandidate = some n ∧ s.b.shares.contains n then
        { s with held := none, b := step s.b (.dbActivate n) }
      else if s.b.dbCurrent = n then { s with held := none }
      else s
  | none => s

/-- H applies K's decision for the held operation, bound to its epoch: if K
ended that rotation, H deletes the candidate and returns the head to
current; otherwise H applies K's receipt, if any. -/
def hApply (s : HSt) : HSt :=
  match s.held with
  | some e =>
      if kEnded s e then { s with held := none, b := { s.b with dbCandidate := none } }
      else applyRcpt s
  | none => applyRcpt s

def hstep (r : Rule) (s : HSt) : HStep → HSt
  | .base x =>
      if s.held.isSome && (hSide x || (r == .code && isReserve x)) then s
      else lift s (step s.b x)
  | .hold => if s.b.pending && s.held.isNone then { s with held := some s.ep } else s
  | .resume => if r == .fixed then { s with held := none } else s
  | .terminate => if r == .fixed then lift s (kTerminate s.b) else s
  | .hApply => if r == .fixed then hApply s else s

def hrun (r : Rule) (s : HSt) : List HStep → HSt
  | [] => s
  | x :: t => hrun r (hstep r s x) t

def hstart : HSt := ⟨start, 0, none⟩

/-! ## The deployed code -/

theorem code_held_stays (s : HSt) (x : HStep) (h : s.held.isSome = true) :
    (hstep .code s x).held = s.held := by
  cases x <;> simp [hstep, lift] <;> split <;> simp_all

theorem step_released (b : St) (x : Step) (hx : x ≠ .l2Commit) :
    (step b x).released = b.released := by
  cases x <;> simp [step] at hx ⊢ <;> (repeat' split) <;> simp_all

theorem code_step_l2 (s : HSt) (x : HStep) (h : s.held.isSome = true) (hl : s.b.l2 = none) :
    (hstep .code s x).b.l2 = none ∧ (hstep .code s x).b.released = s.b.released := by
  rcases s with ⟨b, ep, held⟩
  simp only at h hl ⊢
  cases x with
  | base x =>
      cases x <;> simp [hstep, lift, h, hSide, isReserve, step, hl] <;> (repeat' split) <;> simp_all
  | _ => simp [hstep] <;> (repeat' split) <;> simp_all

/-- In the deployed code a hold on a rotation is permanent: no step clears it. With no
Level 2 reserved before the hold, no Level 2 Share B is ever released after it.
H also refuses check-ins and the worker never distributes while it lasts. -/
theorem code_hold_permanent (xs : List HStep) :
    ∀ s : HSt, s.held.isSome = true → s.b.l2 = none →
      (hrun .code s xs).held = s.held ∧ (hrun .code s xs).b.released = s.b.released := by
  induction xs with
  | nil => intro s _ _; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      intro s h hl
      have e1 := code_held_stays s x h
      have ⟨e2, e3⟩ := code_step_l2 s x h hl
      have := ih (hstep .code s x) (by rw [e1]; exact h) e2
      exact ⟨this.1.trans e1, this.2.trans e3⟩

/-! ## The invariant under the fixed rules -/

def HI (s : HSt) : Prop :=
  Inv s.b ∧ ∀ e, s.held = some e → e ≤ s.ep ∧ (kEnded s e = true → s.b.dbCandidate = none)

theorem hi_start : HI hstart := ⟨inv_start, by intro e h; cases h⟩

theorem inv_kTerminate (b : St) (h : Inv b) : Inv (kTerminate b) := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨h1, h9, h8, hph⟩ := h
  simp only at h1 h9 h8 hph
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, hr⟩ := hph; subst hd hr
    cases p <;> simp_all [kTerminate, RekeyCommit.Inv]
  · obtain ⟨hp, hn, hd, hr⟩ := hph; subst hp hn hd hr
    simp_all [kTerminate, RekeyCommit.Inv]
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn
    refine ⟨h1, h9, ?_, ?_⟩ <;> simp_all [kTerminate]

/-- K's steps keep or delete H's candidate; a step that ends the rotation
deletes it; a step that starts one keeps it. -/
theorem kstep_cand (b : St) (x : Step) (hx : hSide x = false) :
    ((step b x).dbCandidate = b.dbCandidate ∨ (step b x).dbCandidate = none) ∧
    (b.pending = true → (step b x).pending = false → (step b x).dbCandidate = none) := by
  cases x <;> simp [hSide] at hx <;> simp only [step, l2End] <;> (repeat' split) <;> simp_all

theorem kTerminate_cand (b : St) :
    ((kTerminate b).dbCandidate = b.dbCandidate ∨ (kTerminate b).dbCandidate = none) ∧
    ((kTerminate b).pending = true → b.pending = true) ∧
    (b.pending = true → (kTerminate b).pending = false → (kTerminate b).dbCandidate = none) := by
  simp only [kTerminate]; (repeat' split) <;> simp_all

theorem inv_cand_none (b : St) (h : Inv b) (hc : b.dbCandidate = none) :
    Inv { b with dbCandidate := none } := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  simp only at hc; subst hc; exact h

/-- The held part of the invariant for a K step from `b` to `b'`. -/
theorem held_lift (s : HSt) (b' : St) (h : HI s)
    (hc : (b'.dbCandidate = s.b.dbCandidate ∨ b'.dbCandidate = none) ∧
      (s.b.pending = true → b'.pending = false → b'.dbCandidate = none)) :
    ∀ e, (lift s b').held = some e →
      e ≤ (lift s b').ep ∧ (kEnded (lift s b') e = true → (lift s b').b.dbCandidate = none) := by
  rcases s with ⟨b, ep, held⟩
  intro e he
  obtain ⟨-, hh⟩ := h
  simp only [lift] at he hh ⊢
  obtain ⟨hle, hend⟩ := hh e he
  obtain ⟨hc1, hc2⟩ := hc
  have hcn : b.dbCandidate = none → b'.dbCandidate = none := by
    intro h0; rcases hc1 with h1 | h1 <;> simp_all
  simp only [kEnded] at hend ⊢
  cases hp : b.pending <;> cases hp' : b'.pending <;> simp [hp, hp'] at hend hc2 ⊢
  · exact ⟨hle, fun _ => hcn (hend (by omega))⟩
  · exact ⟨by omega, fun _ => hcn (hend (by omega))⟩
  · refine ⟨hle, fun hk => ?_⟩
    rcases hk with hk | hk
    · exact hcn (hend hk)
    · exact hc2
  · exact ⟨hle, fun hk => hcn (hend hk)⟩

theorem hi_step (r : Rule) (s : HSt) (x : HStep) (h : HI s) : HI (hstep r s x) := by
  cases x with
  | base x =>
      simp only [hstep]
      split
      · exact h
      · rename_i hb
        refine ⟨inv_step s.b x h.1, ?_⟩
        cases hh : s.held with
        | none => intro e he; simp [lift, hh] at he
        | some e0 =>
            have hx : hSide x = false := by simp_all
            exact held_lift s _ h (kstep_cand s.b x hx)
  | hold =>
      simp only [hstep]
      split
      · refine ⟨h.1, ?_⟩
        intro e he
        simp only [Option.some.injEq] at he
        subst he
        simp_all [kEnded]
      · exact h
  | resume =>
      simp only [hstep]
      split
      · exact ⟨h.1, by intro e he; cases he⟩
      · exact h
  | terminate =>
      simp only [hstep]
      split
      · refine ⟨inv_kTerminate s.b h.1, ?_⟩
        obtain ⟨c1, -, c3⟩ := kTerminate_cand s.b
        exact held_lift s _ h ⟨c1, c3⟩
      · exact h
  | hApply =>
      simp only [hstep]
      split
      · obtain ⟨hinv, hh⟩ := h
        rcases s with ⟨b, ep, held⟩
        simp only [hApply, applyRcpt]
        cases held with
        | some e =>
            obtain ⟨-, hend⟩ := hh e rfl
            simp only
            split
            · rename_i hk
              exact ⟨inv_cand_none b hinv (hend hk), by intro e he; cases he⟩
            · (repeat' split)
              all_goals first
                | exact ⟨hinv, hh⟩
                | exact ⟨inv_step b _ hinv, fun _ he => nomatch he⟩
                | exact ⟨hinv, fun _ he => nomatch he⟩
        | none =>
            simp only
            (repeat' split)
            all_goals first
              | exact ⟨hinv, hh⟩
              | exact ⟨inv_step b _ hinv, fun _ he => nomatch he⟩
              | exact ⟨hinv, fun _ he => nomatch he⟩
      · exact h

theorem hi_run (r : Rule) (xs : List HStep) : ∀ s, HI s → HI (hrun r s xs) := by
  induction xs with
  | nil => intro s h; exact h
  | cons x xs ih => intro s h; exact ih _ (hi_step r s x h)

theorem hi_reach (r : Rule) (xs : List HStep) : HI (hrun r hstart xs) :=
  hi_run r xs hstart hi_start

/-! ## Part 2: one owner Level 2 on a held rotation -/

-- Unfolds one attempt or termination.
set_option hygiene false in
local macro "hsimp" : tactic =>
  `(tactic| simp [attemptH, endRot, hstep, lift, step, serves, refuses, l2End, hSide, isReserve,
      hApply, applyRcpt, kEnded, kTerminate])

/-- One owner Level 2 attempt under the fixed rules: reserve the database's
current generation (accepted on a held head); if K refuses with its receipt, H
applies it and the client reserves again; K's commit; H applies K's decision. -/
def attemptH (s : HSt) : HSt :=
  let s1 := hstep .fixed s (.base (.l2Reserve s.b.dbCurrent))
  if serves s.b s.b.dbCurrent then hApply (hstep .fixed s1 (.base .l2Commit))
  else
    let s2 := hApply s1
    hApply (hstep .fixed (hstep .fixed s2 (.base (.l2Reserve s2.b.dbCurrent))) (.base .l2Commit))

/-- Part 1 without the journal: K's phase-checked termination, H applies K's
decision or receipt, then the rotation completes on the active generation. -/
def endRot (s : HSt) : HSt :=
  let s1 := hApply (hstep .fixed s .terminate)
  hstep .fixed s1 (.base (.commit s1.b.kaActive))

theorem attemptH_of_hi (s : HSt) (h : HI s) :
    (attemptH s).b.released = s.b.released + 1 ∧ (attemptH s).b.pending = false ∧
      (attemptH s).b.dbCurrent = (attemptH s).b.kaActive ∧ (attemptH s).held = none := by
  obtain ⟨hinv, hh⟩ := h
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  obtain ⟨h1, -, -, hph⟩ := hinv
  simp only at h1 hph hh
  have hE : ∀ e, held = some e → (e < ep ∨ e = ep) ∧ (e < ep → cand = none) := by
    intro e he
    obtain ⟨hle, hend⟩ := hh e he
    exact ⟨by omega, fun hlt => hend (by simp [kEnded, hlt])⟩
  clear hh
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, hr⟩ := hph; subst hd hr
    cases held with
    | none => cases p <;> hsimp
    | some e =>
        obtain ⟨hle, hc⟩ := hE e rfl
        rcases hle with hlt | rfl
        · cases p <;> hsimp <;> simp [hlt]
        · cases p <;> hsimp
  · obtain ⟨hp, hn, hd, hr⟩ := hph; subst hp hn hd hr
    cases held with
    | none => hsimp
    | some e =>
        obtain ⟨hle, hc⟩ := hE e rfl
        rcases hle with hlt | rfl
        · hsimp; simp [hlt]
        · hsimp
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn
    rcases hd with e0 | ⟨e0, hc, hs⟩
    · subst e0
      cases held with
      | none => hsimp
      | some e =>
          obtain ⟨hle, hc⟩ := hE e rfl
          rcases hle with hlt | rfl
          · hsimp; simp [hlt]
          · hsimp
    · subst e0 hc
      cases held with
      | none => hsimp; simp_all
      | some e =>
          obtain ⟨hle, hc⟩ := hE e rfl
          rcases hle with hlt | rfl
          · exact absurd (hc hlt) (by simp)
          · hsimp; simp_all

/-- Part 2: from every point of every trace (any
number of rotations, holds placed by H at any time, Part 1 steps, Level 2 at
any point), one owner Level 2 attempt releases the Level 2 Share B exactly
once, ends the rotation, leaves the two stores on the same generation, and
returns H's head to current. -/
theorem rekey_hold_level2 (xs : List HStep) :
    let s := hrun .fixed hstart xs
    (attemptH s).b.released = s.b.released + 1 ∧ (attemptH s).b.pending = false ∧
      (attemptH s).b.dbCurrent = (attemptH s).b.kaActive ∧ (attemptH s).held = none :=
  attemptH_of_hi _ (hi_reach .fixed xs)

/-! ## Part 1: phase-checked termination -/

theorem endRot_of_hi (s : HSt) (h : HI s) :
    (endRot s).b.released = s.b.released ∧ (endRot s).b.pending = false ∧
      (endRot s).b.dbCurrent = (endRot s).b.kaActive ∧ (endRot s).held = none := by
  obtain ⟨hinv, hh⟩ := h
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  obtain ⟨h1, -, -, hph⟩ := hinv
  simp only at h1 hph hh
  have hE : ∀ e, held = some e → (e < ep ∨ e = ep) ∧ (e < ep → cand = none) := by
    intro e he
    obtain ⟨hle, hend⟩ := hh e he
    exact ⟨by omega, fun hlt => hend (by simp [kEnded, hlt])⟩
  clear hh
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, hr⟩ := hph; subst hd hr
    cases held with
    | none => cases p <;> hsimp
    | some e =>
        obtain ⟨hle, hc⟩ := hE e rfl
        rcases hle with hlt | rfl
        · cases p <;> hsimp <;> simp [hlt]
        · cases p <;> hsimp
  · obtain ⟨hp, hn, hd, hr⟩ := hph; subst hp hn hd hr
    cases held with
    | none => hsimp
    | some e =>
        obtain ⟨hle, hc⟩ := hE e rfl
        rcases hle with hlt | rfl
        · hsimp; simp [hlt]
        · hsimp
  · obtain ⟨hp, hn, hd⟩ := hph; subst hp hn
    rcases hd with e0 | ⟨e0, hc, hs⟩
    · subst e0
      cases held with
      | none => hsimp; split <;> simp_all
      | some e =>
          obtain ⟨hle, hc⟩ := hE e rfl
          rcases hle with hlt | rfl
          · hsimp; simp_all
          · hsimp; split <;> simp_all
    · subst e0 hc
      cases held with
      | none => hsimp; simp_all
      | some e =>
          obtain ⟨hle, hc⟩ := hE e rfl
          rcases hle with hlt | rfl
          · exact absurd (hc hlt) (by simp)
          · hsimp; simp_all

/-- Part 1: from every point of every trace, K's
phase-checked termination, H's application and the completion on the active
generation end the rotation and the hold, leave the two stores on the same
generation, and release nothing. The same steps serve any authority that may
end a rotation (a device of the owner). -/
theorem rekey_hold_terminate (xs : List HStep) :
    let s := hrun .fixed hstart xs
    (endRot s).b.released = s.b.released ∧ (endRot s).b.pending = false ∧
      (endRot s).b.dbCurrent = (endRot s).b.kaActive ∧ (endRot s).held = none :=
  endRot_of_hi _ (hi_reach .fixed xs)

/-! ## Restart, replay, binding, liveness -/

/-- K's decision is durable: once K has ended the rotation of epoch `e`, it
stays ended in every later state. -/
theorem kEnded_mono (r : Rule) (s : HSt) (x : HStep) (e : Nat) (h : kEnded s e = true) :
    kEnded (hstep r s x) e = true := by
  rcases s with ⟨b, ep, held⟩
  obtain ⟨-, hk, -⟩ := kTerminate_cand b
  cases x with
  | base x =>
      simp only [hstep]; split
      · exact h
      · simp only [lift, kEnded] at h ⊢
        cases hp : b.pending <;> cases hp' : (step b x).pending <;> simp_all <;> omega
  | terminate =>
      simp only [hstep]; split
      · simp only [lift, kEnded] at h ⊢
        cases hp : b.pending <;> cases hp' : (kTerminate b).pending <;> simp_all <;> omega
      · exact h
  | hApply =>
      simp only [hstep]; split
      · simp only [hApply, applyRcpt, kEnded] at h ⊢
        repeat' split
        all_goals simp_all [step]
        all_goals (repeat' split) <;> simp_all
      · exact h
  | _ => simp only [hstep]; (repeat' split) <;> simp_all [kEnded]

/-- Restart after K's commit (and its release of Share B) before H applied the
outcome: replaying K's durable decision returns the head to current, with
the generations unchanged and no second release. -/
theorem replay_after_end (s : HSt) (h : HI s) (e : Nat) (he : s.held = some e)
    (hk : kEnded s e = true) :
    (hApply s).held = none ∧ (hApply s).b = s.b := by
  obtain ⟨-, hh⟩ := h
  have hc := (hh e he).2 hk
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  simp only at he hc hk ⊢
  subst he hc
  simp [hApply, hk]

/-- H's application is idempotent: a duplicate receipt or decision changes
nothing. -/
theorem hApply_idem (s : HSt) : hApply (hApply s) = hApply s := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  cases held <;> cases r <;> simp [hApply, applyRcpt, kEnded, step] <;> (repeat' split) <;>
    simp_all

/-- H's application of a decision bound to epoch `e`. -/
def hApplyOut (e : Nat) (s : HSt) : HSt :=
  if s.held = some e ∧ kEnded s e then
    { s with held := none, b := { s.b with dbCandidate := none } }
  else s

/-- A decision for another operation changes nothing. -/
theorem stale_outcome_inert (s : HSt) (e : Nat) (h : s.held ≠ some e) : hApplyOut e s = s := by
  simp [hApplyOut, h]

/-- Only H's steps (`resume`, `hApply`) clear a hold. Part 1 and Part 2
remove the protocol's deadlock; they cannot force progress against an H that
withholds its own step. -/
theorem hold_needs_h (xs : List HStep) (hx : ∀ x ∈ xs, x ≠ .resume ∧ x ≠ .hApply) :
    ∀ s : HSt, s.held.isSome = true → (hrun .fixed s xs).held.isSome = true := by
  induction xs with
  | nil => intro s h; exact h
  | cons x xs ih =>
      intro s h
      have hx1 := hx x (by simp)
      apply ih (fun y hy => hx y (by simp [hy]))
      obtain ⟨n1, n2⟩ := hx1
      cases x <;> simp_all [hstep, lift] <;> (repeat' split) <;> simp_all

/-- Neither a hold, nor Part 1, nor H's application, nor a Level 2 reservation
releases a Level 2 Share B: only K's Level 2 commit does. -/
theorem only_commit_releases (r : Rule) (s : HSt) (x : HStep) (hx : x ≠ .base .l2Commit) :
    (hstep r s x).b.released = s.b.released := by
  cases x with
  | base y =>
      have hy : y ≠ .l2Commit := fun e => hx (by rw [e])
      simp only [hstep]; split
      · rfl
      · simp only [lift]; exact step_released s.b y hy
  | terminate =>
      simp only [hstep]; split
      · simp only [lift, kTerminate]; (repeat' split) <;> rfl
      · rfl
  | hApply =>
      simp only [hstep]; split
      · simp only [hApply, applyRcpt]; (repeat' split) <;> simp [step_released]
      · rfl
  | _ => simp only [hstep]; (repeat' split) <;> rfl

/-- The activation boundary. With receipt-first (H switches
only with K's receipt, and K issues it only by recording the database switch),
K's record without the database switch proves that H has not switched. -/
theorem no_hact_not_switched (b : St) (h : Inv b) (ha : b.kaActivated = true)
    (hh : b.kaHAct = false) : b.dbCurrent = b.kaPrev ∧ b.dbCurrent ≠ b.kaActive := by
  rcases b with ⟨p, ka, ha', act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := h
  simp only at ha hh hph ⊢
  subst ha hh
  obtain ⟨-, hn, hd, -⟩ := hph
  omega

/-! ## Where it breaks -/

/-- The stuck state: K has recorded the database switch, H is on the
superseded generation and holds no candidate. -/
def Stuck (b : St) : Prop :=
  b.pending = true ∧ b.kaActivated = true ∧ b.kaHAct = true ∧ b.dbCandidate = none ∧
    b.dbCurrent = b.kaPrev ∧ b.kaActive = b.kaPrev + 1 ∧ ∀ g, b.l2 = some g → g ≤ b.dbCurrent

theorem stuck_step (s : HSt) (x : HStep) (h : Stuck s.b) :
    Stuck (hstep .fixed s x).b ∧ (hstep .fixed s x).b.released = s.b.released := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  obtain ⟨hp, hk, hh, hc, hd, hn, hl⟩ := h
  simp only at hp hk hh hc hd hn hl
  subst hp hk hh hc hd hn
  cases x with
  | base y =>
      cases y with
      | l2Commit =>
          cases l with
          | none => simp [hstep, lift, step, Stuck] <;> (repeat' split) <;> simp_all
          | some g =>
              have := hl g rfl
              simp [hstep, lift, step, l2End, serves, refuses, Stuck] <;> (repeat' split) <;>
                simp_all <;> omega
      | _ => simp [hstep, lift, step, serves, refuses, Stuck] <;> (repeat' split) <;>
                simp_all <;> omega
  | _ => simp [hstep, lift, kTerminate, hApply, applyRcpt, Stuck] <;> (repeat' split) <;>
            simp_all

/-- Once stuck, always stuck: no step of any party, under the fixed rules,
leaves the state, and no Level 2 Share B is ever released again. -/
theorem stuck_forever (xs : List HStep) :
    ∀ s : HSt, Stuck s.b →
      Stuck (hrun .fixed s xs).b ∧ (hrun .fixed s xs).b.released = s.b.released := by
  induction xs with
  | nil => intro s h; exact ⟨h, rfl⟩
  | cons x xs ih =>
      intro s h
      obtain ⟨h1, h2⟩ := stuck_step s x h
      have := ih _ h1
      exact ⟨this.1, this.2.trans h2⟩

theorem stuck_not_ready (b : St) (h : Stuck b) : ready b = false ∧ usable b = false := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨hp, hk, hh, hc, hd, hn, -⟩ := h
  simp only at hp hk hh hc hd hn
  subst hp hk hh hc hd hn
  simp [ready, usable, serves, refuses, step]

/-- Part 1 as first written ("without the journal, the abort cleanup") if H drops
its candidate and leaves the hold without K's phase check. -/
def naiveAbort (s : HSt) : HSt := { s with held := none, b := { s.b with dbCandidate := none } }

/-- The rotation reached K's record of the database switch, the receipt was lost with
the device before H switched, H put the rotation on hold. -/
def heldAfterReceipt : HSt :=
  hrun .fixed hstart
    [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .base (.kaActivate 2),
     .base (.kaReceipt 2), .base .lose, .hold]

/-- The naive cleanup is stuck forever; the
phase-checked termination ends the rotation on the active generation. -/
theorem naive_abort_stuck :
    Stuck (naiveAbort heldAfterReceipt).b ∧
      (endRot heldAfterReceipt).b.dbCurrent = 2 ∧ (endRot heldAfterReceipt).b.kaActive = 2 ∧
      (endRot heldAfterReceipt).held = none := by
  refine ⟨?_, by decide, by decide, by decide⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro g hg; cases hg

/-- No journal is not evidence of failure: H had already switched with K's
receipt, then the rotation was held before its commit. A rollback taken as
"the password change failed" leaves Level 2 unusable; the phase-checked
termination completes. -/
theorem no_journal_not_failure :
    let s := hrun .fixed hstart
      [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .base (.kaActivate 2),
       .base (.kaReceipt 2), .base (.dbActivate 2), .hold]
    usable (rollbackUnchecked s.b) = false ∧
      (endRot s).b.dbCurrent = 2 ∧ (endRot s).b.kaActive = 2 ∧ (endRot s).held = none := by
  decide

/-- H switches before K records the database switch (H first, K's record
later). -/
def dbActivateEarly (n : Nat) (b : St) : St :=
  if b.dbCandidate = some n ∧ b.shares.contains n then
    { b with dbCurrent := n, dbCandidate := none } else b

/-- If H could switch before K records the database switch,
K's record would not prove that H has not switched, and K's rollback from its
own records would leave Level 2 unusable. In the deployed code H switches only with
K's receipt, so `no_hact_not_switched` applies. -/
theorem h_first_breaks_rollback :
    let b := dbActivateEarly 2
      (run start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2])
    b.kaHAct = false ∧ b.dbCurrent = b.kaActive ∧ usable (kTerminate b) = false := by
  decide

/-- H's application of a decision bound only to generations: it applies an
abort or rollback that names H's current generation. -/
def hApplyGen (g : Nat) (s : HSt) : HSt :=
  if s.held.isSome ∧ g = s.b.dbCurrent then
    { s with held := none, b := { s.b with dbCandidate := none } }
  else s

/-- Two rotations with the same generations: the first, held, is ended by a
Level 2 (K aborts it; K's generation after it is 1); the second reaches
K's record of the database switch, loses its receipt and is held. -/
def twoRotations : HSt :=
  hrun .fixed hstart
    [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .hold,
     .base (.l2Reserve 1), .base .l2Commit, .hApply,
     .base .kaStart, .base (.dbPrepare 2), .base (.register 2), .base (.kaActivate 2),
     .base (.kaReceipt 2), .base .lose, .hold]

/-- Binding: the first rotation's decision, replayed for the
second, is stuck forever if H checks generations only; bound to its epoch it
changes nothing, and the honest Level 2 completes the second rotation. -/
theorem generation_binding_stuck :
    twoRotations.held = some 2 ∧ Stuck (hApplyGen 1 twoRotations).b ∧
      hApplyOut 1 twoRotations = twoRotations ∧
      (attemptH twoRotations).b.dbCurrent = 2 ∧ (attemptH twoRotations).held = none := by
  refine ⟨by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, by decide, by decide, by decide⟩
  intro g hg; cases hg

/-! ## Examples -/

/-- Level 2 on a rotation held after K's receipt was lost: K refuses with its
receipt, H switches with it, the retry completes. -/
example :
    (attemptH heldAfterReceipt).b.released = 1 ∧ (attemptH heldAfterReceipt).b.dbCurrent = 2 ∧
      (attemptH heldAfterReceipt).b.kaActive = 2 ∧ (attemptH heldAfterReceipt).held = none := by
  decide

/-- Level 2 on a rotation held after K's activation, before K's receipt: K
rolls back, H deletes the candidate and returns to current. -/
example :
    let s := hrun .fixed hstart
      [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .base (.kaActivate 2), .hold]
    (attemptH s).b.released = 1 ∧ (attemptH s).b.dbCurrent = 1 ∧ (attemptH s).b.kaActive = 1 ∧
      (attemptH s).held = none := by
  decide

/-- In the deployed code the same held rotation stays held, and Level 2 is refused. -/
example :
    let s := hrun .code hstart
      [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .base (.kaActivate 2), .hold,
       .base (.l2Reserve 1), .base .l2Commit, .resume, .terminate, .hApply]
    s.held = some 1 ∧ s.b.released = 0 ∧ s.b.pending = true := by
  decide

end HeritageFormalSecurity.RekeyHold
