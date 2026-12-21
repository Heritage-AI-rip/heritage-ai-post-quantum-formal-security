import HeritageFormalSecurity.Level2Wait
import HeritageFormalSecurity.PsweOrder

/-!
# P06: the Level 2 path as one state machine (L2W and PSWE together)

Abstract model. It joins the Level 2 wait L2W (`Level2Wait`: T_K = base_K + W2 at
K, the Share A maturity M apart) and the password exchange PSWE (`PsweOrder`: the Auth password at
the step that requires the Auth change, the journal mark and resume of the PSWE closure, activation only after
the record that Auth accepted the new password).

Events are scheduled by the adversary, in any order and at any time: H, honest
or compromised, decides when to try each step. Only the guards of K and of
Heritage's client are trusted:
- K releases the Level 2 Share B only at a time `t ≥ T_K` (L2W); K does not
  read M. The client opens Share A only at `t ≥ M`, or at once under Q; the
  root, and so the candidate, needs both. The release is the first
  irreversible step.
- H's own checks (identity approval, waiting window) are not trusted: the
  release may be tried from the start.
- A stop link is accepted only before the release.
- Expiry and safety hold end the attempt only before the journal mark; after
  it, a hold is a pause and the completion routes stay open (PSWE closure).
- K's closure (`PsweClosure`, rule `decided`):
  after the mark and before activation, K closes the candidate for good, after
  the attempt's deadline, at the first of its events (distribution due under G,
  a new Level 2 under L2W, a key operation, the proved negative before
  the record that Auth accepted the new password), under the owner lock. Its guards are modelled in
  `PsweClosure`; here the closure may be scheduled at any time after the mark, an
  over-approximation under which the results below hold a fortiori.
- The Auth call is made only after the journal mark; activation only after Auth
  accepted the new password (the record that Auth accepted it).

Out of the model: a client that ignores the order (PSWE residual,
`PsweOrder.outside_split`), the H waiting window and identity checks as
security barriers, and K compromised.
-/

namespace HeritageFormalSecurity.Level2Machine

open HeritageFormalSecurity.PsweOrder (Pw)

inductive Stage
  | start | identity | released | candidate | marked | authDone | activated | ended | closed
  deriving DecidableEq, Repr

structure S where
  stage : Stage
  auth : Pw
  env : Pw
  marked : Bool
  /-- KA time of the Share B release, if any. -/
  relT : Option Nat
  /-- Time the client opened Share A, if it did. -/
  openT : Option Nat
  deriving DecidableEq, Repr

def init : S := ⟨.start, .old, .old, false, none, none⟩

inductive Ev
  | identity
  | release (t : Nat)
  | openA (t : Nat)
  | candidate
  | mark
  | authCall (took : Bool)
  | activate
  | stop
  | expire
  | hold
  | close
  deriving DecidableEq, Repr

/-- Parameters: `tk` = T_K at K, `m` = Share A maturity, `q` = quantum. -/
def step (tk m : Nat) (q : Bool) (s : S) : Ev → S
  | .identity => if s.stage = .start then { s with stage := .identity } else s
  | .release t =>
      if (s.stage = .start ∨ s.stage = .identity) ∧ tk ≤ t
      then { s with stage := .released, relT := some t } else s
  | .openA t =>
      if s.stage = .released ∧ s.openT = none ∧ (q = true ∨ m ≤ t)
      then { s with openT := some t } else s
  | .candidate =>
      if s.stage = .released ∧ s.openT ≠ none then { s with stage := .candidate } else s
  | .mark => if s.stage = .candidate then { s with stage := .marked, marked := true } else s
  | .authCall took =>
      if s.stage = .marked ∧ took = true then { s with stage := .authDone, auth := .new } else s
  | .activate => if s.stage = .authDone then { s with stage := .activated, env := .new } else s
  | .stop =>
      if s.stage = .start ∨ s.stage = .identity then { s with stage := .ended } else s
  | .expire => if s.marked = false ∧ s.stage ≠ .activated then { s with stage := .ended } else s
  | .hold => if s.marked = false ∧ s.stage ≠ .activated then { s with stage := .ended } else s
  | .close => if s.stage = .marked ∨ s.stage = .authDone then { s with stage := .closed } else s

def run (tk m : Nat) (q : Bool) (s : S) : List Ev → S
  | [] => s
  | e :: es => run tk m q (step tk m q s e) es

/-- Passwords and journal by stage. -/
def shape (s : S) : Prop :=
  match s.stage with
  | .marked => s.marked = true ∧ s.auth = .old ∧ s.env = .old
  | .authDone => s.marked = true ∧ s.auth = .new ∧ s.env = .old
  | .activated => s.marked = true ∧ s.auth = .new ∧ s.env = .new
  | .closed => s.marked = true ∧ s.env = .old
  | _ => s.marked = false ∧ s.auth = .old ∧ s.env = .old

/-- The invariant kept along every trace. -/
def Inv (tk m : Nat) (q : Bool) (s : S) : Prop :=
  shape s ∧ (∀ r, s.relT = some r → tk ≤ r) ∧ (∀ o, s.openT = some o → q = true ∨ m ≤ o) ∧
  (s.stage = .released ∨ s.stage = .candidate ∨ s.stage = .marked ∨ s.stage = .authDone ∨
    s.stage = .activated ∨ s.stage = .closed → s.relT ≠ none) ∧
  (s.openT ≠ none → s.relT ≠ none) ∧
  (s.stage = .candidate ∨ s.stage = .marked ∨ s.stage = .authDone ∨
    s.stage = .activated ∨ s.stage = .closed → s.openT ≠ none) ∧
  (s.stage = .start ∨ s.stage = .identity → s.openT = none)

theorem inv_init (tk m : Nat) (q : Bool) : Inv tk m q init := by
  simp [Inv, init, shape]

theorem inv_step (tk m : Nat) (q : Bool) (s : S) (e : Ev) (h : Inv tk m q s) :
    Inv tk m q (step tk m q s e) := by
  rcases s with ⟨st, au, en, mk, rt, ot⟩
  obtain ⟨hs, hr, ho, hn, hor, hc, hsi⟩ := h
  cases e with
  | release t =>
    by_cases hg : (st = .start ∨ st = .identity) ∧ tk ≤ t
    · obtain ⟨hst, ht⟩ := hg
      have hs' : mk = false ∧ au = .old ∧ en = .old := by
        rcases hst with rfl | rfl <;> exact hs
      have hot : ot = none := hsi hst
      simp only [step, hst, ht, and_self, ite_true]
      refine ⟨hs', ?_, ?_, by simp, by simp, ?_, by simp⟩
      · intro r hr'; simp at hr'; subst hr'; exact ht
      · intro o ho'; simp [hot] at ho'
      · rcases hst with rfl | rfl <;> simp
    · simp only [step, hg, ite_false]; exact ⟨hs, hr, ho, hn, hor, hc, hsi⟩
  | openA t =>
    by_cases hg : st = .released ∧ ot = none ∧ (q = true ∨ m ≤ t)
    · obtain ⟨hst, hot, hq⟩ := hg
      subst hst
      simp only [step, hot, hq, and_self, ite_true]
      refine ⟨hs, hr, ?_, hn, ?_, by simp, by simp⟩
      · intro o ho'; simp at ho'; subst ho'; exact hq
      · intro _; exact hn (by simp)
    · simp only [step, hg, ite_false]; exact ⟨hs, hr, ho, hn, hor, hc, hsi⟩
  | authCall took =>
    cases took <;> cases st <;> simp_all [step, shape, Inv]
  | candidate =>
    cases st <;> cases ot <;> simp_all [step, shape, Inv]
  | _ =>
    cases st <;> simp_all [step, shape, Inv] <;> (try split) <;> (try simp_all [shape, Inv])

theorem inv_run (tk m : Nat) (q : Bool) (es : List Ev) : ∀ s, Inv tk m q s → Inv tk m q (run tk m q s es) := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (inv_step tk m q s e h)

theorem reach_inv (tk m : Nat) (q : Bool) (es : List Ev) : Inv tk m q (run tk m q init es) :=
  inv_run tk m q es init (inv_init tk m q)

/-! ## Results on every trace -/

/-- L2W on every trace: whatever H schedules, K releases Share B only at or
after T_K. K does not read M. -/
theorem release_after_tk (tk m : Nat) (q : Bool) (es : List Ev) (r : Nat)
    (h : (run tk m q init es).relT = some r) : tk ≤ r :=
  (reach_inv tk m q es).2.1 r h

/-- Share A opens only after the release, and classically only at or after M. -/
theorem open_after_m (tk m : Nat) (q : Bool) (es : List Ev) (o : Nat)
    (h : (run tk m q init es).openT = some o) :
    (q = true ∨ m ≤ o) ∧ (run tk m q init es).relT ≠ none :=
  ⟨(reach_inv tk m q es).2.2.1 o h, (reach_inv tk m q es).2.2.2.2.1 (by simp [h])⟩

/-- The root, needed for the candidate, comes only with both halves: a
candidate, and every later stage, has a release at or after T_K and a Share A
opened, classically at or after M. -/
theorem candidate_needs_both (tk m : Nat) (q : Bool) (es : List Ev)
    (hs : (run tk m q init es).stage = .candidate ∨ (run tk m q init es).stage = .marked ∨
      (run tk m q init es).stage = .authDone ∨ (run tk m q init es).stage = .activated ∨
      (run tk m q init es).stage = .closed) :
    ∃ r o, (run tk m q init es).relT = some r ∧ (run tk m q init es).openT = some o ∧
      tk ≤ r ∧ (q = true ∨ m ≤ o) := by
  obtain ⟨_, hr, ho, hn, _, hc, _⟩ := reach_inv tk m q es
  have h1 := hn (by rcases hs with h | h | h | h | h <;> simp [h])
  have h2 := hc hs
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp h1
  obtain ⟨o, ho'⟩ := Option.ne_none_iff_exists'.mp h2
  exact ⟨r, o, hr', ho', hr r hr', ho o ho'⟩

/-- Every ended attempt leaves both passwords as they were and the candidate
not activated. -/
theorem ended_not_split (tk m : Nat) (q : Bool) (es : List Ev)
    (h : (run tk m q init es).stage = .ended) :
    (run tk m q init es).auth = .old ∧ (run tk m q init es).env = .old := by
  have hi := (reach_inv tk m q es).1
  unfold shape at hi; rw [h] at hi; exact hi.2

/-- A split exists only between the Auth call and activation, or after K's
closure of a candidate whose Auth call took (the forward split,
Auth on the new password and the envelope on the old one, recoverable with a new
Level 2, `PsweClosure.closed_recoverable`). -/
theorem split_only_authDone (tk m : Nat) (q : Bool) (es : List Ev)
    (h : (run tk m q init es).auth ≠ (run tk m q init es).env) :
    (run tk m q init es).stage = .authDone ∨ (run tk m q init es).stage = .closed := by
  have hi := (reach_inv tk m q es).1
  unfold shape at hi
  split at hi <;> simp_all

/-- In that state no stop, expiry or hold ends the attempt (PSWE closure), and the
completion activates and joins the passwords. -/
theorem authDone_no_end (tk m : Nat) (q : Bool) (es : List Ev)
    (hs : (run tk m q init es).stage = .authDone) :
    let s := run tk m q init es
    step tk m q s .stop = s ∧ step tk m q s .expire = s ∧ step tk m q s .hold = s ∧
      (step tk m q s .activate).stage = .activated ∧
      (step tk m q s .activate).auth = (step tk m q s .activate).env := by
  have hi := (reach_inv tk m q es).1
  unfold shape at hi; rw [hs] at hi
  intro s
  simp [s, step, hs, hi.1, hi.2.1]

/-- K's closure applies only after the mark and before activation, and a
closed candidate stays closed and never activated: the envelope keeps the old
password, which the owner knows. -/
theorem close_before_activation (tk m : Nat) (q : Bool) (s : S)
    (h : (step tk m q s .close).stage = .closed) (h0 : s.stage ≠ .closed) :
    s.stage = .marked ∨ s.stage = .authDone := by
  simp only [step] at h; split at h <;> simp_all

theorem closed_never_activated (tk m : Nat) (q : Bool) (es : List Ev)
    (h : (run tk m q init es).stage = .closed) (e : Ev) :
    (step tk m q (run tk m q init es) e).stage = .closed ∧
      (step tk m q (run tk m q init es) e).env = .old := by
  have hi := (reach_inv tk m q es).1
  unfold shape at hi; rw [h] at hi
  cases e <;> simp [step, h, hi.1, hi.2]

/-- The stop link is refused once Share B is released. -/
theorem stop_refused_after_release (tk m : Nat) (q : Bool) (s : S)
    (hs : s.stage ≠ .start ∧ s.stage ≠ .identity) : step tk m q s .stop = s := by
  simp [step, hs.1, hs.2]

/-! ## Examples -/

/-- The honest flow completes: identity, release at T_K, Share A at M,
candidate, mark, Auth call, activation. -/
example : (run 40 30 false init
    [.identity, .release 40, .openA 40, .candidate, .mark, .authCall true, .activate]).stage
    = .activated := by decide

/-- Classically, with M after T_K: K releases Share B at T_K, but Share A, the
root and the candidate wait for M. -/
example :
    (run 40 90 false init [.release 40]).relT = some 40 ∧
    (run 40 90 false init [.release 40, .openA 40, .candidate]).stage = .released ∧
    (run 40 90 false init [.release 40, .openA 90, .candidate]).stage = .candidate := by
  decide

/-- A compromised H that tries the release on day 39 gets nothing; on day 40 it
gets Share B (the declared limit 7.4 when no D was recorded). -/
example : (run 40 30 false init [.release 39]).relT = none ∧
    (run 40 30 false init [.release 39, .release 40]).relT = some 40 := by decide

/-- PSWE closure: after the Auth call, K's closure ends the attempt without
activation; Auth keeps the new password, the envelope the old one. -/
example :
    let s := run 40 30 false init [.release 40, .openA 40, .candidate, .mark, .authCall true, .close, .activate]
    s.stage = .closed ∧ s.auth = .new ∧ s.env = .old := by
  decide

/-- A safety hold after the Auth call is a pause: the attempt still activates. -/
example : (run 40 30 false init
    [.release 40, .openA 40, .candidate, .mark, .authCall true, .hold, .expire, .stop, .activate]).stage = .activated := by
  decide

end HeritageFormalSecurity.Level2Machine
