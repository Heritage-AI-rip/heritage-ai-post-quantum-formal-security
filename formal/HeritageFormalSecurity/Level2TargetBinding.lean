import HeritageFormalSecurity.Level2Wait

/-!
# The Level 2 target device at K, between completion and commit

When a Level 2 attempt completes, K records the new device of the
attempt (the target) before the candidate key generation is activated and long
before the rotation commits. This module compares three rules for the status of
that target at K:

- `today`: the target is an active device from completion on, and nothing
  revokes it when the attempt ends early.
- `cutAtActivation`: the target serves only the steps of its candidate until
  activation, and K revokes it in the same transaction when the attempt is
  closed before activation; from activation on it is an active device.
- `provisional`: the target is provisional, tied to its operation, from
  completion until the commit; K revokes it in the same transaction on a
  closure before activation and on a rollback after activation; it becomes an
  active device only at the commit.

Heritage 1.0 adopts the provisional rule, as a default denial: every check at K
that needs an active device refuses a provisional one, and only the steps of
its own operation accept it. The commit is the transaction in which K records
the rotation as committed; no rollback exists after it.

General device actions at K are modelled by two: a direct check-in D, which
moves K's time record, and the owner's deletion at K, which removes the owner's
material. Both need an active device. K checks the steps of the candidate
itself against the candidate's own key, not against the status of a device, so
the model does not gate them on that status. A revoked device is final: the
target of a new attempt is a new binding, never a revoked one.

The model allows a rollback at any point between activation and commit. A
rotation's rollback ends earlier, when K records H's activation with its
receipt, so the model covers more traces than the design.

Times are recorded with `max`, so no ordering of the trace is assumed. The base
of G is `PresenceRules.base rel direct`; the base of L2W is
`Level2Wait.baseK rel direct act`, whose activation term keeps the latest
activation, also one later rolled back.

Not modelled: H's side and the client (the device locator and the signing
identity of the target, and a new attempt on the same installation), the
owner's token, and the challenge of a direct check-in (K checks the exact
device and its active status when it issues the challenge, when it consumes it
and when it records the check-in, under the owner's lock; the model has one
serial check). The safety hold of a rotation is outside this module.
-/

namespace HeritageFormalSecurity.Level2TargetBinding

open HeritageFormalSecurity.PresenceRules
open HeritageFormalSecurity.Level2Wait

inductive Rule
  | today
  | cutAtActivation
  | provisional
  deriving DecidableEq, Repr

inductive Status
  | none
  | active
  | provisional
  | revoked
  deriving DecidableEq, Repr

/-- The phase of the owner's Level 2 candidate at K. -/
inductive Phase
  | idle
  | prepared
  | activated
  | committed
  | closed
  deriving DecidableEq, Repr

structure St where
  status : Nat → Status
  target : Option Nat
  phase : Phase
  rel : Nat
  direct : Nat
  act : Nat
  material : Bool

inductive Ev
  | complete (d : Nat)
  | activate (t : Nat)
  | close
  | rollback
  | commit
  | checkIn (d t : Nat)
  | delete (d : Nat)
  deriving DecidableEq, Repr

def init (dev : Nat) : St :=
  ⟨fun x => if x = dev then .active else .none, none, .idle, 0, 0, 0, true⟩

def setStatus (s : St) (d : Nat) (v : Status) : St :=
  { s with status := fun x => if x = d then v else s.status x }

/-- One candidate at a time; the target is a new binding: never active, never revoked. -/
def canComplete (s : St) (d : Nat) : Bool :=
  (s.phase == .idle || s.phase == .committed || s.phase == .closed) && s.status d == .none

def onComplete : Rule → Status
  | .today => .active
  | _ => .provisional

/-- Set the status of the candidate's target, if any. -/
def targetSet (s : St) (v : Status) : St :=
  match s.target with
  | some d => setStatus s d v
  | none => s

/-- Apply `targetSet` when the rule asks for it. -/
def byRule (r : Rule) (applies : Rule → Bool) (v : Status) (s : St) : St :=
  if applies r then targetSet s v else s

def step (r : Rule) (s : St) : Ev → St
  | .complete d =>
    if canComplete s d then
      { setStatus s d (onComplete r) with target := some d, phase := .prepared }
    else s
  | .activate t =>
    if s.phase = .prepared then
      byRule r (· == .cutAtActivation) .active { s with phase := .activated, act := max s.act t }
    else s
  | .close =>
    if s.phase = .prepared then
      byRule r (· != .today) .revoked { s with phase := .closed }
    else s
  | .rollback =>
    if s.phase = .activated then
      byRule r (· == .provisional) .revoked { s with phase := .closed }
    else s
  | .commit =>
    if s.phase = .activated then
      byRule r (· == .provisional) .active { s with phase := .committed }
    else s
  | .checkIn d t =>
    if s.status d = .active then { s with direct := max s.direct t } else s
  | .delete d =>
    if s.status d = .active then { s with material := false } else s

def run (r : Rule) (s : St) (es : List Ev) : St := es.foldl (step r) s

def baseG (s : St) : Nat := base s.rel s.direct

def baseL2 (s : St) : Nat := baseK s.rel s.direct s.act

/-! ## Bookkeeping -/

section
variable (r : Rule) (a : Rule → Bool) (v : Status) (s : St)

@[simp] theorem byRule_rel : (byRule r a v s).rel = s.rel := by
  unfold byRule targetSet; split <;> (try split) <;> rfl
@[simp] theorem byRule_direct : (byRule r a v s).direct = s.direct := by
  unfold byRule targetSet; split <;> (try split) <;> rfl
@[simp] theorem byRule_act : (byRule r a v s).act = s.act := by
  unfold byRule targetSet; split <;> (try split) <;> rfl
@[simp] theorem byRule_material : (byRule r a v s).material = s.material := by
  unfold byRule targetSet; split <;> (try split) <;> rfl
@[simp] theorem byRule_phase : (byRule r a v s).phase = s.phase := by
  unfold byRule targetSet; split <;> (try split) <;> rfl
@[simp] theorem byRule_target : (byRule r a v s).target = s.target := by
  unfold byRule targetSet; split <;> (try split) <;> rfl

theorem byRule_other (e : Nat) (h : ∀ d, s.target = some d → d ≠ e) :
    (byRule r a v s).status e = s.status e := by
  unfold byRule targetSet
  split
  · split
    · rename_i d hd; have := h d hd; simp [setStatus]; intro he; exact absurd he.symm this
    · rfl
  · rfl
end

/-! ## A closed attempt moves no base -/

/-- Events of the target alone. -/
def byTarget (d : Nat) : Ev → Bool
  | .checkIn x _ => x == d
  | .delete x => x == d
  | _ => false

theorem general_refused (r : Rule) (s : St) (d t : Nat) (h : s.status d ≠ .active) :
    step r s (.checkIn d t) = s ∧ step r s (.delete d) = s := by
  simp [step, h]

theorem target_only_noop (r : Rule) (d : Nat) :
    ∀ (es : List Ev) (s : St), s.status d ≠ .active → (∀ e ∈ es, byTarget d e = true) →
      run r s es = s := by
  intro es
  induction es with
  | nil => intro s _ _; rfl
  | cons e es ih =>
    intro s hs hall
    have he := hall e (by simp)
    have hrest : ∀ e ∈ es, byTarget d e = true := fun x hx => hall x (by simp [hx])
    cases e with
    | checkIn x t =>
      simp [byTarget] at he; subst he
      simp only [run, List.foldl]
      rw [(general_refused r s x t hs).1]; exact ih s hs hrest
    | delete x =>
      simp [byTarget] at he; subst he
      simp only [run, List.foldl]
      rw [(general_refused r s x 0 hs).2]; exact ih s hs hrest
    | _ => simp [byTarget] at he

/-- Under either proposed rule, an attempt closed before activation, whatever
its target sent meanwhile, moves neither base and keeps the owner's material. -/
theorem closed_attempt_moves_nothing (r : Rule) (hr : r ≠ .today) (s : St) (d : Nat)
    (hc : canComplete s d = true) (es : List Ev) (hes : ∀ e ∈ es, byTarget d e = true) :
    baseG (run r (step r s (.complete d)) (es ++ [.close])) = baseG s ∧
    baseL2 (run r (step r s (.complete d)) (es ++ [.close])) = baseL2 s ∧
    (run r (step r s (.complete d)) (es ++ [.close])).material = s.material := by
  have hprov : (step r s (.complete d)).status d = .provisional := by
    cases r <;> simp_all [step, setStatus, onComplete]
  have hnot : (step r s (.complete d)).status d ≠ .active := by rw [hprov]; simp
  have hnoop := target_only_noop r d es _ hnot hes
  have hph : (step r s (.complete d)).phase = .prepared := by simp [step, hc]
  simp only [run, List.foldl_append] at hnoop ⊢
  rw [hnoop]
  simp [step, hc, setStatus, baseG, baseL2]

/-- Today the same attempt moves both bases through a D from its target. -/
theorem today_closed_attempt_moves_bases :
    baseG (run .today (init 0) [.complete 1, .checkIn 1 100, .close]) = 100 ∧
    baseL2 (run .today (init 0) [.complete 1, .checkIn 1 100, .close]) = 100 ∧
    baseG (init 0) = 0 := by
  decide

/-- Today the target of an unfinished attempt can delete the owner's material. -/
theorem today_target_deletes :
    (run .today (init 0) [.complete 1, .delete 1]).material = false := by
  decide

/-! ## A D of another active device still moves the bases -/

theorem other_device_moves (r : Rule) (s : St) (e t : Nat) (h : s.status e = .active) :
    (step r s (.checkIn e t)).direct = max s.direct t := by
  simp [step, h]

/-- No step on the candidate changes the status of a device other than its target. -/
theorem other_status_kept (r : Rule) (s : St) (e : Nat) (ev : Ev)
    (ht : ∀ d, s.target = some d → d ≠ e) (hc : ∀ d, ev = .complete d → d ≠ e) :
    (step r s ev).status e = s.status e := by
  cases ev with
  | complete d =>
    have hde := hc d rfl
    simp only [step]; split
    · simp [setStatus]; intro he; exact absurd he.symm hde
    · rfl
  | activate t =>
    simp only [step]; split
    · exact byRule_other r _ _ _ e (by simpa using ht)
    · rfl
  | close =>
    simp only [step]; split
    · exact byRule_other r _ _ _ e (by simpa using ht)
    · rfl
  | rollback =>
    simp only [step]; split
    · exact byRule_other r _ _ _ e (by simpa using ht)
    · rfl
  | commit =>
    simp only [step]; split
    · exact byRule_other r _ _ _ e (by simpa using ht)
    · rfl
  | checkIn d t => simp only [step]; split <;> rfl
  | delete d => simp only [step]; split <;> rfl

/-! ## An activation later rolled back still counts in T_K -/

theorem act_monotone (r : Rule) (s : St) (ev : Ev) : s.act ≤ (step r s ev).act := by
  cases ev <;> simp only [step] <;> split <;> simp [setStatus] <;> omega

theorem act_run_monotone (r : Rule) :
    ∀ (es : List Ev) (s : St), s.act ≤ (run r s es).act := by
  intro es
  induction es with
  | nil => intro s; exact Nat.le_refl _
  | cons e es ih =>
    intro s
    exact Nat.le_trans (act_monotone r s e) (ih (step r s e))

/-- Under every rule, an activation at `t` keeps the base of L2W at or after
`t` through any later rollback. -/
theorem activation_counts (r : Rule) (s : St) (t : Nat) (h : s.phase = .prepared)
    (es : List Ev) : t ≤ baseL2 (run r (step r s (.activate t)) es) := by
  have h1 : t ≤ (step r s (.activate t)).act := by simp [step, h]; omega
  have h2 := act_run_monotone r es (step r s (.activate t))
  simp only [baseL2, baseK, base]; omega

/-! ## No general action for an unfinished target -/

/-- The provisional rule: while the candidate is open, its target is never an
active device. -/
def Inv (s : St) : Prop :=
  ∀ d, s.target = some d → (s.phase = .prepared ∨ s.phase = .activated) →
    s.status d = .provisional

theorem inv_init (dev : Nat) : Inv (init dev) := by
  intro d h; simp [init] at h

theorem inv_step (s : St) (ev : Ev) (h : Inv s) : Inv (step .provisional s ev) := by
  intro d hd hp
  cases ev with
  | complete x =>
    simp only [step] at hd hp ⊢
    split at hd
    · rename_i hc; simp at hd; subst hd; simp [hc, setStatus, onComplete]
    · rename_i hc; simp [hc] at hp ⊢; exact h d hd hp
  | activate t =>
    by_cases hph : s.phase = .prepared
    · simp [step, hph, byRule] at hd hp ⊢
      exact h d hd (Or.inl hph)
    · simp only [step, hph, ite_false] at hd hp ⊢
      exact h d hd (by rcases hp with hp | hp <;> simp_all)
  | close =>
    by_cases hph : s.phase = .prepared
    · simp [step, hph] at hp
    · simp only [step, hph, ite_false] at hd hp ⊢
      exact h d hd (by rcases hp with hp | hp <;> simp_all)
  | rollback =>
    by_cases hph : s.phase = .activated
    · simp [step, hph] at hp
    · simp only [step, hph, ite_false] at hd hp ⊢
      exact h d hd (by rcases hp with hp | hp <;> simp_all)
  | commit =>
    by_cases hph : s.phase = .activated
    · simp [step, hph] at hp
    · simp only [step, hph, ite_false] at hd hp ⊢
      exact h d hd (by rcases hp with hp | hp <;> simp_all)
  | checkIn x t =>
    by_cases hs : s.status x = .active
    · simp only [step, hs, ite_true] at hd hp ⊢; exact h d hd hp
    · simp only [step, hs, ite_false] at hd hp ⊢; exact h d hd hp
  | delete x =>
    by_cases hs : s.status x = .active
    · simp only [step, hs, ite_true] at hd hp ⊢; exact h d hd hp
    · simp only [step, hs, ite_false] at hd hp ⊢; exact h d hd hp

theorem inv_run : ∀ (es : List Ev) (s : St), Inv s → Inv (run .provisional s es) := by
  intro es
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (inv_step s e h)

/-- Under the provisional rule, in every reachable state with an open
candidate, its target can neither send D nor delete the owner's material. -/
theorem provisional_no_general_action (dev : Nat) (es : List Ev) (d t : Nat)
    (hd : (run .provisional (init dev) es).target = some d)
    (hp : (run .provisional (init dev) es).phase = .prepared ∨
          (run .provisional (init dev) es).phase = .activated) :
    step .provisional (run .provisional (init dev) es) (.checkIn d t) =
        run .provisional (init dev) es ∧
    step .provisional (run .provisional (init dev) es) (.delete d) =
        run .provisional (init dev) es := by
  have hi := inv_run es (init dev) (inv_init dev) d hd hp
  exact general_refused _ _ d t (by rw [hi]; simp)

/-- Under the provisional rule, a revoked device stays revoked: no later
completion reuses it and no commit makes it active. -/
theorem revoked_step (s : St) (ev : Ev) (x : Nat) (hi : Inv s)
    (h : s.status x = .revoked) : (step .provisional s ev).status x = .revoked := by
  cases ev with
  | complete d =>
    simp only [step]; split
    · rename_i hc
      have hd : d ≠ x := by
        intro hdx; subst hdx; simp [canComplete, h] at hc
      simp only [setStatus]; split
      · rename_i hx; exact absurd hx.symm hd
      · exact h
    · exact h
  | activate t =>
    simp only [step]; split
    · simp [byRule]; exact h
    · exact h
  | close =>
    simp only [step]; split
    · simp only [byRule, targetSet]; split
      · split
        · simp only [setStatus]; split <;> simp_all
        · exact h
      · exact h
    · exact h
  | rollback =>
    simp only [step]; split
    · simp only [byRule, targetSet]; split
      · split
        · simp only [setStatus]; split <;> simp_all
        · exact h
      · exact h
    · exact h
  | commit =>
    simp only [step]; split
    · rename_i hph
      simp only [byRule, targetSet]; split
      · split
        · rename_i d hd
          simp only [setStatus]; split
          · rename_i hx; subst hx
            have := hi x hd (Or.inr hph); simp_all
          · exact h
        · exact h
      · exact h
    · exact h
  | checkIn d t => simp only [step]; split <;> exact h
  | delete d => simp only [step]; split <;> exact h

theorem revoked_final (dev x : Nat) (es es' : List Ev)
    (h : (run .provisional (init dev) es).status x = .revoked) :
    (run .provisional (init dev) (es ++ es')).status x = .revoked := by
  have key : ∀ (es' : List Ev) (s : St), Inv s → s.status x = .revoked →
      (run .provisional s es').status x = .revoked := by
    intro es'
    induction es' with
    | nil => intro s _ h; exact h
    | cons e es' ih =>
      intro s hi h
      exact ih _ (inv_step s e hi) (revoked_step s e x hi h)
  have hi := inv_run es (init dev) (inv_init dev)
  simp only [run, List.foldl_append]
  exact key es' _ hi h

/-- Under the provisional rule, a target whose rotation is rolled back is
revoked, and one whose rotation commits becomes an active device. -/
theorem provisional_rollback_revokes :
    (run .provisional (init 0) [.complete 1, .activate 5, .rollback]).status 1 = .revoked ∧
    (run .provisional (init 0) [.complete 1, .activate 5, .commit]).status 1 = .active := by
  decide

/-- The cut at activation: between activation and commit the target sends D,
which moves both bases, and can delete the owner's material. -/
theorem cut_target_acts_before_commit :
    (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9]).phase = .activated ∧
    baseG (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9]) = 9 ∧
    baseL2 (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9]) = 9 ∧
    (run .cutAtActivation (init 0) [.complete 1, .activate 5, .delete 1]).material = false := by
  decide

/-- The cut at activation: after a rollback the target stays an active device
on the restored generation, and the D it sent stays recorded. -/
theorem cut_rollback_keeps_target :
    (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9, .rollback]).phase = .closed ∧
    (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9, .rollback]).status 1 = .active ∧
    baseG (run .cutAtActivation (init 0) [.complete 1, .activate 5, .checkIn 1 9, .rollback]) = 9 := by
  decide

end HeritageFormalSecurity.Level2TargetBinding
