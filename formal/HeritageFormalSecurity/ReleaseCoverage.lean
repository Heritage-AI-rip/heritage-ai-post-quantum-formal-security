/-!
# Release coverage across one check-in: retire at commit or at publication

Abstract model of one release generation handoff, from `E` to `E+1`, after a
check-in through H. A beneficiary grant needs both shares of one generation:
H must be able to select the generation with its Share A and receipts, and K
must serve it with the complete Share B set.

The steps are the client's: K records the parent (`kCommit t`, the presence at
time `t`), H records the parent (`hCommit`), the Share B set reaches K
(`kChild`), the child receipts reach H (`hChild`). Two steps exist only in the
second rule: H selects the complete new generation (`hSelect`) and K publishes
it (`kPublish`). There is no other step: an owner who stops acting stops the
handoff where it is.

Two rules for the previous generation's Share B at K:

- `atCommit`: K selects `E+1` and deletes `E`'s Share B at the parent commit.
  Coverage holds exactly before that commit or after the last child receipt
  (`atCommit_covered_iff`); between them, no generation has both shares
  (`atCommit_gap_after_k`, `atCommit_gap_after_h`, `atCommit_gap_partial`).
- `atPublish`: presence counts at the parent commit as before, but `E` stays the
  generation both serve until H has selected a complete `E+1`; K deletes `E`'s
  Share B only when it publishes `E+1`, after H's selection. Coverage holds in
  every reachable state (`atPublish_covered`).

In both rules the grant gate counts the same presence time
(`presence_same`, `no_early_release`), so the second rule adds no early
release. The previous generation's Share B is deleted exactly at publication,
and then H no longer selects it (`atPublish_old_retired`,
`atPublish_old_unused`).

A separate timing point: H admits K's receipt only if its signed time lies in
the intent's bounds. If K checks the time it is about to sign against those
bounds before the destructive work, every receipt it signs is admitted, and a
refused check commits nothing (`checked_commit_admitted`, `checked_refusal_inert`);
without the check, a live authority at the bound and a later signed time give a
receipt H never admits (`unchecked_stranded`), and a signed time floored to the
second can fall before the creation time (`floor_below_created`).
-/

namespace HeritageFormalSecurity.ReleaseCoverage

inductive Rule | atCommit | atPublish
  deriving DecidableEq, Repr

structure St where
  kCommitted : Bool
  hCommitted : Bool
  kChildren : Bool
  hChildren : Bool
  hSelNew : Bool
  kPubNew : Bool
  oldB : Bool
  presence : Nat
  deriving DecidableEq, Repr

/-- Before the check-in: generation `E` complete at both, last presence `p`. -/
def init (p : Nat) : St := ⟨false, false, false, false, false, false, true, p⟩

inductive Step
  | kCommit (t : Nat)
  | hCommit
  | kChild
  | hChild
  | hSelect
  | kPublish
  deriving DecidableEq, Repr

def step : Rule → St → Step → St
  | .atCommit, s, .kCommit t =>
      if !s.kCommitted && decide (s.presence ≤ t) then
        { s with kCommitted := true, oldB := false, presence := t } else s
  | .atPublish, s, .kCommit t =>
      if !s.kCommitted && decide (s.presence ≤ t) then
        { s with kCommitted := true, presence := t } else s
  | _, s, .hCommit =>
      if s.kCommitted && !s.hCommitted then { s with hCommitted := true } else s
  | _, s, .kChild => if s.hCommitted then { s with kChildren := true } else s
  | _, s, .hChild => if s.kChildren then { s with hChildren := true } else s
  | .atCommit, s, .hSelect => s
  | .atPublish, s, .hSelect =>
      if s.hCommitted && s.hChildren && s.kChildren then { s with hSelNew := true } else s
  | .atCommit, s, .kPublish => s
  | .atPublish, s, .kPublish =>
      if s.hSelNew && s.kChildren then { s with kPubNew := true, oldB := false } else s

def run (r : Rule) (s : St) : List Step → St
  | [] => s
  | e :: es => run r (step r s e) es

/-- H can prepare a grant from `E` (old) or from `E+1` (new). -/
def hOld : Rule → St → Bool
  | .atCommit, s => !s.hCommitted
  | .atPublish, s => !s.hSelNew

def hNew : Rule → St → Bool
  | .atCommit, s => s.hCommitted && s.hChildren
  | .atPublish, s => s.hSelNew

/-- K can serve `E` (old) or `E+1` (new). In `atPublish` K honours H's
authenticated selection of the complete `E+1` before its own publication. -/
def kOld : Rule → St → Bool
  | .atCommit, s => !s.kCommitted && s.oldB
  | .atPublish, s => !s.kPubNew && s.oldB

def kNew : Rule → St → Bool
  | .atCommit, s => s.kCommitted && s.kChildren
  | .atPublish, s => s.kChildren && (s.kPubNew || s.hSelNew)

/-- Some generation has both shares. -/
def covered (r : Rule) (s : St) : Bool :=
  (hOld r s && kOld r s) || (hNew r s && kNew r s)

/-- The grant gate: a usable generation and the window since the latest presence. -/
def grant (r : Rule) (s : St) (w t : Nat) : Bool :=
  covered r s && decide (s.presence + w ≤ t)

/-! ## Retire at commit -/

def invC (s : St) : Prop :=
  (s.hCommitted = true → s.kCommitted = true) ∧
  (s.kChildren = true → s.hCommitted = true) ∧
  (s.hChildren = true → s.kChildren = true) ∧
  s.oldB = !s.kCommitted

theorem invC_init (p : Nat) : invC (init p) := by
  simp [invC, init]

theorem invC_step (s : St) (e : Step) (h : invC s) : invC (step .atCommit s e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e <;> simp only [step] <;> (try split) <;> simp_all [invC]

theorem invC_run (s : St) (es : List Step) (h : invC s) : invC (run .atCommit s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (invC_step s e h)

theorem atCommit_covered_iff (p : Nat) (es : List Step) :
    let s := run .atCommit (init p) es
    covered .atCommit s = true ↔ (s.kCommitted = false ∨ s.hChildren = true) := by
  obtain ⟨h1, h2, h3, h4⟩ := invC_run (init p) es (invC_init p)
  generalize run .atCommit (init p) es = s at *
  cases hk : s.kCommitted <;> cases hh : s.hCommitted <;> cases hc : s.kChildren <;>
    cases hd : s.hChildren <;> simp_all [covered, hOld, kOld, hNew, kNew]

/-- K has committed and nothing else came: no generation has both shares. -/
theorem atCommit_gap_after_k :
    covered .atCommit (run .atCommit (init 0) [.kCommit 1]) = false := by decide

/-- H recorded the parent too, before any child. -/
theorem atCommit_gap_after_h :
    covered .atCommit (run .atCommit (init 0) [.kCommit 1, .hCommit]) = false := by decide

/-- The whole Share B set is at K, the last child receipt not at H. -/
theorem atCommit_gap_partial :
    covered .atCommit (run .atCommit (init 0) [.kCommit 1, .hCommit, .kChild]) = false := by
  decide

theorem atCommit_complete :
    covered .atCommit
      (run .atCommit (init 0) [.kCommit 1, .hCommit, .kChild, .hChild]) = true := by decide

/-! ## Retire at publication -/

def invP (s : St) : Prop :=
  (s.hCommitted = true → s.kCommitted = true) ∧
  (s.kChildren = true → s.hCommitted = true) ∧
  (s.hChildren = true → s.kChildren = true) ∧
  (s.hSelNew = true → s.hCommitted = true ∧ s.hChildren = true ∧ s.kChildren = true) ∧
  (s.kPubNew = true → s.hSelNew = true) ∧
  s.oldB = !s.kPubNew

theorem invP_init (p : Nat) : invP (init p) := by
  simp [invP, init]

theorem invP_step (s : St) (e : Step) (h : invP s) : invP (step .atPublish s e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases e <;> simp only [step] <;> (try split) <;> simp_all [invP]

theorem invP_run (s : St) (es : List Step) (h : invP s) : invP (run .atPublish s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (invP_step s e h)

/-- Coverage in every reachable state, wherever the client stops. -/
theorem atPublish_covered (p : Nat) (es : List Step) :
    covered .atPublish (run .atPublish (init p) es) = true := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := invP_run (init p) es (invP_init p)
  generalize run .atPublish (init p) es = s at *
  cases hs : s.hSelNew <;> cases hp : s.kPubNew <;> simp_all [covered, hOld, kOld, hNew, kNew]

/-- The previous generation's Share B is deleted exactly at publication, which
comes after H's selection of the complete next generation. -/
theorem atPublish_old_retired (p : Nat) (es : List Step) :
    let s := run .atPublish (init p) es
    (s.oldB = false ↔ s.kPubNew = true) ∧
    (s.kPubNew = true → s.hSelNew = true ∧ s.kChildren = true ∧ s.hChildren = true) := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := invP_run (init p) es (invP_init p)
  generalize run .atPublish (init p) es = s at *
  refine ⟨?_, fun hp => ?_⟩
  · rw [h6]; cases s.kPubNew <;> simp
  · have := h5 hp
    exact ⟨this, (h4 this).2.2, (h4 this).2.1⟩

/-- Once H has selected the next generation it no longer selects the old one. -/
theorem atPublish_old_unused (s : St) (h : s.hSelNew = true) : hOld .atPublish s = false := by
  simp [hOld, h]

/-! ## The same presence, so no early release -/

theorem step_presence (r₁ r₂ : Rule) (s₁ s₂ : St) (e : Step)
    (hk : s₁.kCommitted = s₂.kCommitted) (hh : s₁.hCommitted = s₂.hCommitted)
    (hc : s₁.kChildren = s₂.kChildren) (hp : s₁.presence = s₂.presence) :
    (step r₁ s₁ e).kCommitted = (step r₂ s₂ e).kCommitted ∧
    (step r₁ s₁ e).hCommitted = (step r₂ s₂ e).hCommitted ∧
    (step r₁ s₁ e).kChildren = (step r₂ s₂ e).kChildren ∧
    (step r₁ s₁ e).presence = (step r₂ s₂ e).presence := by
  cases r₁ <;> cases r₂ <;> cases e <;> simp only [step] <;> (try split) <;> (try split) <;>
    simp_all

/-- Both rules move the presence time identically on every trace. -/
theorem presence_same (p : Nat) (es : List Step) :
    (run .atCommit (init p) es).presence = (run .atPublish (init p) es).presence := by
  suffices ∀ s₁ s₂ : St, s₁.kCommitted = s₂.kCommitted → s₁.hCommitted = s₂.hCommitted →
      s₁.kChildren = s₂.kChildren → s₁.presence = s₂.presence →
      (run .atCommit s₁ es).presence = (run .atPublish s₂ es).presence from
    this _ _ rfl rfl rfl rfl
  induction es with
  | nil => intro s₁ s₂ _ _ _ hp; exact hp
  | cons e es ih =>
    intro s₁ s₂ hk hh hc hp
    obtain ⟨a, b, c, d⟩ := step_presence .atCommit .atPublish s₁ s₂ e hk hh hc hp
    exact ih _ _ a b c d

/-- A grant, from either generation, waits the window after the latest presence. -/
theorem no_early_release (r : Rule) (s : St) (w t : Nat) (h : grant r s w t = true) :
    s.presence + w ≤ t := by
  simp only [grant, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The presence of the check-in counts at once, in both rules. -/
theorem presence_at_commit (r : Rule) (p t : Nat) (h : p ≤ t) :
    (step r (init p) (.kCommit t)).presence = t := by
  cases r <;> simp [step, init, h]

/-! ## The signed time against the intent's bounds -/

/-- H admits a receipt whose signed time is in `[created, expires]`. -/
def admits (created expires signed : Nat) : Bool :=
  decide (created ≤ signed) && decide (signed ≤ expires)

/-- K commits, deletes and signs time `signed` when H's live authority came at
`live ≤ expires`; with `checked`, only if H would admit that time. -/
def kSigns (checked : Bool) (created expires live signed : Nat) : Option Nat :=
  if live ≤ expires ∧ (checked = false ∨ admits created expires signed = true) then
    some signed else none

theorem checked_commit_admitted (c e a s x : Nat) (h : kSigns true c e a s = some x) :
    admits c e x = true := by
  unfold kSigns at h
  split at h
  · rename_i hc
    cases h
    rcases hc.2 with h' | h'
    · cases h'
    · exact h'
  · cases h

/-- A refused check commits nothing, so the old coverage stays. -/
theorem checked_refusal_inert (c e a s : Nat) (h : admits c e s = false) :
    kSigns true c e a s = none := by
  simp [kSigns, h]

/-- Without the check: authority live at the bound, K's transaction later. -/
theorem unchecked_stranded :
    kSigns false 0 10 10 11 = some 11 ∧ admits 0 10 11 = false := by decide

/-- A signed time floored to the second (milliseconds here) falls before a
creation time inside the same second. -/
theorem floor_below_created :
    admits 1500 240000 (1700 / 1000 * 1000) = false := by decide

end HeritageFormalSecurity.ReleaseCoverage
