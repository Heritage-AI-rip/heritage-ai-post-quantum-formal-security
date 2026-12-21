/-!
# Options B and C with two stores, content versions and backups

Abstract model. Inputs: the rekey options B and C; assumptions on storage, not
checked in code: for packages whose content is in blobs, encrypted bodies and
escrows have separate retention and deletion cycles, replacing or removing an
escrow does not attest deletion of content versions, backup lifetime is
unconfirmed.

One package. Its body store holds versions; a version has a package key, a
content identifier and a live interval `[born, gone)` (`gone = none`: still
live). A replaced version stays live for the version retention `Rv` after its
replacement. Every backup of the body store is kept for `Rb`.

The adversary holds the material of a superseded generation: its root and the
escrows it opened, i.e. a set `K` of package keys of that time. It reads the
body store at time `a`, live or from any backup still kept, so it sees every
version live at some time `t` with `a - Rb ≤ t ≤ a`.
-/

namespace HeritageFormalSecurity.PackageStores

structure Ver where
  key : Nat
  content : Nat
  born : Nat
  gone : Option Nat
  deriving DecidableEq, Repr

def aliveAt (v : Ver) (t : Nat) : Prop :=
  v.born ≤ t ∧ ∀ g, v.gone = some g → t < g

/-- Closed form of "live at some `t` with `t ≤ a ≤ t + Rb`". -/
def reachable (Rb a : Nat) (v : Ver) : Bool :=
  decide (v.born ≤ a) &&
    match v.gone with
    | none => true
    | some g => decide (v.born < g) && decide (a < g + Rb)

theorem reachable_iff (Rb a : Nat) (v : Ver) :
    reachable Rb a v = true ↔ ∃ t, t ≤ a ∧ a ≤ t + Rb ∧ aliveAt v t := by
  unfold reachable aliveAt
  cases hg : v.gone with
  | none =>
    simp only [Bool.and_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨a, Nat.le_refl _, by omega, h, fun g hg' => by cases hg'⟩
    · rintro ⟨t, h1, _, h3, _⟩; omega
  | some g =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨min a (g - 1), by omega, by omega, by omega, ?_⟩
      intro g' hg'; cases hg'; omega
    · rintro ⟨t, h1, h2, h3, h4⟩
      have := h4 g rfl; omega

/-- Contents the adversary reads: versions it can reach whose key it holds. -/
def reads (K : List Nat) (Rb a : Nat) (h : List Ver) : List Nat :=
  (h.filter (fun v => K.contains v.key && reachable Rb a v)).map (·.content)

/-! ## Histories. Old key 0, content 0, rekey at `ρ`; keys ≥ 1 are fresh. -/

/-- B, package not edited: the body keeps key 0 across the rekey. -/
def histB : List Ver := [⟨0, 0, 0, none⟩]

/-- C: at the rekey a new version under fresh key 1; the old one is retained `Rv`. -/
def histC (Rv ρ : Nat) : List Ver := [⟨0, 0, 0, some (ρ + Rv)⟩, ⟨1, 0, ρ, none⟩]

/-- B with an edit at `x` (fresh key 2, content 1); the old version is retained `Rv`. -/
def histBedit (Rv x : Nat) : List Ver := [⟨0, 0, 0, some (x + Rv)⟩, ⟨2, 1, x, none⟩]

/-- Superseded material: the keys opened by the old generation's escrows. -/
def Kold : List Nat := [0]

/-! ### Case 1: superseded material against current bodies -/

/-- B: the old material reads the current body of an unedited package, at any time. -/
theorem B_reads_forever (Rb a : Nat) : reads Kold Rb a histB = [0] := by
  simp [reads, histB, Kold, reachable]

/-- C: the old material reads the content iff the body store is read before
the old version AND every backup holding it are gone. -/
theorem C_reads_iff (Rv Rb ρ a : Nat) (hρ : 0 < ρ) :
    reads Kold Rb a (histC Rv ρ) = [0] ↔ a < ρ + Rv + Rb := by
  have h0 : 0 < ρ + Rv := by omega
  unfold reads histC Kold reachable
  by_cases h : a < ρ + Rv + Rb
  · simp [h0, h]
  · simp [h0, h]

theorem C_reads_nothing_after (Rv Rb ρ a : Nat) (h : ρ + Rv + Rb ≤ a) :
    reads Kold Rb a (histC Rv ρ) = [] := by
  simp [reads, histC, Kold, reachable]; omega

/-! ### Case 2: content versions kept after an edit (B and C alike) -/

/-- The edited content (fresh key) is never read with old material. -/
theorem edit_new_content_unread (Rv Rb x a : Nat) :
    (1 : Nat) ∉ reads Kold Rb a (histBedit Rv x) := by
  simp [reads, histBedit, Kold, reachable]

/-- The pre-edit content stays readable until its version and backups expire. -/
theorem edit_old_version_iff (Rv Rb x a : Nat) (hx : 0 < x) :
    (0 : Nat) ∈ reads Kold Rb a (histBedit Rv x) ↔ a < x + Rv + Rb := by
  have h0 : 0 < x + Rv := by omega
  unfold reads histBedit Kold reachable
  by_cases h : a < x + Rv + Rb
  · simp [h0, h]
  · simp [h0, h]

/-! ### Case 3: backups not yet expired

Covered by `Rb` above: with `Rv = 0` (old version deleted at once), C still
leaks for `Rb` after the rekey. -/

example (Rb ρ a : Nat) (hρ : 0 < ρ) : reads Kold Rb a (histC 0 ρ) = [0] ↔ a < ρ + Rb := by
  rw [C_reads_iff _ _ _ _ hρ]; omega

/-! ## Gain of C over B

Same content (0) in both. With bodies stored together with their escrows, the
adversary that holds the old escrows also held the body of that time, so C
adds nothing: the content was already read. -/

/-- Co-located copy at `te < ρ`: the content is read under C too. -/
theorem colocated_no_gain (Rv ρ te : Nat) (h : te < ρ) :
    reads Kold 0 te (histC Rv ρ) = [0] := by
  rw [C_reads_iff _ _ _ _ (by omega)]; omega

/-- Separate stores: an adversary that has the old escrows but reads the body
store only at `a ≥ ρ + Rv + Rb` reads the content under B and nothing under C. -/
theorem separate_stores_gain (Rv Rb ρ a : Nat) (h : ρ + Rv + Rb ≤ a) :
    reads Kold Rb a histB = [0] ∧ reads Kold Rb a (histC Rv ρ) = [] :=
  ⟨B_reads_forever Rb a, C_reads_nothing_after Rv Rb ρ a h⟩

/-! ## Intermediate option M: re-encrypt only separately stored bodies, and
delete their previous versions at the rekey (`Rv = 0`).

For a separately stored body, M is C with `Rv = 0`: the gain holds from
`ρ + Rb`. For a co-located body M is B, and `colocated_no_gain` shows C would
have added nothing there. -/

def histM (ρ : Nat) : List Ver := histC 0 ρ

theorem M_separate_gain (Rb ρ a : Nat) (h : ρ + Rb ≤ a) :
    reads Kold Rb a (histM ρ) = [] :=
  C_reads_nothing_after 0 Rb ρ a (by omega)

/-- Deleting old versions without re-encrypting (B + purge) does not help an
unedited package: its current body is still under the old key. -/
theorem purge_alone_no_gain (Rb a : Nat) : reads Kold Rb a histB = [0] :=
  B_reads_forever Rb a

/-- Version purge at edit closes case 2 after `Rb`. -/
theorem edit_purge_closes (Rb x a : Nat) (hx : 0 < x) (h : x + Rb ≤ a) :
    (0 : Nat) ∉ reads Kold Rb a (histBedit 0 x) := by
  rw [edit_old_version_iff _ _ _ _ hx]; omega

/-! ## Non-vacuity -/

example : reads Kold 10 5 (histC 3 4) = [0] := by decide
example : reads Kold 10 17 (histC 3 4) = [] := by decide

end HeritageFormalSecurity.PackageStores
