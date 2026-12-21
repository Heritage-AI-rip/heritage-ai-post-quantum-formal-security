/-!
# Grant suite bound to the registered session

Abstract model of the candidate design. It models only the suite choice,
not the cryptography of its two constructors: `h7s1`, the classical suite
(P-256), and `h7s2`, the hybrid suite (P-256 + ML-KEM). The constructor names
are the model's historical names for these two classes, not wire labels of an
implementation.

- A claim session has a current P-256 claim key and a KEM binding history:
  claim-key thumbprint ↦ KEM digest, written once per key before the grant.
- Activation with a KEM key binds it to the current claim key.
- Rebind (pre-grant) replaces the claim key and leaves the KEM columns alone.
- The suite served is h7s2 iff the binding names the current claim key.
-/

namespace HeritageFormalSecurity.GrantSuite

inductive Suite | h7s1 | h7s2
  deriving DecidableEq, Repr

structure Session where
  claimKey : Nat
  /-- KEM binding: (thumbprint it names, KEM digest), if any. -/
  kemBinding : Option (Nat × Nat)
  /-- Every claim key that was ever bound to a KEM key (immutable history). -/
  history : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Activation with an optional KEM key. -/
def activate (claimKey : Nat) (kem : Option Nat) : Session :=
  match kem with
  | some d => ⟨claimKey, some (claimKey, d), [(claimKey, d)]⟩
  | none => ⟨claimKey, none, []⟩

/-- API rebind check: the KEM offered must equal the KEM kept for that claim
key in the history (none if the key was never bound). -/
def keptKem (s : Session) (key : Nat) : Option Nat :=
  (s.history.find? (·.1 == key)).map (·.2)

/-- Rebind to a new claim key, offering `kem`. Accepted iff the check passes.
The SQL function changes only the claim key; KEM columns are untouched. -/
def rebind (s : Session) (newKey : Nat) (kem : Option Nat) : Option Session :=
  if keptKem s newKey = kem then some { s with claimKey := newKey } else none

/-- Suite chosen for the grant: from the live readback, which reports the KEM
key only if its binding names the current claim key. -/
def servedSuite (s : Session) : Suite :=
  match s.kemBinding with
  | some (t, _) => if t = s.claimKey then .h7s2 else .h7s1
  | none => .h7s1

def registeredHybrid (s : Session) : Prop := s.kemBinding.isSome

/-- Per-key property: as long as the claim key is the one the KEM was bound
to, the served suite is h7s2. -/
theorem hybrid_same_key_gets_hybrid_suite (k d : Nat) :
    servedSuite (activate k (some d)) = .h7s2 := by
  simp [activate, servedSuite]

/-- A rebind back to a key that WAS bound requires offering the same KEM key. -/
theorem rebind_to_bound_key_needs_same_kem (s : Session) (key : Nat) (kem : Option Nat)
    (s' : Session) (h : rebind s key kem = some s') : keptKem s key = kem := by
  unfold rebind at h
  split at h
  · assumption
  · simp at h

/-- Counterexample to the SESSION-level property: a session registered for the
hybrid suite is rebound, before the grant, to a fresh claim key offered without
a KEM key. The rebind is accepted and the served suite becomes h7s1. -/
example :
    let s := activate 10 (some 99)
    registeredHybrid s ∧
    ∃ s', rebind s 11 none = some s' ∧ servedSuite s' = .h7s1 := by
  refine ⟨by simp [registeredHybrid, activate], ?_⟩
  exact ⟨{ claimKey := 11, kemBinding := some (10, 99), history := [(10, 99)] },
    by decide, by decide⟩

/-! ## Candidate correction G1

Once a session has a KEM binding, a rebind must offer a KEM key and binds it
to the new claim key (append-only history). A rebind without a KEM key is
refused. -/

def rebindG1 (s : Session) (newKey : Nat) (kem : Option Nat) : Option Session :=
  match s.kemBinding, kem with
  | none, none => some { s with claimKey := newKey }
  | none, some _ => none
  | some _, none => none
  | some _, some d =>
      if keptKem s newKey = none ∨ keptKem s newKey = some d then
        some { claimKey := newKey, kemBinding := some (newKey, d),
               history := (newKey, d) :: s.history }
      else none

/-- Invariant of a hybrid session under G1: the binding names the current key. -/
def hybridInv (s : Session) : Prop := ∃ d, s.kemBinding = some (s.claimKey, d)

theorem hybridInv_activate (k d : Nat) : hybridInv (activate k (some d)) :=
  ⟨d, rfl⟩

theorem hybridInv_rebindG1 (s s' : Session) (k : Nat) (kem : Option Nat)
    (hs : hybridInv s) (h : rebindG1 s k kem = some s') : hybridInv s' := by
  obtain ⟨d0, hd0⟩ := hs
  unfold rebindG1 at h
  rw [hd0] at h
  cases kem with
  | none => simp at h
  | some d =>
    simp only at h
    split at h
    · cases h; exact ⟨d, rfl⟩
    · simp at h

theorem hybridInv_served (s : Session) (hs : hybridInv s) : servedSuite s = .h7s2 := by
  obtain ⟨d, hd⟩ := hs
  simp [servedSuite, hd]

/-- Sessions reachable from `s0` by any sequence of accepted G1 rebinds. -/
inductive ReachG1 (s0 : Session) : Session → Prop
  | refl : ReachG1 s0 s0
  | step (s s' : Session) (k : Nat) (kem : Option Nat) :
      ReachG1 s0 s → rebindG1 s k kem = some s' → ReachG1 s0 s'

/-- Session-level property under G1: a session activated with a KEM key is
served h7s2 after any sequence of accepted rebinds. -/
theorem g1_session_level (k d : Nat) (s : Session)
    (h : ReachG1 (activate k (some d)) s) : servedSuite s = .h7s2 := by
  apply hybridInv_served
  induction h with
  | refl => exact hybridInv_activate k d
  | step s s' k' kem _ hr ih => exact hybridInv_rebindG1 s s' k' kem ih hr

/-- The rebind attack step is refused under G1. -/
example : rebindG1 (activate 10 (some 99)) 11 none = none := by decide

/-! ## Heritage 1.0: hybrid only at the KA (hybrid-only grants, parameter sets)

The KA seals a grant only with the hybrid suite, to the KEM key bound to the
current claim key, and refuses otherwise. `h7s2` is the model's name of the
hybrid class; in Heritage 1.0 that class is P-256 plus ML-KEM-1024. The model
does not depend on the parameter set and says nothing about a wire label. -/

def sealF8 (s : Session) : Option Suite :=
  match s.kemBinding with
  | some (t, _) => if t = s.claimKey then some .h7s2 else none
  | none => none

/-- No downgrade, for every session state, whatever the API did before. -/
theorem grant_never_classical (s : Session) : sealF8 s ≠ some .h7s1 := by
  unfold sealF8
  rcases s with ⟨k, b, h⟩
  rcases b with _ | ⟨t, d⟩
  · simp
  · simp only
    split <;> simp

/-- A sealed grant is sealed to the KEM key bound to the current claim key. -/
theorem grant_bound_to_current_key (s : Session) (x : Suite) (h : sealF8 s = some x) :
    x = .h7s2 ∧ ∃ d, s.kemBinding = some (s.claimKey, d) := by
  unfold sealF8 at h
  rcases s with ⟨k, b, hist⟩
  rcases b with _ | ⟨t, d⟩
  · simp at h
  · simp only at h
    split at h
    · rename_i ht; cases h; exact ⟨rfl, d, by simp [ht]⟩
    · simp at h

/-- Without G1, the rebind attack no longer downgrades: the KA refuses the grant.
The effect moves from confidentiality (P09) to availability (P10). -/
example : ∃ s', rebind (activate 10 (some 99)) 11 none = some s' ∧ sealF8 s' = none :=
  ⟨{ claimKey := 11, kemBinding := some (10, 99), history := [(10, 99)] },
    by decide, by decide⟩

/-- With G1 as well, a session activated with a KEM key always receives its
hybrid grant after any accepted rebinds: no refusal, no downgrade. -/
theorem hybrid_grant_g1 (k d : Nat) (s : Session) (h : ReachG1 (activate k (some d)) s) :
    sealF8 s = some .h7s2 := by
  have hi : hybridInv s := by
    induction h with
    | refl => exact hybridInv_activate k d
    | step s s' k' kem _ hr ih => exact hybridInv_rebindG1 s s' k' kem ih hr
  obtain ⟨d', hd⟩ := hi
  simp [sealF8, hd]

end HeritageFormalSecurity.GrantSuite
