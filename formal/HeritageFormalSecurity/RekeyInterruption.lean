/-!
# P07: an interrupted owner rekey keeps one complete usable generation

Abstract model of the server side of the owner rekey in the current key design.

- Generations have a state (candidate, current, superseded) and may have a
  registered Share A.
- `activate` is K's record of the database switch: in one transaction the
  current generation becomes superseded and the candidate becomes current.
- `registerShareA` is accepted only for the current generation.
- Level 2 is usable iff the current generation has a Share A.
- Any prefix of the step sequence is a possible interruption point.
-/

namespace HeritageFormalSecurity.RekeyInterruption

inductive GState | candidate | current | superseded
  deriving DecidableEq, Repr

structure Gen where
  index : Nat
  state : GState
  shareA : Bool
  deriving DecidableEq, Repr

abbrev Store := List Gen

def usable (s : Store) : Bool := s.any fun g => g.state == .current && g.shareA

def prepare (s : Store) (n : Nat) : Store := s ++ [⟨n, .candidate, false⟩]

/-- Source behaviour: switch without any Share A requirement. -/
def activate (s : Store) : Store :=
  s.map fun g => match g.state with
    | .current => { g with state := .superseded }
    | .candidate => { g with state := .current }
    | .superseded => g

/-- Source behaviour: Share A only for the current generation. -/
def registerShareA (s : Store) (n : Nat) : Store :=
  s.map fun g => if g.index = n ∧ g.state = .current then { g with shareA := true } else g

inductive Step | prepare (n : Nat) | activate | register (n : Nat)
  deriving DecidableEq, Repr

def run (s : Store) : List Step → Store
  | [] => s
  | .prepare n :: t => run (prepare s n) t
  | .activate :: t => run (activate s) t
  | .register n :: t => run (registerShareA s n) t

def rekeySource (n : Nat) : List Step := [.prepare n, .activate, .register n]

def start : Store := [⟨1, .current, true⟩]

/-- The full rekey ends usable. -/
example : usable (run start (rekeySource 2)) = true := by decide

/-- Counterexample to P07: interrupted after the switch and before the Share A
registration, no generation is usable. -/
example : usable (run start ((rekeySource 2).take 2)) = false := by decide

/-! ## Candidate correction: the complete-candidate rule

Share A is registered for the candidate generation, and the switch is refused
unless the candidate carries its Share A. -/

def registerShareAFixed (s : Store) (n : Nat) : Store :=
  s.map fun g => if g.index = n ∧ g.state = .candidate then { g with shareA := true } else g

def activateFixed (s : Store) : Store :=
  if s.any (fun g => g.state == .candidate && g.shareA) then activate s else s

def runFixed (s : Store) : List Step → Store
  | [] => s
  | .prepare n :: t => runFixed (prepare s n) t
  | .activate :: t => runFixed (activateFixed s) t
  | .register n :: t => runFixed (registerShareAFixed s n) t

def rekeyFixed (n : Nat) : List Step := [.prepare n, .register n, .activate]

/-- Under the complete-candidate rule every interruption point of the rekey is
usable. -/
example : ∀ k : Fin 4, usable (runFixed start ((rekeyFixed 2).take k)) = true := by decide

/-- Under the complete-candidate rule, even the source step order (switch
before registration) is safe:
the switch is refused. -/
example : ∀ k : Fin 4, usable (runFixed start ((rekeySource 2).take k)) = true := by decide

/-! General invariant under the complete-candidate rule: the guarded switch
never loses usability, from
any store. -/

theorem activateFixed_usable (s : Store) (hu : usable s = true) :
    usable (activateFixed s) = true := by
  unfold activateFixed
  split
  · rename_i hc
    obtain ⟨c, hcm, hcp⟩ := List.any_eq_true.mp hc
    apply List.any_eq_true.mpr
    refine ⟨{ c with state := .current }, ?_, ?_⟩
    · unfold activate
      apply List.mem_map.mpr
      refine ⟨c, hcm, ?_⟩
      simp at hcp
      simp [hcp.1]
    · simp at hcp
      simp [hcp.2]
  · exact hu

/-! ## Trace invariant under the complete-candidate rule

From any usable store, every finite sequence of steps, in any order, with any
indices and interrupted at any point, leaves the store usable. This replaces
the check on one initial state and one step list. -/

theorem prepare_usable (s : Store) (n : Nat) (hu : usable s = true) :
    usable (prepare s n) = true := by
  simp only [usable, prepare, List.any_append, Bool.or_eq_true] at *
  exact Or.inl hu

theorem registerShareAFixed_usable (s : Store) (n : Nat) (hu : usable s = true) :
    usable (registerShareAFixed s n) = true := by
  obtain ⟨c, hcm, hcp⟩ := List.any_eq_true.mp hu
  simp at hcp
  apply List.any_eq_true.mpr
  refine ⟨c, ?_, ?_⟩
  · unfold registerShareAFixed
    apply List.mem_map.mpr
    refine ⟨c, hcm, ?_⟩
    simp [hcp.1]
  · simp [hcp.1, hcp.2]

theorem runFixed_usable (steps : List Step) : ∀ s : Store, usable s = true →
    usable (runFixed s steps) = true := by
  induction steps with
  | nil => intro s hu; exact hu
  | cons st t ih =>
    intro s hu
    cases st with
    | prepare n => exact ih _ (prepare_usable s n hu)
    | activate => exact ih _ (activateFixed_usable s hu)
    | register n => exact ih _ (registerShareAFixed_usable s n hu)

/-- Every prefix of every trace: interruption at any point. -/
theorem runFixed_prefix_usable (steps : List Step) (k : Nat) (s : Store) (hu : usable s = true) :
    usable (runFixed s (steps.take k)) = true :=
  runFixed_usable _ s hu

end HeritageFormalSecurity.RekeyInterruption
