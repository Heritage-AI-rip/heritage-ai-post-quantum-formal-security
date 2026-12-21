import HeritageFormalSecurity.GrantSuite

/-!
# P05: beneficiary isolation with several beneficiaries

Abstract model. Facts of the deployed design:

- At each check-in, the app makes, for every assignment of a package to a
  beneficiary, a fresh beneficiary key, splits it into Share A and Share B, and
  wraps that package's key under it, bound to the owner, the new release
  generation and the package.
- The KA keeps Share B of the current generation only; it deletes the previous
  generation's Share B.
- A grant recombines one assignment's key and seals it to the recipient key of
  the claim session, bound to the current recipient key
  (`GrantSuite.grant_bound_to_current_key`).

Keys are ideal: a wrap opens only with its own key, a grant only with its own
recipient key. A beneficiary is a recipient key; an honest H binds the claim
session of an assignment to its beneficiary's key.
-/

namespace HeritageFormalSecurity.BeneficiaryIsolation

structure Asg where
  pack : Nat
  ben : Nat
  gen : Nat
  deriving DecidableEq, Repr

/-- A grant: one assignment's key, sealed to a recipient key. -/
structure Grant where
  asg : Asg
  recipient : Nat
  deriving DecidableEq, Repr

/-- The KA grants only assignments of the current generation that it has
released (Share B exists only for the current generation). -/
def kaGrants (cur : Nat) (released : List Asg) (bind : Asg → Nat) : List Grant :=
  (released.filter (fun a => a.gen == cur)).map (fun a => ⟨a, bind a⟩)

/-- What a recipient key opens: the packages of the grants sealed to it. -/
def reads (k : Nat) (gs : List Grant) : List Nat :=
  (gs.filter (fun g => g.recipient == k)).map (fun g => g.asg.pack)

/-- Honest claim binding: each assignment's grant goes to its beneficiary. -/
def honest : Asg → Nat := fun a => a.ben

theorem mem_reads (cur k p : Nat) (released : List Asg) (bind : Asg → Nat) :
    p ∈ reads k (kaGrants cur released bind) ↔
      ∃ a ∈ released, a.gen = cur ∧ bind a = k ∧ a.pack = p := by
  simp only [reads, kaGrants, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨g, ⟨⟨a, ⟨ha, hc⟩, rfl⟩, hk⟩, hp⟩
    exact ⟨a, ha, hc, hk, hp⟩
  · rintro ⟨a, ha, hc, hk, hp⟩
    exact ⟨⟨a, bind a⟩, ⟨⟨a, ⟨ha, by simp [hc]⟩, rfl⟩, hk⟩, hp⟩

/-- Isolation: with an honest binding, every package beneficiary `b` reads is
assigned to `b`, in the current generation, and released. -/
theorem isolation (cur b p : Nat) (released : List Asg)
    (h : p ∈ reads b (kaGrants cur released honest)) :
    ∃ a ∈ released, a.pack = p ∧ a.ben = b ∧ a.gen = cur := by
  obtain ⟨a, ha, hc, hb, hp⟩ := (mem_reads cur b p released honest).1 h
  exact ⟨a, ha, hp, hb, hc⟩

/-- Completeness: a released assignment of the current generation is read by
its beneficiary. -/
theorem delivered (cur : Nat) (released : List Asg) (a : Asg) (ha : a ∈ released)
    (hg : a.gen = cur) : a.pack ∈ reads a.ben (kaGrants cur released honest) :=
  (mem_reads cur a.ben a.pack released honest).2 ⟨a, ha, hg, rfl, rfl⟩

/-- No old generation: whatever the binding, only assignments of the current
generation are read; an old wrap never opens through the KA. -/
theorem old_generation_never_read (cur k p : Nat) (released : List Asg) (bind : Asg → Nat)
    (h : ∀ a ∈ released, a.pack = p → a.gen ≠ cur) : p ∉ reads k (kaGrants cur released bind) := by
  intro hm
  obtain ⟨a, ha, hc, _, hp⟩ := (mem_reads cur k p released bind).1 hm
  exact h a ha hp hc

/-- An unreleased package is never read, whatever the binding. -/
theorem unreleased_never_read (cur k p : Nat) (released : List Asg) (bind : Asg → Nat)
    (h : ∀ a ∈ released, a.pack ≠ p) : p ∉ reads k (kaGrants cur released bind) := by
  intro hm
  obtain ⟨a, ha, _, _, hp⟩ := (mem_reads cur k p released bind).1 hm
  exact h a ha hp

/-- Declared limit 7.3: a compromised H binds every due claim to its own key
`x` and reads every released package of the current generation, and nothing
else. -/
theorem diversion_scope (cur x p : Nat) (released : List Asg) :
    p ∈ reads x (kaGrants cur released (fun _ => x)) ↔
      ∃ a ∈ released, a.gen = cur ∧ a.pack = p := by
  rw [mem_reads]
  constructor
  · rintro ⟨a, ha, hc, _, hp⟩; exact ⟨a, ha, hc, hp⟩
  · rintro ⟨a, ha, hc, hp⟩; exact ⟨a, ha, hc, rfl, hp⟩

/-- A concrete check: two beneficiaries, three packages. -/
def rel : List Asg := [⟨1, 10, 5⟩, ⟨2, 20, 5⟩, ⟨3, 10, 4⟩]

theorem example_two_beneficiaries :
    reads 10 (kaGrants 5 rel honest) = [1] ∧ reads 20 (kaGrants 5 rel honest) = [2] := by
  decide

end HeritageFormalSecurity.BeneficiaryIsolation
