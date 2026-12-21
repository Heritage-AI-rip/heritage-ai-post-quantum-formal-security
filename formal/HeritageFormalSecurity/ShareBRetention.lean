/-!
# The previous generation's Share B at the commit: deleted or revoked

Abstract model of the release generation Share B that K holds at rest. At
each release generation commit, the previous generation's Share B is either
deleted (`delete`), or marked revoked and kept at rest, under `S_K`, until a
later purge (`revoke`). In both, K's grant serves the current generation only
and refuses a revoked one.

A Share B gives a beneficiary key only together with the Share A of its
generation. The question: what deletion changes for A1 and P05.

- The grant path is the same (`grants_same`, `grants_current`), so the P05
  results on what a beneficiary reads hold with either rule.
- K's side alone, without a Share A, gets nothing with either rule
  (`k_side_alone_nothing`).
- With `delete`, an earlier generation's Share A is useless even to whoever
  later holds K's whole side (`delete_old_share_a_useless`). With `revoke` it is
  not (`revoke_old_share_a_opens`): it gives that generation's beneficiary key.
-/

namespace HeritageFormalSecurity.ShareBRetention

inductive AtCommit | delete | revoke
  deriving DecidableEq, Repr

/-- After `n` commits the current generation is `n`; `held r n g`: K holds
generation `g`'s Share B at rest. -/
def held (r : AtCommit) (n g : Nat) : Bool :=
  match r with
  | .delete => g == n
  | .revoke => decide (g ≤ n)

/-- K's grant: the current generation only, from a Share B it holds. -/
def grants (r : AtCommit) (n g : Nat) : Bool := g == n && held r n g

/-- What K's whole side, taken after `n` commits, yields for generation `g`
with or without that generation's Share A: the beneficiary key exactly when
both shares are there. -/
def kSideKey (r : AtCommit) (n g : Nat) (shareA : Bool) : Bool := shareA && held r n g

theorem held_delete (n g : Nat) : held .delete n g = true ↔ g = n := by
  simp [held]

theorem held_revoke (n g : Nat) : held .revoke n g = true ↔ g ≤ n := by
  simp [held]

theorem grants_current (r : AtCommit) (n g : Nat) : grants r n g = true ↔ g = n := by
  cases r <;> simp only [grants, held, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] <;> omega

theorem grants_same (n g : Nat) : grants .delete n g = grants .revoke n g := by
  have h1 := grants_current .delete n g
  have h2 := grants_current .revoke n g
  cases hd : grants .delete n g <;> cases hr : grants .revoke n g <;> simp_all

theorem k_side_alone_nothing (r : AtCommit) (n g : Nat) : kSideKey r n g false = false := by
  simp [kSideKey]

theorem delete_old_share_a_useless (n g : Nat) (hg : g < n) :
    kSideKey .delete n g true = false := by
  have h : g ≠ n := by omega
  simp [kSideKey, held, h]

theorem revoke_old_share_a_opens (n g : Nat) (hg : g ≤ n) :
    kSideKey .revoke n g true = true := by
  simp [kSideKey, held, hg]

theorem current_same (r : AtCommit) (n : Nat) : kSideKey r n n true = true := by
  cases r <;> simp [kSideKey, held]

/-- Non-vacuity: after three commits, generation 1. -/
theorem retention_example :
    grants .delete 3 1 = false ∧ grants .revoke 3 1 = false ∧
      kSideKey .delete 3 1 true = false ∧ kSideKey .revoke 3 1 true = true := by
  decide

end HeritageFormalSecurity.ShareBRetention
