import HeritageFormalSecurity.Baseline

/-!
# P02: the minimal compromise sets of Heritage 1.0, explicit

Abstract model. On the capability model of `QuantumCastle` and
the release of `AdversaryCases`, with the Heritage 1.0 options (hybrid callbacks,
hybrid device keys) and the time rule
G at K (`o1 = true`), for an owner who checks in from a native app. The
adversary is any combination of: the H host, a copy of H's database, the K
side, path control, Q and a guessed password; and the time flags (a Share A
round of the owner or of a beneficiary has passed) may be set or not.

Result: a target (owner root or a beneficiary key before a due release) is
reached exactly when the adversary holds H's data (host or copy) AND the K side,
and in addition one of: a guessed password, Q, or a passed Share A round. No
single compromise reaches anything; the minimal sets are the two pairs
{H host, K} and {copy of H's database, K}, each with time, Q or a guess.

Outside this model and stated in the paper: the Level 2 route of a compromised
H after one interval without a direct check-in (limit 7.4, `Level2Wait`,
`Baseline.reachBaseline`), PWA-only owners (7.2) and the diversion of a due
release after a real absence (7.3).
-/

namespace HeritageFormalSecurity.MinimalSets

open HeritageFormalSecurity.QuantumCastle

/-- Some target reachable in Heritage 1.0 while the owner is alive and checks in from a
native app: the owner root or a beneficiary key before a due release. -/
def reachBaselineAlive (a : Adv) : Bool :=
  ownerRoot Baseline.opt a || AdversaryCases.benBefore Baseline.opt true a

/-- The exact characterization. -/
theorem baseline_reach_iff (a : Adv) :
    reachBaselineAlive a = (rows a && a.kAll && (a.guess || a.q || a.ownMature || a.benMature)) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  cases q <;> cases hh <;> cases hc <;> cases k <;> cases n <;> cases g <;> cases bm <;> cases om <;> rfl

/-- No single compromise: without H's data, or without the K side, nothing is
reached, whatever else the adversary holds (path, Q, a guessed password) and
whatever time has passed. -/
theorem no_single_compromise (a : Adv) (h : rows a = false ∨ a.kAll = false) :
    reachBaselineAlive a = false := by
  rw [baseline_reach_iff]; rcases h with h | h <;> simp [h]

/-- The K side alone, with path, Q, a guessed password and every round: nothing. -/
theorem k_alone (n g bm om : Bool) : reachBaselineAlive ⟨true, false, false, true, n, g, bm, om⟩ = false := by
  rw [baseline_reach_iff]; rfl

/-- The H host with a copy of its database, path, Q, a guessed password and
every round, without K: nothing. -/
theorem h_alone (n g bm om : Bool) : reachBaselineAlive ⟨true, true, true, false, n, g, bm, om⟩ = false := by
  rw [baseline_reach_iff]; rfl

/-- The minimal sets reach a target: H host and K, or a copy of H's database
and K, once one more condition holds (a guess, Q or a passed round). -/
theorem pair_host_k (n : Bool) : reachBaselineAlive ⟨false, true, false, true, n, false, false, true⟩ = true := by
  rw [baseline_reach_iff]; rfl

theorem pair_copy_k (n : Bool) : reachBaselineAlive ⟨false, false, true, true, n, false, true, false⟩ = true := by
  rw [baseline_reach_iff]; rfl

theorem pair_copy_k_q : reachBaselineAlive ⟨true, false, true, true, false, false, false, false⟩ = true := by
  rw [baseline_reach_iff]; rfl

/-- Minimality: removing either member of a pair leaves nothing. -/
theorem pairs_minimal (q n g bm om : Bool) :
    reachBaselineAlive ⟨q, false, false, true, n, g, bm, om⟩ = false ∧
      reachBaselineAlive ⟨q, true, true, false, n, g, bm, om⟩ = false ∧
      reachBaselineAlive ⟨q, false, true, false, n, g, bm, om⟩ = false := by
  simp [baseline_reach_iff, rows]

/-- Even the pair needs time, Q or a guess: H's data and K, classically,
before any round and without the password, reach nothing. -/
theorem pair_needs_more (hh hc n : Bool) : reachBaselineAlive ⟨false, hh, hc, true, n, false, false, false⟩ = false := by
  rw [baseline_reach_iff]; cases hh <;> cases hc <;> rfl

end HeritageFormalSecurity.MinimalSets
