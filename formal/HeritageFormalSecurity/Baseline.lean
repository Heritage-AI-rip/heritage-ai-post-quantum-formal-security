import HeritageFormalSecurity.AdversaryCases
import HeritageFormalSecurity.ReleaseRules
import HeritageFormalSecurity.RestAndExit
import HeritageFormalSecurity.PresenceRules
import HeritageFormalSecurity.Level2Wait

/-!
# The Heritage 1.0 baseline

The hybrid callbacks, hybrid device keys, hybrid escrow signatures, hybrid
claim proof and the three release pieces G, D and L are part of Heritage 1.0:
G with window
`P + L_KA` (the period signed by the device, plus the ladder in force, 16
days) from the later of the last generation commit and the last direct
check-in; D sent before any blocking read from H; L at due − 3, due − 1 and
on the ladder days, 10:00 local, rescheduled after every KA-recorded
check-in. See `PresenceRules`.
The Level 2 wait (L2W) is part of Heritage 1.0. K
refuses Level 2 while its time is below T_K = base_K + W2, with `base_K` the
latest of the last D, the last release generation commit and the activation of
the active key generation (one formula), and W2 the owner's
interval (30 days if K holds no period). The Share A maturity M is separate. The variant with the
ladder added was discarded. See `Level2Wait`.
The main results are stated on this base.

Declared limits that do not depend on what is built: a compromised Key
Authority; owners who use only the PWA, whose code H serves; the diversion
of a due release after a real absence. Declared as a consequence of the
shortest wait: a compromised H reaches the root of an owner with
no direct check-in for one interval, including an owner who is late inside the
reminder ladder (`baseline_level2_late_limit`).
-/

namespace HeritageFormalSecurity.Baseline

open HeritageFormalSecurity

/-- The Heritage 1.0 options in the castle model. -/
def opt : QuantumCastle.Opt := ⟨true, true⟩

/-- The Heritage 1.0 release pieces: G, D, L, L rescheduled after a KA-only record. -/
def rel : ReleaseRules.Opts := ReleaseRules.dl

/-- The result at rest and at the single exit: CopyH, the
network, K's database without `S_K`, a guessed password, every round
passed and a quantum computer give no target, no `F_g` and no Share B. -/
theorem baseline_rest_and_exit (q round guess copyK : Bool) :
    RestAndExit.safe (RestAndExit.baseline q round guess copyK) [] = true :=
  RestAndExit.rest_and_exit q round guess copyK

/-- The castle: with CopyH, nobody outside K reaches a target
without a compromised K, with or without a compromised H, classically and
under Q, after any round, for an owner who checks in from a native app. -/
theorem baseline_castle (d : AdversaryCases.Dom) (q round : Bool) (hd : d ≠ .k) :
    AdversaryCases.reach opt true d q round false = false :=
  AdversaryCases.all_options d q round hd

/-- The release against a compromised H, with the window
`P + L_KA`: a native owner holds against both the silent and the blocking
server, classically and under Q, when they answer a reminder 3 or 1 days
before the due date or check in unprompted more often than the period; and
every reminder of L, the ladder days included, comes before the KA opens. -/
theorem baseline_release_native (q : Bool) (P a s : Nat) (m : ReleaseRules.Mode) (ha : 1 ≤ a)
    (haP : a ≤ P) (hs : s < P) :
    (ReleaseRules.run rel q P (PresenceRules.window P) a s .prompted m = .holds ∧
      ReleaseRules.run rel q P (PresenceRules.window P) a s .spontaneous m = .holds) ∧
    ∀ c ∈ PresenceRules.reminderDays P, PresenceRules.holdsAt P c = true :=
  ⟨PresenceRules.release_native q P a s m ha haP hs, PresenceRules.every_reminder_in_time P⟩

/-- The opposite risk: G never delays an honest delivery. -/
theorem baseline_no_refusal (P gen direct t lad : Nat) (hd : direct ≤ gen)
    (hl : PresenceRules.lKA ≤ lad) (ht : gen + P + lad ≤ t) :
    PresenceRules.gOpen P gen direct t = true :=
  PresenceRules.g_no_delay P gen direct t lad hd hl ht

/-! ## Declared limits -/

/-- PWA-only owners: G still holds the release until the period plus `L_KA` has
passed since the last check-in the KA recorded, even under Q; after that a
compromised H reaches the beneficiary assets. With the defaults (period 30,
`L_KA` 16): day 46 after the last check-in the KA recorded. -/
theorem baseline_pwa_limit :
    ReleaseRules.run rel true 30 (PresenceRules.window 30) 3 20 .pwaOnly .block = .falls 46 false := by
  decide

/-- A compromised K, with CopyH: declared residual, classically after a round
or a guessed password, and at once under Q. -/
theorem baseline_k_limit (round guess : Bool) :
    AdversaryCases.reach opt true .k false round guess = (round || guess) ∧
      AdversaryCases.reach opt true .k true round guess = true :=
  ⟨AdversaryCases.k_classical opt true round guess, AdversaryCases.k_q opt true round guess⟩

/-- The routes to a target in the Heritage 1.0 model: the castle's routes, and for a
compromised H the Level 2 release at K under L2W (the castle does not
include the Level 2 release). `b` is the base of L2W (`base_K`
in the design, `Level2Wait.baseK`), `m` the Share A maturity. -/
def reachBaseline (d : AdversaryCases.Dom) (q round : Bool) (P b m t : Nat) : Bool :=
  AdversaryCases.reach opt true d q round false ||
    (d == .h && Level2Wait.rootWait (Level2Wait.w2Wait (some P)) b m t q)

/-- The owner root with L2W (assumption A8 in its time form):
while a direct check-in K recorded lies within the owner's interval, nobody
outside K reaches a target by any route of the model, the Level 2 release
included, classically and under Q. -/
theorem baseline_owner_root (d : AdversaryCases.Dom) (q round : Bool) (hd : d ≠ .k)
    (P b direct m t : Nat) (hb : direct ≤ b) (ht : t < direct + P) :
    reachBaseline d q round P b m t = false := by
  have h1 := baseline_castle d q round hd
  have h2 := Level2Wait.wait_punctual P b direct m t q hb ht
  simp [reachBaseline, h1, h2]

/-- Outside the castle's routes, the Level 2 release under L2W is the only route
left to a compromised H in the model. -/
theorem baseline_h_only_level2 (q round : Bool) (P b m t : Nat) :
    reachBaseline .h q round P b m t = Level2Wait.rootWait (Level2Wait.w2Wait (some P)) b m t q := by
  have h1 := baseline_castle .h q round (by decide)
  simp [reachBaseline, h1]

/-- The declared Level 2 limit of Heritage 1.0, consequence of the shortest wait: an
owner late inside the reminder ladder is exposed to a compromised H from the
due date to the late check-in, classically, while G is still closed. -/
theorem baseline_level2_late_limit (q round : Bool) (P rel direct act m t : Nat) (hg : rel ≤ direct)
    (ha : act ≤ direct) (hk : m ≤ direct + P) (ht1 : direct + P ≤ t)
    (ht2 : t < direct + P + PresenceRules.lKA) :
    reachBaseline .h q round P (Level2Wait.baseK rel direct act) m t = true ∧
      PresenceRules.gOpen P rel direct t = false := by
  obtain ⟨h1, h2⟩ := Level2Wait.wait_late_owner_exposed P rel direct act m t hg ha hk ht1 ht2
  refine ⟨?_, h2⟩
  rw [baseline_h_only_level2]
  cases q
  · exact h1
  · simp only [Level2Wait.rootWait, Level2Wait.shareAOpen, Bool.and_eq_true, Bool.or_eq_true] at h1 ⊢
    exact ⟨h1.1, Or.inl trivial⟩

/-- Exact boundary of the release result for an owner who checks in unprompted:
with the Heritage 1.0 pieces, they hold against a compromised H, silent or blocking,
classically and under Q, if and only if their interval is shorter than the
window `P + L_KA`. The paper's "more often than the period" is sufficient, not
necessary. -/
theorem baseline_spontaneous_iff (q : Bool) (P a s : Nat) (m : ReleaseRules.Mode) :
    ReleaseRules.run rel q P (PresenceRules.window P) a s .spontaneous m = .holds ↔
      s < PresenceRules.window P := by
  have hw : ∀ x : Nat, x ≤ P → max x (PresenceRules.window P) = PresenceRules.window P := by
    intro x hx; simp [PresenceRules.window, PresenceRules.lKA]; omega
  cases q <;> cases m <;>
    simp [ReleaseRules.run, ReleaseRules.cycle, rel, ReleaseRules.dl, ReleaseRules.native,
      hw P (Nat.le_refl _), hw 0 (Nat.zero_le _)] <;>
    split <;> simp_all

end HeritageFormalSecurity.Baseline
