import HeritageFormalSecurity.MinimalSets
import HeritageFormalSecurity.ReleaseGate
import HeritageFormalSecurity.PresenceRules

/-!
# P03, P10: drand threshold and shutdown; K or drand unavailable

Abstract model.

- **drand threshold.** A threshold of drand quicknet operators acting together
  opens any round early, as Q does for the time-lock. In the models this is the
  same as every Share A round having passed.
- **drand shutdown.** If drand stops publishing at `haltAt`, a round after that
  never opens, except to Q or to the colluding threshold.
- **K unavailable.** K holds every Share B and records D. While K is down no
  release and no Level 2 happen; D sent during the outage is not recorded, so
  G counts from the later of the last D that K did record and the last release
  generation commit.

Safety is not reduced by drand: no single compromise plus a colluding drand
threshold reaches a target. Availability is: a drand shutdown or a K outage
holds releases and Level 2. A K outage also removes the D sent during it from
G's count: this is the timely recording of D at K, already a stated model
choice (paper, section 8).
-/

namespace HeritageFormalSecurity.Availability

open HeritageFormalSecurity.QuantumCastle

/-! ## drand threshold: the same as every round passed -/

/-- A colluding drand threshold opens every Share A round (owner and
beneficiary). With one more single compromise it still reaches nothing, while
the owner is alive and checks in from a native app. -/
theorem drand_collusion_plus_single (a : Adv) (h : rows a = false ∨ a.kAll = false) :
    MinimalSets.reachBaselineAlive { a with ownMature := true, benMature := true } = false :=
  MinimalSets.no_single_compromise _ h

/-- G at K holds with every time-lock open, from Q or from a drand threshold:
no grant while a recorded check-in lies within the window. -/
theorem g_holds_with_open_timelock (F W : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat)
    (h : ReleaseGate.aliveAt W hb t) : ReleaseGate.grantG true F W hb sup t = false :=
  ReleaseGate.gateG_live_owner true F W hb sup t h

/-! ## drand shutdown and K unavailable -/

/-- A Share A for `round` opens at `t` if drand published that round (before
it stopped at `haltAt`, if it stopped), or early to Q or a colluding threshold. -/
def shareAOpen (early : Bool) (halted : Bool) (haltAt round t : Nat) : Bool :=
  early || (decide (round ≤ t) && (!halted || decide (round < haltAt)))

/-- A release, beneficiary or Level 2, needs Share A open, K up and K's time
rule open. -/
def release (shareA kUp kRule : Bool) : Bool := shareA && kUp && kRule

/-- After a drand shutdown, a later round never opens without Q or collusion:
the release that needs it is held at every time. -/
theorem drand_halt_holds (haltAt round t : Nat) (kUp kRule : Bool) (h : haltAt ≤ round) :
    release (shareAOpen false true haltAt round t) kUp kRule = false := by
  have : ¬ round < haltAt := by omega
  simp [release, shareAOpen, this]

/-- With K down, nothing is released, whatever else holds. -/
theorem k_down_holds (shareA kRule : Bool) : release shareA false kRule = false := by
  simp [release]

/-- D sent while K is down is not recorded. G counts from the later of the last
D K did record and the last release generation commit. When that D is at least
as recent as the commit (`hg`), once the window from it has passed, G is open,
even if the owner tried to check in during the outage. -/
theorem k_outage_opens_g (P rel direct t : Nat) (hg : rel ≤ direct)
    (ht : direct + PresenceRules.window P ≤ t) : PresenceRules.gOpen P rel direct t = true :=
  PresenceRules.g_outage_bounded P rel direct t hg ht

/-- When K is back, the owner's first recorded D closes G again for a whole
window. -/
theorem k_back_first_d_closes (P rel r t : Nat) (hg : rel ≤ r) (ht : t < r + PresenceRules.window P) :
    PresenceRules.gOpen P rel r t = false := by
  have hb : PresenceRules.base rel r = r := Nat.max_eq_right hg
  simp only [PresenceRules.gOpen, hb, decide_eq_false_iff_not]; omega

/-- An instance: period 30, last recorded D on day 10, K down from day 20 to
day 60, the owner's D on days 35 and 50 lost. G is open on day 56 and 59; the
first D after K returns, on day 60, closes it until day 106. -/
example : PresenceRules.gOpen 30 10 10 56 = true ∧ PresenceRules.gOpen 30 10 10 59 = true ∧
    PresenceRules.gOpen 30 10 60 61 = false ∧ PresenceRules.gOpen 30 10 60 105 = false := by
  decide

end HeritageFormalSecurity.Availability
