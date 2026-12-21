import HeritageFormalSecurity.PresenceRules

/-!
# L2W: the time rule at the Key Authority for Level 2 (Level 2 wait)

Abstract model of the Level 2 wait (L2W), with W2 = the owner's interval;
the variant with the ladder added was discarded. Facts of the deployed design.

- Today a compromised H holds a valid owner token: K forwards the owner's
  bearer token to H in every live readback. H can also, by inference and not
  tested, obtain an owner session at any time. The model
  gives H the token always.
- The Level 2 Share A is written once per owner key generation (onboarding,
  password change, recovery), time-locked to its maturity M (below). H opens
  it at M, or at once under Q.
- L2W: K refuses Level 2 while KA time < T_K = base_K + W2. W2 is the owner's
  period at K, 30 days if K holds none. One formula:
  `base_K` is the latest of three times K records itself, the
  last direct check-in D, the last release generation commit (the completion
  time of the last committed heartbeat operation, also the time source of G) and the
  latest activation of a key generation that K recorded, including one later
  rolled back (`baseK`). The general
  results take the base as a parameter `b` with the property they need.
- The Share A maturity M is a separate date: the drand round the app fixes when
  it prepares a key generation, about one interval ahead. A check-in does not
  rewrite it and K does not read it. H opens Share A at M, or at once under Q.

Three times enter `base_K` (`rel`, `direct`, `act`); M stays apart. A check-in
advances `rel` or `direct`; a key activation advances `act` and sets a new M.
An ended Level 2 attempt moves none of them.
-/

namespace HeritageFormalSecurity.Level2Wait

open HeritageFormalSecurity.PresenceRules (lKA window base gOpen reminderDays holdsAt)

/-- The owner's period at K, 30 days if K holds none (release window of G). -/
def periodOrDefault (p : Option Nat) : Nat := p.getD 30

/-- L2W as approved: W2 = the period, with no ladder. -/
def w2Wait (p : Option Nat) : Nat := periodOrDefault p

/-- The variant, discarded: W2 = the window of G. -/
def w2Var (p : Option Nat) : Nat := window (periodOrDefault p)

/-- The base of L2W (one formula): the latest of the last release generation
commit, the last D and the latest activation of a key generation that K
recorded, including one later rolled back. -/
def baseK (rel direct act : Nat) : Nat := max (base rel direct) act

/-- Share A at H: open at its maturity M, or at once under Q. -/
def shareAOpen (m t : Nat) (q : Bool) : Bool := q || decide (m ≤ t)

/-- Today: the token is always available to a compromised H, so the root is
reachable as soon as Share A is open. -/
def rootToday (m t : Nat) (q : Bool) : Bool := shareAOpen m t q

/-- L2W refuses while KA time < b + W2. -/
def waitOpen (w2 b t : Nat) : Bool := decide (b + w2 ≤ t)

/-- With L2W: K must release Share B and Share A must be open. -/
def rootWait (w2 b m t : Nat) (q : Bool) : Bool :=
  waitOpen w2 b t && shareAOpen m t q

/-! ## Today, with the corrected premises -/

/-- A compromised H reaches the root at the Share A maturity M,
whatever the owner's check-ins: no check-in time appears. -/
theorem today_after_lock (m t : Nat) (q : Bool) (h : m ≤ t) :
    rootToday m t q = true := by
  simp [rootToday, shareAOpen, h]

/-- Under Q at once. -/
theorem today_q (m t : Nat) : rootToday m t true = true := rfl

/-! ## L2W -/

/-- While a direct check-in K recorded lies within W2, the root is closed to a
compromised H, classically and under Q, whatever H holds. -/
theorem wait_recent_d_closes (w2 b m t d : Nat) (q : Bool) (hd : d ≤ b)
    (ht : t < d + w2) : rootWait w2 b m t q = false := by
  have hc : ¬ (b + w2 ≤ t) := by omega
  simp [rootWait, waitOpen, hc]

/-- Before the Share A maturity the route is closed classically, through
Share A, not through L2W: under Q it gives nothing. -/
theorem shareA_closed_before_maturity (w2 b m t : Nat) (ht : t < m) :
    rootWait w2 b m t false = false := by
  have hc : ¬ (m ≤ t) := by omega
  simp [rootWait, shareAOpen, hc]

/-- A record H cannot prevent only delays the rule: a later base (a later D,
also one forged under Q before hybrid device keys) never opens L2W earlier. -/
theorem later_d_never_opens (w2 b b' t : Nat) (hb : b ≤ b')
    (h : waitOpen w2 b' t = true) : waitOpen w2 b t = true := by
  unfold waitOpen at *
  have h' := of_decide_eq_true h
  exact decide_eq_true (by omega)

/-- What remains reachable: an owner with no D (and no other base event) for
W2, classically once Share A is open. -/
theorem wait_reachable_after (w2 b m t : Nat) (q : Bool) (hk : m ≤ t)
    (ht : b + w2 ≤ t) : rootWait w2 b m t q = true := by
  simp [rootWait, waitOpen, shareAOpen, ht, hk]

/-- Under Q, once W2 has passed since the base. -/
theorem wait_reachable_after_q (w2 b m t : Nat) (ht : b + w2 ≤ t) :
    rootWait w2 b m t true = true := by
  simp [rootWait, waitOpen, shareAOpen, ht]

/-! ## The base of L2W and the Share A maturity, separate -/

theorem baseK_ge_rel (rel direct act : Nat) : rel ≤ baseK rel direct act := by
  simp only [baseK, base]; omega
theorem baseK_ge_direct (rel direct act : Nat) : direct ≤ baseK rel direct act := by
  simp only [baseK, base]; omega
theorem baseK_ge_act (rel direct act : Nat) : act ≤ baseK rel direct act := by
  simp only [baseK, base]; omega

/-- Classically, a compromised H reaches the root exactly from the later of M
and T_K = base + W2: it needs Share A (M) and Share B (T_K). -/
theorem root_iff (w2 b m t : Nat) :
    rootWait w2 b m t false = true ↔ m ≤ t ∧ b + w2 ≤ t := by
  simp [rootWait, waitOpen, shareAOpen, And.comm]

/-- Under Q, M gives nothing: exactly from T_K. -/
theorem root_q_iff (w2 b m t : Nat) : rootWait w2 b m t true = true ↔ b + w2 ≤ t := by
  simp [rootWait, waitOpen, shareAOpen]

/-- The activation term: an owner whose devices have not checked in since the
key activation is closed for W2 after it, classically and under Q. -/
theorem wait_after_activation_closes (w2 rel direct act m t : Nat) (q : Bool)
    (ht : t < act + w2) : rootWait w2 (baseK rel direct act) m t q = false :=
  wait_recent_d_closes w2 _ m t act q (baseK_ge_act rel direct act) ht

/-- Because `base_K` includes the activation, M adds no wait when it falls by
activation + W2: then the route opens exactly at T_K. -/
theorem m_no_extra_wait (w2 rel direct act m t : Nat) (q : Bool) (hm : m ≤ act + w2) :
    rootWait w2 (baseK rel direct act) m t q = waitOpen w2 (baseK rel direct act) t := by
  have ha := baseK_ge_act rel direct act
  cases h : waitOpen w2 (baseK rel direct act) t
  · simp [rootWait, h]
  · simp only [waitOpen, decide_eq_true_eq] at h
    have : m ≤ t := by omega
    simp [rootWait, shareAOpen, waitOpen, this, h]

/-- M adds a wait only when it lies beyond activation + W2, for instance when
the owner shortened the period after the key change: key activation on day 0
with M fixed 90 days ahead, period now 30, no check-in. L2W opens on day 30;
the root opens classically on day 90; under Q on day 30. -/
example : waitOpen (w2Wait (some 30)) (baseK 0 0 0) 30 = true ∧
    rootWait (w2Wait (some 30)) (baseK 0 0 0) 90 89 false = false ∧
    rootWait (w2Wait (some 30)) (baseK 0 0 0) 90 90 false = true ∧
    rootWait (w2Wait (some 30)) (baseK 0 0 0) 90 30 true = true := by
  decide

/-! ## W2 = the owner's interval (L2W, approved) -/

/-- A punctual owner, whose next D comes before the due date, keeps Level 2
closed at every moment. -/
theorem wait_punctual (P b direct m t : Nat) (q : Bool) (hd : direct ≤ b) (ht : t < direct + P) :
    rootWait (w2Wait (some P)) b m t q = false :=
  wait_recent_d_closes _ b m t direct q hd ht

/-- The declared stretch of W2 = P, with `base_K`: an owner who is late
but still inside the reminder ladder (G has not opened) is exposed from the due
date to the late check-in, classically, once Share A is open. -/
theorem wait_late_owner_exposed (P rel direct act m t : Nat) (hg : rel ≤ direct)
    (ha : act ≤ direct) (hk : m ≤ direct + P) (ht1 : direct + P ≤ t) (ht2 : t < direct + P + lKA) :
    rootWait (w2Wait (some P)) (baseK rel direct act) m t false = true ∧
      gOpen P rel direct t = false := by
  have hb : base rel direct = direct := Nat.max_eq_right hg
  have hk' : baseK rel direct act = direct := by simp only [baseK, hb]; omega
  refine ⟨?_, ?_⟩
  · apply wait_reachable_after _ _ _ _ _ (by omega)
    show baseK rel direct act + P ≤ t
    rw [hk']; exact ht1
  · simp only [gOpen, window, hb, decide_eq_false_iff_not]; omega

/-- An instance: period 30, key activation on day 0 with M on day 30, release
commit and D on day 10; on day 45 Level 2 is open to H while G is closed until
day 56. -/
example : rootWait (w2Wait (some 30)) (baseK 10 10 0) 30 45 false = true ∧ gOpen 30 10 10 45 = false := by
  decide

/-! ## Variant, discarded: W2 = the window of G -/

/-- Level 2 would open exactly when G lets a beneficiary grant through. -/
theorem var_same_as_g (P rel direct t : Nat) :
    waitOpen (w2Var (some P)) (base rel direct) t = gOpen P rel direct t := rfl

/-- With the variant the late owner inside the ladder would not be exposed. -/
theorem var_late_owner_safe (P b direct m t : Nat) (q : Bool) (hd : direct ≤ b)
    (ht : t < direct + P + lKA) : rootWait (w2Var (some P)) b m t q = false :=
  wait_recent_d_closes _ b m t direct q hd (by simp [w2Var, periodOrDefault, window]; omega)

/-- Without a period at K: 30 days for L2W, 46 for the discarded variant. -/
theorem no_period_wait : w2Wait none = 30 := rfl
theorem no_period_var : w2Var none = 46 := rfl

/-! ## H accepts a check-in but K does not record the D

The owner sees H's confirmation and believes they are in time. L2W reads only
K's records, so the window runs from the last D K recorded. The delay notice shows a
distinct message; the model does not include what the owner does with it. -/

/-- The owner's belief, from H's last accepted check-in. -/
def believesInTime (P lastH t : Nat) : Bool := decide (t < lastH + P)

/-- H's acceptances do not enter L2W: any day in `[b + W2, lastH + P)` with
Share A open has the owner believing they are in time while Level 2 is open
to H. -/
theorem lost_d_gap (w2 P b m lastH t : Nat) (hk : m ≤ t)
    (ht1 : b + w2 ≤ t) (ht2 : t < lastH + P) :
    believesInTime P lastH t = true ∧ rootWait w2 b m t false = true :=
  ⟨by simp [believesInTime, ht2], wait_reachable_after w2 b m t false hk ht1⟩

/-- With W2 = P and `base_K`, the gap exists as soon as H accepted a
later check-in, once Share A is open by the due date. -/
theorem lost_d_gap_wait (P rel direct act m lastH : Nat) (hg : rel ≤ direct) (ha : act ≤ direct)
    (hk : m ≤ direct + P) (hlate : direct < lastH) :
    believesInTime P lastH (direct + P) = true ∧
      rootWait (w2Wait (some P)) (baseK rel direct act) m (direct + P) false = true := by
  apply lost_d_gap _ _ _ _ _ _ hk
  · show baseK rel direct act + P ≤ direct + P
    simp only [baseK, base]; omega
  · omega

/-- With the discarded variant it would need an H-only check-in more than
`L_KA` after the last recorded D. -/
theorem lost_d_no_gap_var (P b direct m lastH t : Nat) (hd : direct ≤ b)
    (hlate : lastH ≤ direct + lKA) (hb : believesInTime P lastH t = true) :
    rootWait (w2Var (some P)) b m t false = false := by
  simp only [believesInTime, decide_eq_true_eq] at hb
  exact var_late_owner_safe P b direct m t false hd (by omega)

/-- The L reminders run from K's receipt, not from H, so they fire
even when only H accepted. With W2 = P, two of the six come before Level 2
opens (due - 3 and due - 1); the due-day and ladder reminders come at or after
it. -/
theorem wait_reminders_before (P : Nat) (hP : 3 ≤ P) :
    (reminderDays P).filter (fun c => decide (c < P)) = [P - 3, P - 1] := by
  have h1 : P - 3 < P := by omega
  have h2 : P - 1 < P := by omega
  have h3 : ¬ P < P := Nat.lt_irrefl _
  have h4 : ¬ P + 7 < P := by omega
  have h5 : ¬ P + 8 < P := by omega
  have h6 : ¬ P + 9 < P := by omega
  simp [reminderDays, List.filter, h1, h2, h3, h4, h5, h6]

/-- With the variant, all six would come before Level 2 opens (as for G). -/
theorem var_reminders_before (P : Nat) : ∀ c ∈ reminderDays P, decide (c < window P) = true :=
  fun c hc => by simpa [holdsAt] using PresenceRules.every_reminder_in_time P c hc

end HeritageFormalSecurity.Level2Wait
