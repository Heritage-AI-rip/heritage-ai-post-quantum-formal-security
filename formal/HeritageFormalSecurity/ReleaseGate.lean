/-!
# P04: the Key Authority's release gate against a compromised H

Abstract model of the beneficiary grant gate of the deployed design
(K's grant step; the owner actions of the commit of a release generation and
of the preparation of the beneficiary Share B, each with a user live-authority
readback; the presence fence).

Facts used:
- every owner action at the KA, the heartbeat commit included, needs a
  live-authority readback from H: a compromised H can make any of them fail;
- K's grant step takes the claim session, the browser key, the state
  that the transfer is verified and the presence permit from H, and Share A
  from the claimant;
- a successful heartbeat starts a new release generation whose Share A
  matures `F` later (the owner's check-in interval).

So with a compromised H the only condition H does not control is Share A:
the time-lock. Time is a natural number; enrolment is at time 0.

Gate G (a design option in this model): the KA also
records device-signed heartbeats on its own, without a readback from H, and
refuses a grant before `W` has passed since the last one on its own clock.
-/

namespace HeritageFormalSecurity.ReleaseGate

/-! ## Helpers on the latest time -/

def latest (l : List Nat) (t : Nat) : Nat := (l.filter (· ≤ t)).foldl max 0

theorem foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

theorem mem_le_foldl_max (l : List Nat) (a x : Nat) (h : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge ys _)
    · exact ih _ h

theorem foldl_max_le (l : List Nat) (a b : Nat) (hl : ∀ x ∈ l, x ≤ b) (ha : a ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (Nat.max_le.mpr ⟨ha, hl y (List.mem_cons.mpr (Or.inl rfl))⟩)

theorem le_latest (l : List Nat) (t x : Nat) (hx : x ∈ l) (ht : x ≤ t) : x ≤ latest l t :=
  mem_le_foldl_max _ _ _ (List.mem_filter.mpr ⟨hx, by simpa using ht⟩)

/-! ## The gate -/

/-- Heartbeats the KA accepts: those H does not suppress. -/
def accepted (hb : List Nat) (sup : Nat → Bool) : List Nat := hb.filter (fun t => !sup t)

/-- The Share A of the current generation is available at `t`. -/
def shareAOpen (q : Bool) (F : Nat) (acc : List Nat) (t : Nat) : Bool :=
  q || decide (latest acc t + F ≤ t)

/-- Today's gate with a compromised H: H supplies everything but Share A. -/
def grantToday (q : Bool) (F : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat) : Bool :=
  shareAOpen q F (accepted hb sup) t

/-- Gate G: also the KA's own window since the last device heartbeat. -/
def grantG (q : Bool) (F W : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat) : Bool :=
  grantToday q F hb sup t && decide (latest hb t + W ≤ t)

/-- The owner is alive at `t`: a heartbeat within the last `W`. -/
def aliveAt (W : Nat) (hb : List Nat) (t : Nat) : Prop := ∃ x ∈ hb, x ≤ t ∧ t < x + W

/-! ## Results -/

/-- A compromised H that suppresses every heartbeat from time `s` on obtains a
grant at `s + F`, however often the owner checks in. -/
theorem h_forces_absence (F s : Nat) (hb : List Nat) :
    grantToday false F hb (fun t => decide (s ≤ t)) (s + F) = true := by
  have hle : latest (accepted hb (fun t => decide (s ≤ t))) (s + F) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    have := hx.1.2
    simp at this
    omega
  simp [grantToday, shareAOpen]
  omega

/-- Under Q, today's gate is open at every time for a compromised H. -/
theorem q_today_open (F : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat) :
    grantToday true F hb sup t = true := by
  simp [grantToday, shareAOpen]

/-- Gate G: while the owner is alive on the KA's own record, no grant, for a
compromised H, with or without Q. Suppression at H does not reach the KA's
record, and forging heartbeats only keeps the owner alive. -/
theorem gateG_live_owner (q : Bool) (F W : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat)
    (h : aliveAt W hb t) : grantG q F W hb sup t = false := by
  obtain ⟨x, hx, hxt, htx⟩ := h
  have := le_latest hb t x hx hxt
  simp [grantG]
  intro _
  omega

/-- Gate G does not block a silent owner: once the last heartbeat is at or
before `s`, the grant is available at `s + max F W` (classical, H not
suppressing, or suppressing: suppression only removes heartbeats). -/
theorem gateG_silent_owner (F W s : Nat) (hb : List Nat) (sup : Nat → Bool)
    (hs : ∀ x ∈ hb, x ≤ s) : grantG false F W hb sup (s + max F W) = true := by
  have h1 : latest hb (s + max F W) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    exact hs x (List.mem_filter.mp hx).1
  have h2 : latest (accepted hb sup) (s + max F W) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    exact hs x hx.1.1
  have hF : F ≤ max F W := Nat.le_max_left F W
  have hW : W ≤ max F W := Nat.le_max_right F W
  simp [grantG, grantToday, shareAOpen]
  omega

/-- The contrast in one statement: an owner who checks in at time `s`, alive
until `s + W`, with `F ≤ W`. Today a compromised H suppressing from `s + 1`
grants at `s + 1 + F`, while the owner is alive if `1 + F < W`; gate G refuses. -/
theorem contrast (F W s : Nat) (hFW : 1 + F < W) :
    grantToday false F [s] (fun t => decide (s + 1 ≤ t)) (s + 1 + F) = true ∧
      grantG false F W [s] (fun t => decide (s + 1 ≤ t)) (s + 1 + F) = false := by
  refine ⟨h_forces_absence F (s + 1) [s], ?_⟩
  apply gateG_live_owner
  exact ⟨s, List.mem_singleton_self _, by omega, by omega⟩

end HeritageFormalSecurity.ReleaseGate
