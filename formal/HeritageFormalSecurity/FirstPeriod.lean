import HeritageFormalSecurity.PresenceRules

/-!
# P04: the first period comes only from the owner's period change

Abstract model of the period record at the KA after the default-period rule.

- The direct check-in (D) records the presence only. It never writes a period,
  on a new device, a reinstall or any later run.
- With no period at the KA, both windows use the default of 30 days
  (`PresenceRecording.period`, `Level2Wait.w2Wait`).
- A period reaches the KA only through the owner's period change: signed by an
  enrolled, active device, with the current sequence number (0 while the KA
  holds none), an allowed value, and H's admission. The first period is
  such a change, not a separate step, and no device sends one by itself.
- H cannot write a period. H can refuse its admission; the KA then keeps what
  it holds, and with none the default of 30 days stays, which the app shows as
  the KA's value.
-/

namespace HeritageFormalSecurity.FirstPeriod

open HeritageFormalSecurity.PresenceRules (PRec allowed Signer)

structure Ka where
  held : Option PRec
  presences : Nat
  deriving DecidableEq, Repr

/-- The KA's current sequence number: 0 while it holds no period. -/
def heldSeq (k : Ka) : Nat := match k.held with
  | none => 0
  | some r => r.seq

/-- The direct check-in: the presence is recorded, the period record is untouched. -/
def directD (k : Ka) : Ka := ⟨k.held, k.presences + 1⟩

/-- The owner's period change: an enrolled, active device, the current sequence
number, an allowed value and H's admission (`a24`). Anything else leaves the KA
as it is. -/
def change (k : Ka) (s : Signer) (a24 : Bool) (p seen : Nat) : Ka :=
  match s with
  | .device true true =>
    if a24 && allowed p && seen == heldSeq k then ⟨some ⟨p, heldSeq k + 1⟩, k.presences⟩ else k
  | _ => k

/-- D records the presence whatever the KA holds, and never writes a period. -/
theorem first_period_presence_recorded (k : Ka) :
    (directD k).presences = k.presences + 1 ∧ (directD k).held = k.held :=
  ⟨rfl, rfl⟩

/-- Without H's admission no period is written, the first one included. -/
theorem first_period_needs_admission (k : Ka) (s : Signer) (p seen : Nat) :
    change k s false p seen = k := by
  cases s with
  | server => rfl
  | device e a => cases e <;> cases a <;> simp [change]

/-- H cannot write a period, even with its own admission. -/
theorem first_period_server_cannot_set (k : Ka) (a24 : Bool) (p seen : Nat) :
    change k .server a24 p seen = k := rfl

/-- A device that is not enrolled and active cannot write a period. -/
theorem first_period_inactive_cannot_set (k : Ka) (e a a24 : Bool) (p seen : Nat)
    (h : ¬(e = true ∧ a = true)) : change k (.device e a) a24 p seen = k := by
  cases e <;> cases a <;> simp_all [change]

/-- The owner's change, admitted, with an allowed value and the current number,
becomes the KA's record; on an empty KA it is the first period, sequence 1. -/
theorem first_period_owner_change (k : Ka) (hk : k.held = none) (p : Nat) (hp : allowed p = true) :
    (change k (.device true true) true p 0).held = some ⟨p, 1⟩ := by
  simp [change, heldSeq, hk, hp]

/-- Two devices racing a first change: the KA keeps the first, and the second,
made with the stale number 0, is refused. -/
theorem first_period_first_wins (k : Ka) (hk : k.held = none) (l1 l2 : Nat)
    (h1 : allowed l1 = true) :
    let k1 := change k (.device true true) true l1 0
    k1.held = some ⟨l1, 1⟩ ∧ (change k1 (.device true true) true l2 0).held = some ⟨l1, 1⟩ := by
  simp [change, heldSeq, hk, h1]

/-- Until an admitted owner's change, the KA holds no period: any number of
check-ins and of refused or foreign changes leave it empty, so the windows use
the default of 30 days. -/
theorem first_period_default_until_change (k : Ka) (hk : k.held = none) (s : Signer) (p seen : Nat) :
    (directD k).held = none ∧ (change k s false p seen).held = none ∧
      (change k .server true p seen).held = none := by
  refine ⟨hk, ?_, hk⟩
  rw [first_period_needs_admission]; exact hk

/-- An instance: the KA holds 60 (sequence 3); a reinstalled device's check-in
leaves it at 60, and a change made with the stale number 0 is refused. -/
example : (directD ⟨some ⟨60, 3⟩, 7⟩).held = some ⟨60, 3⟩ ∧
    (change ⟨some ⟨60, 3⟩, 7⟩ (.device true true) true 15 0).held = some ⟨60, 3⟩ := by decide

end HeritageFormalSecurity.FirstPeriod
