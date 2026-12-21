import HeritageFormalSecurity.QuantumCastle

/-!
# Six cases: {CopyH} × {none, compromised H, compromised K} × {classical, Q}

Abstract model of the six cases and of option O1, a check-in sent also
directly to the KA.

Every case has CopyH. The forger may sit on the network path. The password
is not in the adversary's dictionary unless `guess` (assumption kept: it is
bounded by its guessing cost). The owner is alive and checks in from a
native device; `round` says that a Share A time-lock round has passed.

The KA release, as in `QuantumCastle.benAssets`, is an accepted readback.
With O1 (`ReleaseGate.grantG`) the KA also refuses while its own presence
record is recent; that record falls only to a forged device signature,
that is under Q without hybrid device keys.
-/

namespace HeritageFormalSecurity.AdversaryCases

open HeritageFormalSecurity.QuantumCastle

inductive Dom | none | h | k
  deriving DecidableEq, Repr

/-- The adversary of a case. -/
def adv (d : Dom) (q round guess : Bool) : Adv :=
  { q := q, hHost := d == .h, hCopy := true, kAll := d == .k, net := true,
    guess := guess, benMature := q || round || d == .h, ownMature := round }

/-- The KA releases Share B to the adversary's claim. -/
def kaReleases (o : Opt) (o1 : Bool) (a : Adv) : Bool :=
  readback o a && (!o1 || (a.q && !o.pq2))

/-- Beneficiary assets before a due release. A compromised H makes Share A
mature by suppressing check-ins (`ReleaseGate.h_forces_absence`). -/
def benBefore (o : Opt) (o1 : Bool) (a : Adv) : Bool :=
  rows a && a.benMature && (a.kAll || kaReleases o o1 a)

/-- Some target key reachable. -/
def reach (o : Opt) (o1 : Bool) (d : Dom) (q round guess : Bool) : Bool :=
  ownerRoot o (adv d q round guess) || benBefore o o1 (adv d q round guess)

/-! ## The six rows -/

/-- 1. None, classical: holds, whatever the options and rounds. -/
theorem none_classical (o : Opt) (o1 round : Bool) :
    reach o o1 .none false round false = false := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> rfl

/-- 2. None, Q: holds exactly with hybrid callbacks, or with hybrid device keys
and O1. -/
theorem none_q (p1 p2 o1 round : Bool) :
    reach ⟨p1, p2⟩ o1 .none true round false = !(p1 || (p2 && o1)) := by
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> rfl

/-- 3. Compromised H, classical: the owner root holds; beneficiary assets hold
exactly with O1 (today H forces absence). -/
theorem h_classical (o : Opt) (o1 round : Bool) :
    ownerRoot o (adv .h false round false) = false ∧
      reach o o1 .h false round false = !o1 := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> decide

/-- 4. Compromised H, Q: holds exactly with hybrid device keys and O1. Hybrid
callbacks do not help: H signs what it wants. -/
theorem h_q (p1 p2 o1 round : Bool) :
    reach ⟨p1, p2⟩ o1 .h true round false = !(p2 && o1) := by
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> rfl

/-- 5. Compromised K, classical: holds until a Share A round passes or the
password is guessed: the declared residual. -/
theorem k_classical (o : Opt) (o1 round guess : Bool) :
    reach o o1 .k false round guess = (round || guess) := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> cases guess <;> rfl

/-- 6. Compromised K, Q: fails with every option: declared residual. -/
theorem k_q (o : Opt) (o1 round guess : Bool) :
    reach o o1 .k true round guess = true := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases round <;> cases guess <;> rfl

/-- With hybrid callbacks, hybrid device keys and O1, every case without a
compromised K holds, under Q
and after any round. -/
theorem all_options (d : Dom) (q round : Bool) (hd : d ≠ .k) :
    reach ⟨true, true⟩ true d q round false = false := by
  cases d <;> cases q <;> cases round <;> first | rfl | exact absurd rfl hd

/-- O1 acts only for an owner whose presence reaches the KA without H, that
is from a native app. For an owner who uses only the PWA, which H serves,
O1 is void: against a compromised H the beneficiary route stays open,
classically and under Q, with every option. -/
def o1For (o1 native : Bool) : Bool := o1 && native

theorem h_pwa_only (o : Opt) (o1 q round : Bool) :
    reach o (o1For o1 false) .h q round false = true := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases q <;> cases round <;> rfl

end HeritageFormalSecurity.AdversaryCases
