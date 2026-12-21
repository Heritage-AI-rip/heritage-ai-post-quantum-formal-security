import HeritageFormalSecurity.ReleaseGate
import HeritageFormalSecurity.ReleaseRules

/-!
# G, D and L as assigned

Abstract model of the presence design. Time in days unless a
result says hours. The release window of G with the KA's current period
and the 30-day default, the check-in order, the gesture rule and the check
value are in `PresenceRecording.lean`.

- Window: `W = P + L_KA`, with `P` the KA's current period and `L_KA` the
  ladder in force at H (16 days in the deployed design), never larger.
- Base (time source of G): the later of the last generation commit and the last direct
  check-in the KA recorded.
- Period record: the KA keeps the period with a sequence number; a change needs
  an enrolled, active device and the current number; a device adopts a period
  only from a verified KA receipt with a higher number.
- Revocation at K: a revocation at the KA needs another enrolled, active device of the
  owner; H cannot revoke.
- Check-in order: the direct check-in is sent before any blocking read from H, in the
  three entries.
- Reminder days: reminders at due − 3, due − 1, due, due + 7, due + 8 and due + 9 days,
  at 10:00 local time, scheduled inexactly.
-/

namespace HeritageFormalSecurity.PresenceRules

open HeritageFormalSecurity.ReleaseGate

/-! ## Window and base -/

def lKA : Nat := 16

def window (P : Nat) : Nat := P + lKA

def base (gen direct : Nat) : Nat := max gen direct

/-- Release window of G: the KA allows a release at `t` (its clock not below its mark). -/
def gOpen (P gen direct t : Nat) : Bool := decide (base gen direct + window P ≤ t)

/-- G never delays an honest delivery. In the honest flow the direct check-in
travels with the generation commit (`direct ≤ gen`), and every honest path
begins no earlier than the period plus the ladder `lad` after it, with
`L_KA ≤ lad` (check 1 of the release design). -/
theorem g_no_delay (P gen direct t lad : Nat) (hd : direct ≤ gen) (hl : lKA ≤ lad)
    (ht : gen + P + lad ≤ t) : gOpen P gen direct t = true := by
  have hm : max gen direct = gen := Nat.max_eq_left hd
  simp only [gOpen, base, window, lKA, hm, decide_eq_true_eq]
  simp only [lKA] at hl
  omega

/-- If H refused the last check-ins (an outage), so that the last direct
check-in is later than the last generation, the release waits until that
check-in plus the window, and no longer. -/
theorem g_outage_bounded (P gen direct t : Nat) (hd : gen ≤ direct)
    (ht : direct + window P ≤ t) : gOpen P gen direct t = true := by
  have hm : max gen direct = direct := Nat.max_eq_right hd
  simp only [gOpen, base, hm, decide_eq_true_eq]
  exact ht

/-- The same in `ReleaseGate` terms: with every KA record at or before `g`,
the gate with `W = P + L_KA` is open at `g + P + L_KA`. -/
theorem g_no_delay_gate (P g : Nat) (hb : List Nat) (sup : Nat → Bool)
    (hs : ∀ x ∈ hb, x ≤ g) : grantG false P (window P) hb sup (g + P + lKA) = true := by
  have h1 : latest hb (g + P + lKA) ≤ g := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    exact hs x (List.mem_filter.mp hx).1
  have h2 : latest (accepted hb sup) (g + P + lKA) ≤ g := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    exact hs x hx.1.1
  simp only [window, lKA] at *
  simp [grantG, grantToday, shareAOpen]
  omega

/-! ## The release against a compromised H, with the assigned window -/

/-- A native owner holds with `W = P + L_KA`, whatever the mode and with or
without Q, when they answer the reminder at 3 or 1 days before the due date,
or check in unprompted more often than the period. -/
theorem release_native (q : Bool) (P a s : Nat) (m : ReleaseRules.Mode) (ha : 1 ≤ a)
    (haP : a ≤ P) (hs : s < P) :
    ReleaseRules.run ReleaseRules.dl q P (window P) a s .prompted m = .holds ∧
      ReleaseRules.run ReleaseRules.dl q P (window P) a s .spontaneous m = .holds := by
  have h1 : P - a < P + 16 := by omega
  have h2 : s < P + 16 := by omega
  constructor <;> cases q <;> cases m <;>
    simp [ReleaseRules.run, ReleaseRules.cycle, ReleaseRules.dl, ReleaseRules.native, window,
      lKA, h1, h2]

/-- One cycle with an owner who answers a reminder on day `c` of the cycle,
under the check-in order: the direct check-in is recorded in both modes, so the owner holds
exactly when `c` comes before the KA opens. Under Q, or after a D-only record,
H's earliest grant is the window; classically after a generation commit it
is the later of the Share A round and the window, which is the window. -/
def holdsAt (P c : Nat) : Bool := decide (c < window P)

/-- Reminder days, in days from the base: every reminder comes before the window ends,
the last one at due + 9 days. -/
def reminderDays (P : Nat) : List Nat := [P - 3, P - 1, P, P + 7, P + 8, P + 9]

theorem every_reminder_in_time (P : Nat) : ∀ c ∈ reminderDays P, holdsAt P c = true := by
  intro c hc
  simp only [reminderDays, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [holdsAt, window, lKA]
  apply decide_eq_true
  omega

/-- Reminder days and times in hours. The base is the KA receipt time `b`; the reminder of
day offset `k` (from the base) fires at 10:00 on that calendar day, `z` hours
of time zone offset, with up to `drift` hours of inexact scheduling. Every
reminder up to due + 9 days fires after the base and before the KA opens,
for any receipt hour and time zone, with a drift under 5 days. -/
theorem reminders_in_hours (b P k z drift : Nat) (hP : 15 ≤ P) (hk : P - 3 ≤ k) (hk2 : k ≤ P + 9)
    (hd : drift < 120) :
    let day := (b + z + 24 * k) / 24
    let fire := 24 * day + 10 - z + drift
    b < fire ∧ fire < b + 24 * (P + lKA) := by
  simp only [lKA]
  constructor <;> omega

/-! ## The period record -/

structure PRec where
  period : Nat
  seq : Nat
  deriving DecidableEq, Repr

inductive Signer | device (enrolled active : Bool) | server
  deriving DecidableEq, Repr

def allowed (p : Nat) : Bool := p == 15 || p == 30 || p == 60 || p == 90

/-- A period change at the KA. -/
def applyChange (r : PRec) (s : Signer) (p seen : Nat) : PRec :=
  match s with
  | .device true true => if seen == r.seq && allowed p then ⟨p, r.seq + 1⟩ else r
  | _ => r

theorem server_cannot_change (r : PRec) (p seen : Nat) : applyChange r .server p seen = r := rfl

theorem inactive_cannot_change (r : PRec) (e a : Bool) (p seen : Nat) (h : ¬(e = true ∧ a = true)) :
    applyChange r (.device e a) p seen = r := by
  cases e <;> cases a <;> simp_all [applyChange]

/-- A change made with a stale sequence number is refused: a device that was
offline never overwrites a later change. -/
theorem stale_change_refused (r : PRec) (p seen : Nat) (h : seen ≠ r.seq) :
    applyChange r (.device true true) p seen = r := by
  simp [applyChange, h]

theorem seq_monotone (r : PRec) (s : Signer) (p seen : Nat) : r.seq ≤ (applyChange r s p seen).seq := by
  cases s with
  | server => simp [applyChange]
  | device e a =>
    cases e <;> cases a <;> simp [applyChange] <;> split <;> simp

/-- A device adopts a period only from a verified KA receipt with a
higher sequence number. A replayed older receipt, or a value from H, never
moves it back. -/
def adopt (held receipt : PRec) : PRec := if held.seq < receipt.seq then receipt else held

theorem adopt_never_back (held receipt : PRec) : held.seq ≤ (adopt held receipt).seq := by
  unfold adopt; split <;> omega

theorem adopt_old_ignored (held receipt : PRec) (h : receipt.seq ≤ held.seq) :
    adopt held receipt = held := by
  unfold adopt; split <;> first | rfl | omega

/-! ## Revocation at the KA -/

/-- A revocation of `target` is accepted only if signed by another enrolled,
active device of the same owner. -/
def revokeOk (s : Signer) (signerIsTarget : Bool) : Bool :=
  match s with
  | .device true true => !signerIsTarget
  | _ => false

theorem server_cannot_revoke (t : Bool) : revokeOk .server t = false := rfl

/-- Declared residual: an owner with a single device cannot revoke it at the
KA; whoever holds it and knows the password keeps the owner present
(availability, not secrecy). -/
theorem single_device_cannot_revoke (e a : Bool) : revokeOk (.device e a) true = false := by
  cases e <;> cases a <;> rfl

/-! ## Check-in order: the direct check-in before any blocking read from H -/

inductive Step | direct | readH | other
  deriving DecidableEq, Repr

/-- The direct check-in is recorded if it comes before the first blocking read
from H; a compromised H stalls every read from H. -/
def recordedUnderStall : List Step → Bool
  | [] => false
  | .direct :: _ => true
  | .readH :: _ => false
  | .other :: rest => recordedUnderStall rest

/-- The check-in order: each of the three entries starts with the direct check-in. -/
def entryBaseline (rest : List Step) : List Step := .direct :: rest

theorem ordered_checkin_recorded (rest : List Step) : recordedUnderStall (entryBaseline rest) = true := rfl

/-- Why the check-in order names the silent seal: today it reads from H first; a direct
check-in placed after that read is never sent while H stalls. -/
theorem silent_seal_today : recordedUnderStall [.readH, .direct] = false := rfl

/-- Exact margin for L: all six reminders come before `P + L` if and only if
`L ≥ 10`. The 16 days in force come from H's ladder (`g_no_delay`), not from
the reminders. -/
theorem reminders_need_ten (P L : Nat) (hP : 3 ≤ P) :
    (∀ c ∈ reminderDays P, c < P + L) ↔ 10 ≤ L := by
  constructor
  · intro h; have := h (P + 9) (by simp [reminderDays]); omega
  · intro hL c hc; simp [reminderDays] at hc; omega

end HeritageFormalSecurity.PresenceRules
