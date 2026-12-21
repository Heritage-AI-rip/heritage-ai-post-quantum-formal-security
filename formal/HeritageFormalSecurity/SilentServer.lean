import HeritageFormalSecurity.ReleaseGate

/-!
# The compromised server that only stays silent

Abstract model. The question: to cause the owner's silence, a compromised
H must block check-ins and reminders for a whole period, and the owner
notices. Does O1 still help?

Facts of the deployed design:
- each accepted heartbeat advances the owner's release generation at the KA
  and revokes the previous release generation's death Share B
  (the commit of a release generation); K's grant step requires the
  active generation and refuses a stale one. An old release Share A is useless once the owner's heartbeat is
  accepted, because its Share B is revoked;
- the Share A round is `F` days after the reseal; the
  reminder ladder runs on H after it;
- the app schedules no reminder on the device.

Two strategies of a compromised H. Both send no reminder. `silent` forwards
every check-in; `block` also refuses the readback of every check-in. The
native app shows "accepted" only after the KA's signed readback, so a native
owner whose check-in is refused sees it. The PWA's code comes from H, which
can show "accepted" for a refused check-in.

Outcomes, best to worst: the beneficiary assets stay closed (`holds`); they
fall after the owner saw a refused check-in (`visible`); they fall without
any sign to the owner (`unseen`).
-/

namespace HeritageFormalSecurity.SilentServer

open HeritageFormalSecurity.ReleaseGate

inductive Owner | spontaneous | prompted | pwaOnly
  deriving DecidableEq, Repr

inductive Strat | silent | block
  deriving DecidableEq, Repr

inductive Out | holds | visible | unseen
  deriving DecidableEq, Repr

def Out.rank : Out → Nat
  | .holds => 0 | .visible => 1 | .unseen => 2

def native : Owner → Bool
  | .pwaOnly => false | _ => true

/-- The owner checks in before the round. `lr`: a reminder the app schedules
on the device at each check-in, independent of H. A PWA-only owner is taken
at best: it checks in. -/
def attempts (w : Owner) (lr : Bool) : Bool :=
  match w with
  | .spontaneous => true
  | .prompted => lr
  | .pwaOnly => true

/-- The check-in reaches the KA: H forwards it, or, with O1, the native app
also sends it directly. -/
def reachesKA (w : Owner) (s : Strat) (o1 lr : Bool) : Bool :=
  attempts w lr && (s == .silent || (o1 && native w))

def outcome (w : Owner) (s : Strat) (o1 lr : Bool) : Out :=
  if reachesKA w s o1 lr then .holds
  else if attempts w lr && native w then .visible
  else .unseen

/-- H plays its best strategy. -/
def worst (w : Owner) (o1 lr : Bool) : Out :=
  if (outcome w .silent o1 lr).rank ≥ (outcome w .block o1 lr).rank
  then outcome w .silent o1 lr else outcome w .block o1 lr

/-! ## Verdicts -/

/-- Spontaneous check-ins: without O1 the assets fall, but only after the
owner saw a refused check-in; with O1 they hold. The reminder is irrelevant. -/
theorem spontaneous (lr : Bool) :
    worst .spontaneous false lr = .visible ∧ worst .spontaneous true lr = .holds := by
  cases lr <;> decide

/-- Check-ins only on a reminder: without a reminder independent of H the
assets fall unseen, with or without O1. -/
theorem prompted_no_reminder (o1 : Bool) : worst .prompted o1 false = .unseen := by
  cases o1 <;> decide

/-- With the device reminder, the prompted owner is a spontaneous one. -/
theorem prompted_with_reminder :
    worst .prompted false true = .visible ∧ worst .prompted true true = .holds := by
  decide

/-- PWA only: unseen with every option. -/
theorem pwa_only (o1 lr : Bool) : worst .pwaOnly o1 lr = .unseen := by
  cases o1 <;> cases lr <;> decide

/-- The silent strategy alone defeats O1 for a prompted owner: H blocks
nothing, and the owner notices nothing. -/
theorem silent_defeats_o1 : outcome .prompted .silent true false = .unseen := by decide

/-- Every combination holds for native owners only with both O1 and the
device reminder. -/
theorem native_holds_iff (w : Owner) (hw : native w = true) (o1 lr : Bool) :
    worst w o1 lr = .holds ↔ (o1 = true ∧ (w = .spontaneous ∨ lr = true)) := by
  cases w <;> cases o1 <;> cases lr <;> simp_all [native] <;> decide

/-! ## Timing, and the opposite risk -/

/-- O1 opens a due release on time. With the last check-in at or before `s`
and the window `W` at most the period `F` plus the ladder `L`, the gate is
open at `s + F + L`, when an honest H would deliver. -/
theorem o1_no_delay (F W L s : Nat) (hb : List Nat) (sup : Nat → Bool)
    (hs : ∀ x ∈ hb, x ≤ s) (hW : W ≤ F + L) :
    grantG false F W hb sup (s + F + L) = true := by
  have h1 : latest hb (s + F + L) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    exact hs x (List.mem_filter.mp hx).1
  have h2 : latest (accepted hb sup) (s + F + L) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    exact hs x hx.1.1
  simp [grantG, grantToday, shareAOpen]
  omega

/-- The owner's last check-in is at `s`. Without O1, a silent H grants at `s + F`, before the ladder: `L` days
early and with no reminder sent. With O1 and `W = F + L`, it must wait for
`s + F + L`. O1 removes the head start, not the missing reminders. -/
theorem silent_head_start (F L s : Nat) (hL : 0 < L) (hb : List Nat)
    (hlast : s ∈ hb) (hs : ∀ x ∈ hb, x ≤ s) :
    grantToday false F hb (fun _ => false) (s + F) = true ∧
      grantG false F (F + L) hb (fun _ => false) (s + F) = false := by
  have hle : latest (accepted hb (fun _ => false)) (s + F) ≤ s := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    exact hs x hx.1.1
  have hge : s ≤ latest hb (s + F) := le_latest _ _ _ hlast (Nat.le_add_right s F)
  constructor
  · simp [grantToday, shareAOpen]; omega
  · simp [grantG]
    intro _
    omega

/-- The opposite risk: any check-in that reaches the KA within `W` keeps a
due release closed. A device that sends check-ins without the owner
(background tasks, another person with the unlocked device) would block it
for as long as it sends. -/
theorem o1_blocked_by_any_checkin (F W : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat)
    (h : aliveAt W hb t) : grantG false F W hb sup t = false :=
  gateG_live_owner false F W hb sup t h

end HeritageFormalSecurity.SilentServer
