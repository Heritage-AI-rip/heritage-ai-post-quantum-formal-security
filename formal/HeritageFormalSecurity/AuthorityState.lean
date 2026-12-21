import HeritageFormalSecurity.PresenceRecording

/-!
# The owner's state at the Key Authority: grant scope, claim retry and revocation with generations

Abstract model of the grant scope, the claim retry, the revocation at K and
the check value of the presence design. Joins in one state the release generation, the owner's
authority generation, the device set and the owner state (P08), with the
scope and refusal of G (P04, P10).

- Grant scope: G applies to every beneficiary grant, designated or default mailbox,
  and not to owner factor leases, Level 2 recovery or the owner's operations.
- Claim retry: a refusal is retryable, names the earliest time, does not end the claim
  and does not move its deadline.
- Revocation at K: the KA accepts a check-in only from a device active in its own records,
  while the owner state is active; a revocation needs another enrolled, active
  device of the owner; H cannot revoke.
-/

namespace HeritageFormalSecurity.AuthorityState

open HeritageFormalSecurity.PresenceRules

/-! ## Grant scope -/

inductive Op
  | grant (defaultMailbox : Bool)
  | ownerLease
  | level2
  | ownerOp
  deriving DecidableEq, Repr

def gated : Op → Bool
  | .grant _ => true
  | _ => false

theorem grant_scope_every_grant (m : Bool) : gated (.grant m) = true := rfl

/-- G never delays the owner's own access or recovery. -/
theorem grant_scope_owner_not_gated (o : Op) (h : ∀ m, o ≠ .grant m) : gated o = false := by
  cases o with
  | grant m => exact absurd rfl (h m)
  | _ => rfl

/-! ## Claim retry: refusal and retry -/

/-- A claim with its deadline; a refusal returns the earliest time. -/
structure Claim where
  deadline : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- One attempt at time `t` against a gate that opens at `e`. -/
def attempt (c : Claim) (e t : Nat) : Bool × Claim :=
  if e ≤ t then (true, c) else (false, c)

/-- A refusal neither ends the claim nor moves its deadline. -/
theorem claim_retry_keeps_claim (c : Claim) (e t : Nat) : (attempt c e t).2 = c := by
  unfold attempt; split <;> rfl

/-- Gate alone, evaluated at its fixed opening time. The non-strict
comparison here does not authorize an attempt at the deadline. -/
theorem claim_retry_completes (c : Claim) (e : Nat) (h : e ≤ c.deadline) :
    (attempt c e e).1 = true ∧ e ≤ c.deadline := by
  simp [attempt, h]

/-- A live claim with a finite, fixed deadline. The gate is sampled at
`t` and the last deadline check at `u`. Other grant checks are outside
this projection. No scheduler or successful delivery is assumed. -/
def retryWindow (c : Claim) (e t u : Nat) : Bool :=
  c.live && (attempt c e t).1 && decide (u < c.deadline)

/-- For ordered samples the whole interval must fit between the opening
(inclusive) and expiry (exclusive). The gate may already have passed when
the deadline check refuses the operation. -/
theorem claim_retry_window (c : Claim) (e t u : Nat) (order : t ≤ u) :
    (retryWindow c e t u = true ↔
      c.live = true ∧ e ≤ t ∧ t ≤ u ∧ u < c.deadline) ∧
    (u = c.deadline → retryWindow c e t u = false) := by
  by_cases h : e ≤ t <;> simp [retryWindow, attempt, h, order] <;> omega

example : retryWindow ⟨7, true⟩ 4 4 6 = true := by decide
example : (attempt ⟨7, true⟩ 7 7).1 = true ∧
    retryWindow ⟨7, true⟩ 7 7 7 = false := by decide
example : retryWindow ⟨7, true⟩ 4 4 7 = false := by decide

/-! ## Revocation at K and the check value with generations: one state -/

structure St where
  active : Nat → Bool      -- device id ↦ active at the KA
  ownerActive : Bool
  authGen : Nat            -- the owner's active authority generation at the KA
  relGen : Nat             -- release generation
  deriving Inhabited

inductive Signer | device (id : Nat) | server
  deriving DecidableEq, Repr

/-- A check-in from device `d`, signed for authority generation `g`. It is
accepted only from an active device, for an active owner, for the active
generation; it commits a new release generation. -/
def checkin (s : St) (d g : Nat) : Bool × St :=
  if s.active d && s.ownerActive && g == s.authGen then
    (true, { s with relGen := s.relGen + 1 })
  else (false, s)

/-- A revocation of `target`, signed by `sg`. -/
def revoke (s : St) (sg : Signer) (target : Nat) : St :=
  match sg with
  | .server => s
  | .device d =>
    if s.active d && d != target then
      { s with active := fun x => if x = target then false else s.active x }
    else s

/-- A password change, Level 1 rekey or Level 2 recovery. -/
def newAuthority (s : St) : St := { s with authGen := s.authGen + 1 }

/-- H cannot revoke. -/
theorem server_revoke_noop (s : St) (t : Nat) : revoke s .server t = s := rfl

/-- A device cannot revoke itself, so a single device is never revoked. -/
theorem self_revoke_noop (s : St) (d : Nat) : revoke s (.device d) d = s := by
  simp [revoke]

/-- A revocation never deactivates its signer: the owner keeps an active device. -/
theorem revoke_keeps_signer (s : St) (d t : Nat) (h : s.active d = true) :
    (revoke s (.device d) t).active d = true := by
  unfold revoke
  by_cases hdt : d = t
  · subst hdt; simp [h]
  · simp [h, hdt]

/-- After a valid revocation, the revoked device's check-ins are refused. -/
theorem revoked_refused (s : St) (d t g : Nat) (h : s.active d = true) (hne : d ≠ t) :
    (checkin (revoke s (.device d) t) t g).1 = false := by
  simp [revoke, checkin, h, hne]

/-- A check-in supersedes the previous release generation. -/
theorem checkin_supersedes (s : St) (d g : Nat) (h : (checkin s d g).1 = true) :
    s.relGen < (checkin s d g).2.relGen := by
  unfold checkin at *
  by_cases hc : (s.active d && s.ownerActive && g == s.authGen) = true
  · simp only [hc, ↓reduceIte]; omega
  · simp only [hc, ↓reduceIte, Bool.false_eq_true] at h

/-- After a new authority generation, a check-in signed for the previous one
is refused, whatever device sends it. -/
theorem stale_after_new_authority (s : St) (d : Nat) :
    (checkin (newAuthority s) d s.authGen).1 = false := by
  simp [checkin, newAuthority]

/-- A refused check-in changes nothing. -/
theorem refused_no_change (s : St) (d g : Nat) (h : (checkin s d g).1 = false) :
    (checkin s d g).2.relGen = s.relGen := by
  unfold checkin at *
  by_cases hc : (s.active d && s.ownerActive && g == s.authGen) = true
  · simp only [hc, ↓reduceIte, Bool.true_eq_false] at h
  · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- A suspended owner state refuses every check-in. -/
theorem inactive_owner_refused (s : St) (d g : Nat) (h : s.ownerActive = false) :
    (checkin s d g).1 = false := by
  simp [checkin, h]

end HeritageFormalSecurity.AuthorityState
