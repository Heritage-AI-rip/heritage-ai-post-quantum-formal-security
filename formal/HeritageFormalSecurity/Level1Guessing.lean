/-!
# Level 1 password path: offline guessing against coalitions

Abstract model of the candidate design (CAND).

At CAND the owner envelope `Env_g = AEAD(KEK_g, K_owner)` is stored at H, and
`KEK_g = HKDF(P, salt = F_g)` with `P = Argon2id(password)`. The factor `F_g`
is a constant stored at K and released by a factor lease to an active device
key after step-up. K never learns whether a password guess was right and
counts no leases. Whoever holds `Env_g` and `F_g` can test passwords offline,
without limit.

Two alternatives from prior art (usage-limited OPRF):
- `oprfStored`: the OPRF key replaces `F_g` but lives in K storage;
- `oprfSealed`: the OPRF key lives in non-exportable hardware at K and is
  erased after `u` evaluations, as in SVR3.
-/

namespace HeritageFormalSecurity.Level1Guessing

inductive Design | salt | oprfStored | oprfSealed
  deriving DecidableEq, Repr

/-- What an adversary holds. `envelope`: a copy of `Env_g` (H storage, or the
owner's account). `kStore`: a copy of K storage. `lease`: one successful
factor lease or OPRF evaluation through K's API (an active device key and a
step-up). -/
structure Adv where
  envelope : Bool
  kStore : Bool
  lease : Bool
  deriving DecidableEq, Repr

/-- The adversary can test password guesses offline, without limit. -/
def offline : Design → Adv → Bool
  | .salt, a => a.envelope && (a.kStore || a.lease)
  | .oprfStored, a => a.envelope && a.kStore
  | .oprfSealed, _ => false

/-- Coalition K-01 / K-02 (copies of H and K storage). -/
def k01 : Adv := { envelope := true, kStore := true, lease := false }

/-- An adversary with the envelope and one factor lease, no server copy. -/
def leaseOnly : Adv := { envelope := true, kStore := false, lease := true }

/-- At CAND the K-01 coalition guesses offline at once: no time-lock, round
or heartbeat enters `offline`, so no time-based delay slows this path. -/
theorem salt_k01_offline : offline .salt k01 = true := by decide

/-- One lease is enough at CAND: `F_g` is a constant, so one release gives
unlimited guesses. -/
theorem salt_one_lease_offline : offline .salt leaseOnly = true := by decide

/-- An OPRF whose key is in K storage gains nothing against K-01. -/
theorem oprfStored_k01_offline : offline .oprfStored k01 = true := by decide

/-- It does close the one-lease path. -/
theorem oprfStored_lease_online : offline .oprfStored leaseOnly = false := by decide

/-- Only a key that cannot leave hardware removes offline guessing for every
adversary of this model, K-01 included. -/
theorem oprfSealed_never_offline (a : Adv) : offline .oprfSealed a = false := rfl

/-- Without offline guessing, guesses go through K's evaluations. With `u`
evaluations per key before erasure, at most `u` guesses are ever tested. -/
theorem sealed_guess_bound (u used : Nat) (h : used ≤ u) (g : Nat)
    (hg : g ≤ used) : g ≤ u := Nat.le_trans hg h

/-- Under CAND, which designs leave K-01 an offline path. -/
theorem k01_offline_iff (d : Design) : offline d k01 = true ↔ d ≠ .oprfSealed := by
  cases d <;> decide

end HeritageFormalSecurity.Level1Guessing
