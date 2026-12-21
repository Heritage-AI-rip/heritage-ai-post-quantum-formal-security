/-!
# Z-bound: who can authorise a release, which guesses meet a limiter, and W's absence

Abstract model of the proposed Z-bound design. It separates two claims:

1. who can authorise a release against an owner who answers;
2. which password guesses must pass through a rate limiter.

Part 3 covers W's unavailability and a fallback.
-/

namespace HeritageFormalSecurity.ReleaseAuthority

/-! ## 1. Release authority: control points -/

/-- Control points over a release.
- `hData`: H rows (SSH, database, backups).
- `kRuntime`: deploy or run code in the KA.
- `wPolicy`: change W's code, rules or key policy.
- `wStore`: write W's registry or window state directly.
- `wClock`: set the clock W measures its windows with.
- `wNotice`: suppress W's notices at W's sender.
- `ownerMail`: control of the owner's mailbox.
- `wRecovery`: recover W's admin account (and so `wPolicy`).
- `clientCode`: ship client code that owners' devices run. -/
structure Ctl where
  hData : Bool
  kRuntime : Bool
  wPolicy : Bool
  wStore : Bool
  wClock : Bool
  wNotice : Bool
  ownerMail : Bool
  wRecovery : Bool
  clientCode : Bool
  deriving DecidableEq, Repr

/-- W design choices that decide which control points matter.
- `drandClock`: W measures windows in drand rounds it verifies itself.
- `devicePoll`: an owner's devices fetch pending requests from W directly
  and cancel with a device signature, so mail alone cannot silence them. -/
structure WDesign where
  drandClock : Bool
  devicePoll : Bool
  deriving DecidableEq, Repr

/-- The adversary can make an answering owner look silent, or skip W's rule. -/
def wBypass (d : WDesign) (s : Ctl) : Bool :=
  s.wPolicy || s.wStore || s.wRecovery || (s.wClock && !d.drandClock) ||
    ((s.wNotice || s.ownerMail) && !d.devicePoll)

/-- Server route to the root against an answering owner: H rows, the KA
runtime, and a way past W. -/
def serverRelease (d : WDesign) (s : Ctl) : Bool :=
  s.hData && s.kRuntime && wBypass d s

/-- Client route: code shipped to the owner's device sees what the device
sees, under every server design. -/
def clientRelease (s : Ctl) : Bool := s.clientCode

def good : WDesign := ⟨true, true⟩

/-- With W's clock on drand and device polling, the providers of H and of K plus W's
clock, W's sender and the owner's mailbox still cannot release against an
answering owner. Only W's policy, store or account recovery can. -/
theorem hs_cannot_release (s : Ctl) (hp : s.wPolicy = false) (hs : s.wStore = false)
    (hr : s.wRecovery = false) : serverRelease good s = false := by
  rcases s with ⟨a, b, p, st, c, n, m, r, cc⟩
  simp_all [serverRelease, wBypass, good]

/-- W's own clock is a control point: whoever sets it shortens the window. -/
theorem own_clock_is_control :
    serverRelease ⟨false, true⟩ ⟨true, true, false, false, true, false, false, false, false⟩ = true := by
  decide

/-- Without device polling, the owner's mailbox is a control point. -/
theorem mailbox_is_control_without_poll :
    serverRelease ⟨true, false⟩ ⟨true, true, false, false, false, false, true, false, false⟩ = true := by
  decide

-- fields: hData kRuntime wPolicy wStore wClock wNotice ownerMail wRecovery clientCode

/-- The daily operator store (secrets file, synced copies): SSH to H,
the account token at the provider of K, merge and deploy rights for the clients. `wIn`:
it also holds a W admin token. -/
def dailyStore (wIn : Bool) : Ctl := ⟨true, true, wIn, false, false, false, false, false, true⟩

/-- Independence fails if the daily store reaches W's policy. -/
theorem daily_store_with_w_releases : serverRelease good (dailyStore true) = true := by decide

/-- With W's admin apart, the daily store cannot release through the servers. -/
theorem daily_store_apart_blocked : serverRelease good (dailyStore false) = false := by decide

/-- It still reaches every owner who installs a client it ships. -/
theorem daily_store_client_limit : clientRelease (dailyStore false) = true := by decide

/-- A mailbox that can recover the accounts at the provider of H, the provider
of K and W is one
control point over all three. -/
def recoveryMailbox : Ctl := ⟨true, true, false, false, false, false, false, true, false⟩
theorem recovery_mailbox_releases : serverRelease good recoveryMailbox = true := by decide

/-! ## 2. Password guesses: offline verifiers -/

/-- Adversary holdings relevant to password guessing.
- `hCopy`: H rows; `factor`: `F_g` (under Z-bound only via W's rules,
  an owner device, or silence).
- `authTable`: the sign-in table at the provider of K (App project).
- `saltKnown`: the per-user salt of the separate derivation (served by H).
- `legacyRows`: pre-cutover legacy release rows at H (a password-wrapped vault key,
  Argon2id with its salt stored beside it). -/
structure PwCap where
  hCopy : Bool
  factor : Bool
  authTable : Bool
  saltKnown : Bool
  legacyRows : Bool
  deriving DecidableEq, Repr

/-- Where W's OPRF is in the derivation, and whether legacy rows are gone. -/
structure PwDesign where
  oprfEnvelope : Bool
  oprfSignIn : Bool
  legacyRemoved : Bool
  deriving DecidableEq, Repr

/-- The adversary holds an offline verifier of the password. -/
def offline (p : PwDesign) (c : PwCap) : Bool :=
  (c.hCopy && c.factor && !p.oprfEnvelope) ||
    (c.authTable && c.saltKnown && !p.oprfSignIn) ||
    (c.hCopy && c.legacyRows && !p.legacyRemoved)

/-- The limiter claim, "every guess goes through W", holds for every adversary
exactly when all three verifiers pass through W or are gone. -/
theorem limiter_claim_iff (p : PwDesign) :
    (∀ c, offline p c = false) ↔
      (p.oprfEnvelope = true ∧ p.oprfSignIn = true ∧ p.legacyRemoved = true) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h ⟨true, true, false, false, false⟩
      cases ho : p.oprfEnvelope <;> simp_all [offline]
    · have := h ⟨false, false, true, true, false⟩
      cases ho : p.oprfSignIn <;> simp_all [offline]
    · have := h ⟨true, false, false, false, true⟩
      cases ho : p.legacyRemoved <;> simp_all [offline]
  · rintro ⟨h1, h2, h3⟩ c
    simp [offline, h1, h2, h3]

/-- The derived sign-in option (sign-in value from Argon2id, not through W): the
sign-in table at the provider of K with the salt is an offline verifier, with no H rows
and no `F_g`. -/
theorem split_derivation_auth_table_offline :
    offline ⟨true, false, true⟩ ⟨false, false, true, true, false⟩ = true := by decide

/-- Legacy rows at H alone are an offline verifier until removed. -/
theorem legacy_rows_offline :
    offline ⟨true, true, false⟩ ⟨true, false, false, false, true⟩ = true := by decide

/-! ## 3. W unavailable, and a fallback -/

/-- A grant registered at `r` is released by time `t` if W is available at
some moment between `r + win` and `t`, or if a fallback matures by `t`
(`fb`: fallback delay, if any). -/
def releasedBy (win r t : Nat) (avail : Nat → Bool) (fb : Option Nat) : Prop :=
  (∃ t', r + win ≤ t' ∧ t' ≤ t ∧ avail t' = true) ∨
    (∃ y, fb = some y ∧ r + y ≤ t)

/-- Fail-closed: without a fallback, if W never comes back the grant is never
released, however long the beneficiary waits. -/
theorem w_gone_grant_lost (win r : Nat) (avail : Nat → Bool)
    (hgone : ∀ t, r + win ≤ t → avail t = false) (t : Nat) :
    ¬ releasedBy win r t avail none := by
  rintro (⟨t', h1, _, h3⟩ | ⟨y, hy, _⟩)
  · simp [hgone t' h1] at h3
  · cases hy

/-- A fallback releases at `r + y` whatever W does. -/
theorem fallback_releases (win r y : Nat) (avail : Nat → Bool) :
    releasedBy win r (r + y) avail (some y) :=
  Or.inr ⟨y, rfl, Nat.le_refl _⟩

/-- Its cost: the fallback does not ask the owner. Any party that can trigger
it (by registering a request at `r`) gets the release at `r + y`, even if
the owner answers and W refuses. -/
theorem fallback_ignores_owner (win r y : Nat) :
    releasedBy win r (r + y) (fun _ => false) (some y) :=
  fallback_releases win r y _

end HeritageFormalSecurity.ReleaseAuthority
