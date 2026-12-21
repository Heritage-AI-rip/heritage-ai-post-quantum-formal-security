/-!
# The approved architecture: what it withstands, and its one open hole

Abstract model. Architecture: the candidate design (CAND) plus these
approved changes:
- Z-edge: `F_g` and Share B wrapped at K with a key outside the database;
- derived sign-in: the sign-in value is derived from the password, never the password;
- breached-password check queried directly from the device;
- Argon2id profile raised.

Not approved, so not in this model: Z-bound (W), administrative separation.

Capabilities, by provider:
- Provider of H: `hCopy` (H rows and backups), `hHost` (the H server and its
  environment), `legacyRows` (pre-cutover release rows:
  vault key time-locked and password-wrapped at H only).
- Provider of K: `kDump` (raw copy, dump or backup of K), `kSql` (SQL at K),
  `kSecrets` (K's edge function secrets), `kRuntime` (code in the KA function),
  `authTable` (the sign-in table), `authPlain` (the sign-in value as received).
- Neither: `aMature` (a retained time-lock round has passed; public drand),
  `guess` (the password is in the adversary's dictionary).
- `opStore`: the operator's workstation, which reaches H and K during the
  implementation phase. Outside the Heritage 1.0 claims by assumption OP1 (end of file).
-/

namespace HeritageFormalSecurity.ApprovedArchitecture

structure Cap where
  hCopy : Bool
  hHost : Bool
  legacyRows : Bool
  kDump : Bool
  kSql : Bool
  kSecrets : Bool
  kRuntime : Bool
  authTable : Bool
  authPlain : Bool
  aMature : Bool
  guess : Bool
  opStore : Bool
  deriving DecidableEq, Repr

/-- The operator's workstation expands to H rows and full access to K. -/
def eff (c : Cap) : Cap :=
  { c with
    hCopy := c.hCopy || c.opStore
    hHost := c.hHost || c.opStore
    kSql := c.kSql || c.opStore
    kSecrets := c.kSecrets || c.opStore
    kRuntime := c.kRuntime || c.opStore }

/-- `F_g` in clear under Z-edge: SQL together with the edge function secrets, or the
KA runtime. A raw copy of K gives ciphertext only. `kh`: a copy of the Z-edge
key is kept on the H server (an open fact); then the H host plus any
copy of K storage also gives it. -/
def factor (kh : Bool) (c : Cap) : Bool :=
  (c.kSql && c.kSecrets) || c.kRuntime || (kh && c.hHost && (c.kDump || c.kSql))

/-- Under derived sign-in the sign-in value is not the password: `authPlain` and
`authTable` only help guessing, which `guess` already stands for. -/
def password (c : Cap) : Bool := c.guess

/-- Owner root: H rows, `F_g`, and the password or a mature Share A. -/
def root (kh : Bool) (c : Cap) : Bool :=
  let e := eff c
  e.hCopy && factor kh e && (password e || e.aMature)

/-- Legacy route: a pre-cutover row gives the vault key after its round, or
by offline guessing, with H alone. -/
def legacy (c : Cap) : Bool :=
  let e := eff c
  e.hCopy && e.legacyRows && (e.aMature || e.guess)

def compromise (kh : Bool) (c : Cap) : Bool := root kh c || legacy c

def usesKPlatform (c : Cap) : Bool :=
  c.kDump || c.kSql || c.kSecrets || c.kRuntime || c.authTable || c.authPlain

/-! ## Claims -/

/-- Claim 1, no single provider: with no legacy rows and the operator's
workstation outside the claims, every compromise uses both the provider of H
and the provider of K. -/
theorem no_single_provider (c : Cap) (hl : c.legacyRows = false) (ho : c.opStore = false)
    (kh : Bool) (h : compromise kh c = true) : c.hCopy = true ∧ usesKPlatform c = true := by
  rcases c with ⟨a, hh, lg, d, q, s, r, t, p, m, g, o⟩
  simp only at hl ho
  subst hl; subst ho
  cases a <;> cases q <;> cases r <;> cases d <;> cases kh <;>
    simp_all [compromise, root, legacy, eff, factor, password, usesKPlatform]

/-- Claim 2, database reads and backups: raw copies of K, with all of H, a
mature share and a weak password, give nothing. -/
def dumpsAll : Cap :=
  ⟨true, false, false, true, false, false, false, true, true, true, true, false⟩
theorem k_dumps_give_nothing : compromise false dumpsAll = false := by decide

/-- With a copy of the Z-edge key on the H server, the H host plus a raw copy
of K gives the root: claim 2 then holds only against parties without the H
host. Both providers are still needed. -/
theorem key_on_h_breaks_dump_claim :
    compromise true { dumpsAll with hHost := true } = true := by decide

/-- SQL access to K without the edge function secrets or the runtime gives nothing
either (a leaked database password, SQL injection, a restore). -/
theorem k_sql_only_gives_nothing (c : Cap) (hs : c.kSecrets = false)
    (hr : c.kRuntime = false) (hl : c.legacyRows = false) (ho : c.opStore = false) :
    compromise false c = false := by
  rcases c with ⟨a, hh, lg, d, q, s, r, t, p, m, g, o⟩
  simp_all [compromise, root, legacy, eff, factor]

/-- Claim 3, sign-in: the sign-in provider's records and the value it
receives, with all of H and a raw K copy, give nothing without a guess or a
mature share. -/
def signInAll : Cap :=
  ⟨true, false, false, true, false, false, false, true, true, false, false, false⟩
theorem sign_in_gives_nothing : compromise false signInAll = false := by decide

/-! ## Limits stated with the claims -/

/-- Joint control of both providers: with the KA runtime, H rows and a guess
or a mature share, the root. No veto against the providers of H and K
together is claimed. -/
def joint : Cap :=
  ⟨true, false, false, false, false, false, true, false, false, true, false, false⟩
theorem joint_control_reaches_root : compromise false joint = true := by decide

/-- Implementation phase (before Heritage 1.0 operation): the operator's workstation
reaches the root of every owner whose share is mature. Outside the Heritage 1.0
claims by assumption OP1. -/
def workstation : Cap :=
  ⟨false, false, false, false, false, false, false, false, false, true, false, true⟩
theorem workstation_declared : compromise false workstation = true := by decide

/-! ## The open hole: legacy rows -/

/-- One legacy row at H, after its round: H alone, without the provider of K. -/
def legacyHPlatform : Cap :=
  ⟨true, false, true, false, false, false, false, false, false, true, false, false⟩
theorem legacy_h_platform_alone :
    compromise false legacyHPlatform = true ∧ usesKPlatform legacyHPlatform = false := by decide

/-- Claim 1 holds exactly when legacy rows cannot exist: for every value of
the flag, "no single provider" holds iff the flag is false. -/
theorem no_single_provider_iff_no_legacy (kh lg : Bool) :
    (∀ c : Cap, c.legacyRows = lg → c.opStore = false → compromise kh c = true →
        c.hCopy = true ∧ usesKPlatform c = true) ↔ lg = false := by
  constructor
  · intro h
    cases lg
    · rfl
    · have hc : compromise kh legacyHPlatform = true := by cases kh <;> decide
      have := h legacyHPlatform rfl rfl hc
      simp [legacyHPlatform, usesKPlatform] at this
  · intro hl c hc ho h
    exact no_single_provider c (hc.trans hl) ho kh h

/-! ## Heritage 1.0 operation: declared assumptions

The claims are stated for Heritage 1.0 in operation. External parties (the
provider of H, the provider of K, the operator's workstation) enter as assumptions:
- OP1: outside a specific intervention, no party outside the platform holds
  credentials to both H and K (`opStore = false`). During an intervention the
  workstation result above applies for its duration.
- OP2: the service keys kept on the H server give no runtime, deployment or
  edge-function-secret access to K (`hk = false` below). Which keys stay there is an
  open fact.
-/

/-- `hk`: the H server holds a credential that runs or deploys code in the
KA. Then the H host counts as KA runtime. -/
def withServerKeys (hk : Bool) (c : Cap) : Cap :=
  if hk && c.hHost then { c with kRuntime := true } else c

/-- Without such a credential nothing changes. -/
theorem no_server_keys_neutral (c : Cap) : withServerKeys false c = c := by
  simp [withServerKeys]

/-- With it, the H server alone (its rows, its host, a mature share) reaches
the root: claim 1 fails. OP2 is therefore necessary. -/
def hServerOnly : Cap :=
  ⟨true, true, false, false, false, false, false, false, false, true, false, false⟩
theorem server_k_runtime_key_breaks_claim1 :
    compromise false (withServerKeys true hServerOnly) = true ∧
      usesKPlatform hServerOnly = false := by decide

/-- Under OP1 and OP2 the three claims are those proved above: claim 1 with
`opStore = false` and no legacy rows (`no_single_provider`), claims 2 and 3
with no key copy on H (`k_dumps_give_nothing`, `sign_in_gives_nothing`). -/
theorem architecture_claim1 (c : Cap) (hl : c.legacyRows = false) (ho : c.opStore = false)
    (h : compromise false (withServerKeys false c) = true) :
    c.hCopy = true ∧ usesKPlatform c = true := by
  rw [no_server_keys_neutral] at h
  exact no_single_provider c hl ho false h

end HeritageFormalSecurity.ApprovedArchitecture
