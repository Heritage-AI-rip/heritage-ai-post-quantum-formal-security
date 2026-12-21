/-!
# Decrypting access at the Key Authority, by provider (option Z variants)

Abstract model of the candidate design (CAND). It refines
`CompromiseCapabilities`: the single capability `kDecrypt` is split by how it is held,
and each capability is attributed to the provider that holds it.

Capabilities:
- `hCopy`: rows of H (at the hosting provider of H): `Env_g`, the time-locked
  Share A, and the owner and device identifiers a factor lease needs.
- `kSql`: SQL at K as the KA's edge function role or as the database owner. At CAND
  the private functions return `F_g` in clear to the edge role and check
  neither the device signature nor the step-up (the edge function does that).
- `kSecrets`: the KA project's edge function secrets (readable by project
  Owner, Administrator and Developer).
- `kRuntime`: code running in the KA edge function. It holds the secrets and
  the injected database URL, so it subsumes `kSql` and `kSecrets`.
- `authPlain`: the plaintext password at sign-in (App auth runtime).
- `wKey`: the key material of an external wrapping service W (options Z-ext
  and Z-bound only).
- `deviceSig`: a signature by an active device key of the owner.
- `ownerSilent`: the owner does not cancel within W's own waiting window
  after W's own notice (dead, or unreachable). Not a capability of the
  adversary: the condition under which the service is meant to release.
- `aMature`: the drand round of some retained Share A has passed (public).
- `guess`: the adversary's dictionary contains the password.

Providers: the hosting provider of H (`hCopy`), the provider of K (`kSql`,
`kSecrets`, `kRuntime`, `authPlain`: the KA project and the App auth project
are both at this provider), W (`wKey`). The owner's device and the owner are
not providers.
-/

namespace HeritageFormalSecurity.DecryptionCapabilities

structure Cap where
  hCopy : Bool
  kSql : Bool
  kSecrets : Bool
  kRuntime : Bool
  authPlain : Bool
  wKey : Bool
  deviceSig : Bool
  ownerSilent : Bool
  aMature : Bool
  guess : Bool
  deriving DecidableEq, Repr

/-- Designs for the storage of `F_g` and Share B at K.
- `cand`: the vault of the provider of K only (today).
- `zEdge`: also wrapped with a Heritage key held as a KA edge function secret
  (option Z).
- `zExt`: also wrapped with a key held by an external service W; the KA edge
  function calls W with a credential held as an edge function secret.
- `zBound`: as `zExt`, but W itself checks an active device signature on the
  request, or runs its own waiting window and owner notice (Level 2, grant). -/
inductive Design
  | cand
  | zEdge
  | zExt
  | zBound
  deriving DecidableEq, Repr

/-- The adversary obtains `F_g` (or Share B) in clear. -/
def readsFactor : Design → Cap → Bool
  | .cand, c => c.kSql || c.kRuntime
  | .zEdge, c => (c.kSql && c.kSecrets) || c.kRuntime
  | .zExt, c => (c.kSql && c.wKey) || (c.kSql && c.kSecrets) || c.kRuntime
  | .zBound, c =>
      (c.kSql && c.wKey) ||
        (((c.kSql && c.kSecrets) || c.kRuntime) && (c.deviceSig || c.ownerSilent))

/-- `derivedAuth`: the derived sign-in option. -/
def knowsPassword (derivedAuth : Bool) (c : Cap) : Bool :=
  (c.authPlain && !derivedAuth) || c.guess

/-- Owner root: H rows, `F_g`, and either the password or a mature Share A. -/
def root (ds : Design) (derivedAuth : Bool) (c : Cap) : Bool :=
  c.hCopy && readsFactor ds c && (knowsPassword derivedAuth c || c.aMature)

def usesHPlatform (c : Cap) : Bool := c.hCopy
def usesKPlatform (c : Cap) : Bool := c.kSql || c.kSecrets || c.kRuntime || c.authPlain
def usesW (c : Cap) : Bool := c.wKey

/-- Number of infrastructure providers a capability set draws on. -/
def providers (c : Cap) : Nat :=
  (if usesHPlatform c then 1 else 0) + (if usesKPlatform c then 1 else 0) +
    (if usesW c then 1 else 0)

/-! ## Every design: no single provider reaches the root -/

theorem factor_needs_k_platform (ds : Design) (c : Cap) (h : readsFactor ds c = true) :
    usesKPlatform c = true := by
  rcases c with ⟨a, b, s, r, p, w, dv, o, m, g⟩
  cases ds <;> cases b <;> cases r <;> simp_all [readsFactor, usesKPlatform]

theorem root_needs_h_and_k_platform (ds : Design) (d : Bool) (c : Cap)
    (h : root ds d c = true) : c.hCopy = true ∧ usesKPlatform c = true := by
  have hh : c.hCopy = true ∧ readsFactor ds c = true := by
    unfold root at h; simp_all
  exact ⟨hh.1, factor_needs_k_platform ds c hh.2⟩

/-- Under the provider attribution above, every route to the root needs both
the provider of H and the provider of K. -/
theorem no_single_provider (ds : Design) (d : Bool) (c : Cap)
    (h : root ds d c = true) : 2 ≤ providers c := by
  have ⟨hH, hS⟩ := root_needs_h_and_k_platform ds d c h
  simp [providers, usesHPlatform, hH, hS]

/-! ## CAND -/

-- fields: hCopy kSql kSecrets kRuntime authPlain wKey deviceSig ownerSilent aMature guess

/-- The edge role credential alone at K, plus H rows and a guessable password:
the root. No device, no step-up. -/
def edgeCredGuess : Cap := ⟨true, true, false, false, false, false, false, false, false, true⟩
theorem cand_edge_credential : root .cand true edgeCredGuess = true := by decide

/-- The same with a mature Share A and no guess. -/
def edgeCredMature : Cap := ⟨true, true, false, false, false, false, false, false, true, false⟩
theorem cand_edge_credential_mature : root .cand true edgeCredMature = true := by decide

/-- The provider of K as a whole (KA runtime and App auth) plus H rows, no guess, no
mature share: the root, unless the derived sign-in option. -/
def kPlatformAll : Cap := ⟨true, true, true, true, true, false, false, false, false, false⟩
theorem cand_k_platform_with_h : root .cand false kPlatformAll = true := by decide
theorem cand_k_platform_with_h_split_derivation : root .cand true kPlatformAll = false := by decide

/-! ## Z-edge: closes SQL-only access, not the provider of K -/

/-- Without the edge function secrets or the runtime, SQL access at K gives nothing. -/
theorem zEdge_closes_sql_only (d : Bool) (c : Cap)
    (hs : c.kSecrets = false) (hr : c.kRuntime = false) :
    root .zEdge d c = false := by
  cases c; simp_all [root, readsFactor]

theorem zEdge_closes_edge_credential : root .zEdge true edgeCredGuess = false := by decide

/-- Z-edge never gives more than CAND. -/
theorem zEdge_le_cand (c : Cap) (h : readsFactor .zEdge c = true) :
    readsFactor .cand c = true := by
  rcases c with ⟨a, b, s, r, p, w, dv, o, m, g⟩
  cases b <;> cases r <;> simp_all [readsFactor]

/-- A project member who can read the edge function secrets and use SQL, plus H rows
and a guess, still reaches the root: the providers of K and of H suffice. -/
def memberGuess : Cap := ⟨true, true, true, false, false, false, false, false, false, true⟩
theorem zEdge_member_suffices : root .zEdge true memberGuess = true := by decide

/-! ## Z-ext: a key at W does not help while the KA can call W freely -/

/-- Without W's key material, Z-ext is Z-edge. -/
theorem zExt_eq_zEdge_without_w (c : Cap) (hw : c.wKey = false) :
    readsFactor .zExt c = readsFactor .zEdge c := by
  cases c; simp_all [readsFactor]

theorem zExt_member_suffices : root .zExt true memberGuess = true := by decide

/-! ## Z-bound: the providers of H and of K are not enough while the owner answers -/

/-- With no W key material, no owner device signature, and an owner who
answers W's notice, no capability at the providers of H and of K reaches the root,
whatever the password policy, the guess or the time-lock. -/
theorem zBound_h_and_k_platform_insufficient (d : Bool) (c : Cap)
    (hw : c.wKey = false) (hd : c.deviceSig = false) (ho : c.ownerSilent = false) :
    root .zBound d c = false := by
  cases c; simp_all [root, readsFactor]

/-- Every route under Z-bound uses W's key material (a third provider), the
owner's device, or the owner's silence through W's window. -/
theorem zBound_routes (d : Bool) (c : Cap) (h : root .zBound d c = true) :
    c.wKey = true ∨ c.deviceSig = true ∨ c.ownerSilent = true := by
  cases c with
  | mk a b s r p w dv o m g =>
    cases w <;> cases dv <;> cases o <;> simp_all [root, readsFactor]

theorem zBound_three_providers_or_owner (d : Bool) (c : Cap)
    (h : root .zBound d c = true) :
    3 ≤ providers c ∨ c.deviceSig = true ∨ c.ownerSilent = true := by
  have ⟨hH, hS⟩ := root_needs_h_and_k_platform .zBound d c h
  rcases zBound_routes d c h with hw | hd | ho
  · left; simp [providers, usesHPlatform, usesW, hH, hS, hw]
  · right; left; exact hd
  · right; right; exact ho

/-- The limit: an owner who stays silent through W's window, with the KA
runtime and H rows, gives the root. This is the release rule the service
applies to every silent owner; W's notice must not depend on H or on the
provider of K. -/
def kPlatformSilent : Cap := ⟨true, false, false, true, false, false, false, true, false, true⟩
theorem zBound_silent_owner : root .zBound true kPlatformSilent = true := by decide

/-- Z-bound never gives more than Z-ext, and Z-ext never more than CAND. -/
theorem zBound_le_zExt (c : Cap) (h : readsFactor .zBound c = true) :
    readsFactor .zExt c = true := by
  cases c with
  | mk a b s r p w dv o m g =>
    cases a <;> cases b <;> cases s <;> cases r <;> cases w <;> simp_all [readsFactor]

theorem zExt_le_cand (c : Cap) (h : readsFactor .zExt c = true) :
    readsFactor .cand c = true := by
  cases c with
  | mk a b s r p w dv o m g =>
    cases b <;> cases r <;> simp_all [readsFactor]

end HeritageFormalSecurity.DecryptionCapabilities
