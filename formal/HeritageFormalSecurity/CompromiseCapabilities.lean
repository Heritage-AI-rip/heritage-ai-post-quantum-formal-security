/-!
# Who reaches the owner root, by capability

Abstract model of the candidate design (CAND).

Capabilities, not domains:
- `hCopy`: rows of H (H's database at its hosting provider), live or from any retained backup:
  the owner envelope `Env_g` and the time-locked Share A of every generation.
- `kDump`: a raw copy of K's database (dump, backup file, replication stream).
  At CAND `F_g` and beneficiary Share B are in the vault of the provider of K,
  so a raw copy holds only their ciphertext.
- `kDecrypt`: a way to read vault plaintext at K: privileged live SQL, the
  provider's management API (root key, restore to a new project, branching),
  an in-project restore, or the platform operator.
- `authHash`: a copy of the sign-in table at the auth provider (bcrypt hash of
  the same password).
- `authPlain`: the plaintext password at sign-in (provider runtime or operator).
- `aMature`: the drand round of some retained Share A ciphertext has passed.
- `guess`: the adversary's dictionary contains the password.
-/

namespace HeritageFormalSecurity.CompromiseCapabilities

structure Cap where
  hCopy : Bool
  kDump : Bool
  kDecrypt : Bool
  authHash : Bool
  authPlain : Bool
  aMature : Bool
  guess : Bool
  deriving DecidableEq, Repr

/-- `vaultAtK`: K wraps `F_g` and Share B under a key outside its database and
dumps (true at CAND). If false, a raw K copy reads them. -/
def readsFactor (vaultAtK : Bool) (c : Cap) : Bool :=
  c.kDecrypt || (!vaultAtK && c.kDump)

/-- `derivedAuth`: the derived sign-in option, the provider receives a value derived from
the password by Argon2id, never the password. -/
def knowsPassword (derivedAuth : Bool) (c : Cap) : Bool :=
  (c.authPlain && !derivedAuth) || c.guess

/-- Password route: `Env_g` (H) plus `F_g` plus the password. -/
def passwordRoute (vaultAtK derivedAuth : Bool) (c : Cap) : Bool :=
  c.hCopy && readsFactor vaultAtK c && knowsPassword derivedAuth c

/-- Level 2 route: mature Share A (H) plus Share B, derived from `F_g` (K). -/
def shareRoute (vaultAtK : Bool) (c : Cap) : Bool :=
  c.hCopy && readsFactor vaultAtK c && c.aMature

def root (vaultAtK derivedAuth : Bool) (c : Cap) : Bool :=
  passwordRoute vaultAtK derivedAuth c || shareRoute vaultAtK c

/-- Raw copies of both databases, mature share, guessable password. -/
-- fields: hCopy kDump kDecrypt authHash authPlain aMature guess
def dumps : Cap := ⟨true, true, false, true, false, true, true⟩

/-- At CAND (vault at K) raw copies of H, K and the auth table give nothing,
even with a mature share and a weak password. -/
theorem cand_dumps_give_nothing : root true false dumps = false := by decide

/-- Without the vault wrapping, the same copies give the root (the coalition
of copies of H and K storage). -/
theorem plaintext_k_dumps_give_root : root false false dumps = true := by decide

/-- A decrypting capability at K plus H rows: the root once the share matures
or the password falls, whatever the time-lock delay. -/
def kAdmin : Cap := ⟨true, true, true, true, false, false, true⟩
theorem k_decrypt_with_h_guess : root true false kAdmin = true := by decide

/-- The provider of auth and K (same platform at CAND) plus H rows: the root
at once, with no guess and no mature share. -/
def platform : Cap := ⟨true, true, true, true, true, false, false⟩
theorem platform_with_h_no_guess : root true false platform = true := by decide

/-- The derived sign-in option removes that: the platform must then guess. -/
theorem platform_with_h_derived_auth : root true true platform = false := by decide

/-- Every route needs H rows: no capability at K or at the auth provider alone
reaches the root. -/
theorem every_route_needs_h (v d : Bool) (c : Cap) (h : root v d c = true) :
    c.hCopy = true := by
  unfold root passwordRoute shareRoute at h
  cases hc : c.hCopy <;> simp_all

/-- Every route needs `F_g` from K: decrypting access, or a raw copy only if
K stores it in clear. -/
theorem every_route_needs_factor (v d : Bool) (c : Cap) (h : root v d c = true) :
    readsFactor v c = true := by
  unfold root passwordRoute shareRoute at h
  cases hf : readsFactor v c <;> simp_all

/-- The bcrypt hash alone never reaches the root; it only makes `guess` cheaper
(cost not modelled). -/
theorem auth_hash_alone (v d : Bool) :
    root v d ⟨false, false, false, true, false, true, true⟩ = false := by
  cases v <;> cases d <;> decide

end HeritageFormalSecurity.CompromiseCapabilities
