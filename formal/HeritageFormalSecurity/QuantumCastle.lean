/-!
# The castle under a quantum adversary: which barriers fall, which stand, what is still needed

Abstract model of the Heritage 1.0 state: the cryptographic inventory (23
artefacts, positions on the hybrid suite, the time-lock and signatures) and
the KA grant handler of the deployed design:
the claimant supplies Share A, the KA recombines it with Share B and seals
the beneficiary key to the browser key named by the live-authority readback
from H, when that readback reports that the transfer is verified.

`q`: a cryptographically relevant quantum computer at the time of the attack.
It breaks P-256, X25519, Ed25519, ES256, BLS12-381 (the drand quicknet
time-lock) and WebPKI certificates. It does not break ML-KEM-1024,
ML-DSA-87, XChaCha20-Poly1305, AES-256-GCM, HKDF-SHA256 or Argon2id beyond a
square-root speedup on search, which the model ignores.

Barriers in Heritage 1.0:
- envelope at H: symmetric (Argon2id, HKDF, XChaCha20-Poly1305). Stands.
- `F_g` and Share B at rest at K: the provider's vault plus `S_K` (Z-edge). Stand.
- factor, Share B and grants in transit: P-256 + ML-KEM-1024. Stand.
- KA receipts: ES256 + ML-DSA-87. Stand.
- time-lock of every Share A: drand quicknet. Falls.
- device proofs and enrolment tickets: Ed25519. Fall (option `pq2` keeps them).
- sign-in token and its step-up claims: ES256 from the provider. Fall.
- live-authority readback to the KA: ES256. Falls to a party with path
  control (option `pq1` keeps it). A party in control of H signs it anyway.

The owner's own path (an enrolled device with its session) is excluded from
every result: `device = false`.
-/

namespace HeritageFormalSecurity.QuantumCastle

structure Adv where
  q : Bool
  /-- Control of the H server (its key for readbacks, its rows). -/
  hHost : Bool
  /-- A copy of H rows or backups. -/
  hCopy : Bool
  /-- The K side, at the provider of K: the KA runtime, or SQL with the edge
  function secrets. -/
  kAll : Bool
  /-- Path control between the KA and H's live-authority endpoint. -/
  net : Bool
  /-- The owner's password is in the adversary's dictionary. -/
  guess : Bool
  /-- The beneficiary Share A round has passed: the owner has been silent for
  the check-in interval since the last reseal. -/
  benMature : Bool
  /-- The owner's Level 2 Share A round has passed (it is not renewed). -/
  ownMature : Bool
  deriving DecidableEq, Repr

/-- `pq1`: readbacks signed ES256 + ML-DSA-87 (hybrid callbacks).
`pq2`: device keys Ed25519 + ML-DSA-87 (hybrid device keys). -/
structure Opt where
  pq1 : Bool
  pq2 : Bool
  deriving DecidableEq, Repr

def rows (a : Adv) : Bool := a.hCopy || a.hHost

/-- The KA accepts a live-authority readback chosen by the adversary. -/
def readback (o : Opt) (a : Adv) : Bool := a.hHost || (a.net && a.q && !o.pq1)

/-- A device key the adversary holds becomes active at the KA: a forged
enrolment ticket and token, accepted by the live authority. -/
def deviceGate (o : Opt) (a : Adv) : Bool := a.q && !o.pq2 && readback o a

/-- `F_g` in the adversary's hands. -/
def factor (o : Opt) (a : Adv) : Bool := a.kAll || deviceGate o a

/-- Owner root: H rows, `F_g`, and the password or an opened Share A
(Share A XOR Share B, with Share B derived from `F_g`). -/
def ownerRoot (o : Opt) (a : Adv) : Bool :=
  rows a && factor o a && (a.guess || a.q || a.ownMature)

/-- Beneficiary assets before release: pack wraps and an opened Share A from
H rows, and Share B, read at K or released by the KA on an accepted readback. -/
def benAssets (o : Opt) (a : Adv) : Bool :=
  rows a && (a.q || a.benMature) && (a.kAll || readback o a)

def asset (o : Opt) (a : Adv) : Bool := ownerRoot o a || benAssets o a

/-! ## Without a quantum computer -/

/-- Owner root, classical: H rows and the K side. -/
theorem classical_owner (o : Opt) (a : Adv) (hq : a.q = false) :
    ownerRoot o a = (rows a && a.kAll && (a.guess || a.ownMature)) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  subst hq
  cases hh <;> cases hc <;> cases k <;> cases g <;> cases om <;> rfl

/-- Beneficiary assets, classical: only after the beneficiary Share A has
matured, then H rows with the K side, or the H host alone. The H host
alone is the release rule bounded by the time-lock: it can act once the owner
has been silent for the check-in interval, ahead of the ladder. -/
theorem classical_beneficiary (o : Opt) (a : Adv) (hq : a.q = false) :
    benAssets o a = (rows a && a.benMature && (a.kAll || a.hHost)) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  subst hq
  cases hh <;> cases hc <;> cases k <;> cases bm <;> cases n <;> rfl

/-! ## Under a quantum adversary -/

/-- Harvest now, decrypt later: recorded traffic and a quantum computer give
nothing. Everything at rest is symmetric, everything in transit to a key
holder is hybrid with ML-KEM-1024, and the Share A copies at H mature at
their round anyway. -/
theorem harvest_gives_nothing (o : Opt) (g bm om : Bool) :
    asset o ⟨true, false, false, false, false, g, bm, om⟩ = false := by
  cases o; rfl

/-- A quantum outsider with path control and no provider: nothing. -/
theorem q_outsider (o : Opt) (g bm om : Bool) :
    asset o ⟨true, false, false, false, true, g, bm, om⟩ = false := by
  cases o; rfl

/-- A quantum adversary holding all of the K side, without H: nothing. -/
theorem q_k_platform_alone (o : Opt) (n g bm om : Bool) :
    asset o ⟨true, false, false, true, n, g, bm, om⟩ = false := by
  cases o; rfl

/-- What a quantum adversary still needs, for every option. Beneficiary
assets: H rows, and the K side, or the H host, or path control while
readbacks are classical. -/
theorem q_beneficiary_needs (o : Opt) (a : Adv) (hq : a.q = true) :
    benAssets o a = (rows a && (a.kAll || a.hHost || (a.net && !o.pq1))) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  rcases o with ⟨p1, p2⟩
  subst hq
  cases hh <;> cases hc <;> cases k <;> cases n <;> cases p1 <;> rfl

/-- Owner root: H rows, and the K side, or (while device keys are
classical) the H host or path control while readbacks are classical. -/
theorem q_owner_needs (o : Opt) (a : Adv) (hq : a.q = true) :
    ownerRoot o a =
      (rows a && (a.kAll || (!o.pq2 && (a.hHost || (a.net && !o.pq1))))) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  rcases o with ⟨p1, p2⟩
  subst hq
  cases hh <;> cases hc <;> cases k <;> cases n <;> cases p1 <;> cases p2 <;> cases g <;> rfl

/-- The H host alone under Q reaches beneficiary assets before release,
whatever the options: the time-lock was the KA's time condition, and the
live state comes from H. -/
theorem q_h_host_beneficiary (o : Opt) (g bm om : Bool) :
    benAssets o ⟨true, true, false, false, false, g, bm, om⟩ = true := by
  cases o; rfl

/-- The H host alone under Q reaches owner roots while device keys are
classical; with hybrid device keys it does not. -/
theorem q_h_host_owner (p1 g bm om : Bool) :
    ownerRoot ⟨p1, false⟩ ⟨true, true, false, false, false, g, bm, om⟩ = true ∧
      ownerRoot ⟨p1, true⟩ ⟨true, true, false, false, false, g, bm, om⟩ = false := by
  cases p1 <;> cases g <;> exact ⟨rfl, rfl⟩

/-- A copy of H rows with path control under Q reaches beneficiary assets
while readbacks are classical; hybrid callbacks remove it. -/
theorem q_copy_net (p2 g bm om : Bool) :
    benAssets ⟨false, p2⟩ ⟨true, false, true, false, true, g, bm, om⟩ = true ∧
      benAssets ⟨true, p2⟩ ⟨true, false, true, false, true, g, bm, om⟩ = false := by
  cases p2 <;> exact ⟨rfl, rfl⟩

/-- With hybrid callbacks and hybrid device keys, a quantum adversary needs H
rows, and the K side for owner roots; for beneficiary assets the K side or the
H host. -/
theorem q_with_both (a : Adv) (hq : a.q = true) :
    ownerRoot ⟨true, true⟩ a = (rows a && a.kAll) ∧
      benAssets ⟨true, true⟩ a = (rows a && (a.kAll || a.hHost)) := by
  rcases a with ⟨q, hh, hc, k, n, g, bm, om⟩
  subst hq
  cases hh <;> cases hc <;> cases k <;> cases n <;> cases g <;> exact ⟨rfl, rfl⟩

end HeritageFormalSecurity.QuantumCastle
