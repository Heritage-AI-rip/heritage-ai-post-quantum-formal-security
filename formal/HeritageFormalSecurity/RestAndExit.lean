/-!
# Conditions 1 (at rest) and 2 (single exit at K), from the primitives

Abstract model of the stored forms and suites of the cryptographic inventory,
with the hybrid suite only.

Symbolic model. Each stored or transmitted form is a rule: whoever knows its
premises learns its conclusion. The primitives are ideal:
- AEAD (XChaCha20-Poly1305, AES-256-GCM): the key gives the plaintext, and
  nothing else does;
- HKDF-SHA256: the inputs give the output, and the output gives no input;
- Argon2id: the password gives `R`; the password is known when guessed;
- XOR split: both shares give the secret, one share gives nothing;
- tlock (drand quicknet): opens after its round, or at once under Q;
- hybrid seal (P-256 + ML-KEM-1024): opens with the ML-KEM private key and
  the P-256 private key; under Q the P-256 half is broken, so the ML-KEM key
  alone suffices; ML-KEM-1024 is not broken.

The adversary holds CopyH (every byte H stores), observes the network, and
may hold a copy of K's database without `S_K` (the storage key outside K's
database). Classical private
keys of honest parties are not known; under Q their P-256 halves are.
-/

namespace HeritageFormalSecurity.RestAndExit

set_option maxRecDepth 200000

inductive Atom
  | kOwner | kBen | kPack            -- targets
  | fg | shareB2 | shareBBen | storageKey -- held at K
  | envelopeKey | escrowKey              -- derived
  | pw | r | v                       -- password chain (owner device)
  | shareA2 | shareABen              -- time-locked shares
  | devKem | devEcdh                 -- owner device recipient keys
  | brKem | brEcdh                   -- beneficiary claim view recipient keys
  | advKem | advEcdh                 -- the adversary's own keys
  deriving DecidableEq, Repr

open Atom

/-- The case. -/
structure Case where
  q : Bool          -- a quantum computer
  round : Bool      -- the Share A rounds have passed
  guess : Bool      -- the password is in the adversary's dictionary
  copyK : Bool      -- a copy of K's database
  wrapLeak : Bool   -- `S_K` known (not part of a database copy)
  advBound : Bool   -- K bound the adversary's key as a recipient (the gate failed: condition 3)
  h7s1 : Bool       -- a classical-only seal still in use (refused in Heritage 1.0)
  deriving DecidableEq, Repr

structure Rule where
  prem : List Atom
  concl : Atom
  on : Case → Bool

/-- Stored forms at H, forms at K, and forms on the network. -/
def rules : List Rule := [
  -- at H: owner envelope, XChaCha20-Poly1305 under envelopeKey
  ⟨[envelopeKey], kOwner, fun _ => true⟩,
  -- owner wrap key = HKDF(V, salt F_g)
  ⟨[v, fg], envelopeKey, fun _ => true⟩,
  -- password chain
  ⟨[pw], r, fun _ => true⟩,
  ⟨[r], v, fun _ => true⟩,
  -- Level 2: Share B = HKDF(F_g); Share A time-locked at H
  ⟨[fg], shareB2, fun _ => true⟩,
  ⟨[], shareA2, fun c => c.q || c.round⟩,
  ⟨[shareA2, shareB2], kOwner, fun _ => true⟩,
  -- beneficiary: Share A time-locked at H, Share B at K
  ⟨[], shareABen, fun c => c.q || c.round⟩,
  ⟨[shareABen, shareBBen], kBen, fun _ => true⟩,
  -- packages at H: owner escrow under HKDF(K_owner); beneficiary wrap
  ⟨[kOwner], escrowKey, fun _ => true⟩,
  ⟨[escrowKey], kPack, fun _ => true⟩,
  ⟨[kBen], kPack, fun _ => true⟩,
  -- at K: F_g and Share B wrapped by S_K (storage key outside K's database)
  ⟨[storageKey], fg, fun c => c.copyK⟩,
  ⟨[storageKey], shareBBen, fun c => c.copyK⟩,
  ⟨[], storageKey, fun c => c.wrapLeak⟩,
  -- network: hybrid seals to the bound recipient
  ⟨[devKem, devEcdh], fg, fun _ => true⟩,
  ⟨[devKem], fg, fun c => c.q⟩,
  ⟨[devKem, devEcdh], shareB2, fun _ => true⟩,
  ⟨[devKem], shareB2, fun c => c.q⟩,
  ⟨[brKem, brEcdh], kBen, fun _ => true⟩,
  ⟨[brKem], kBen, fun c => c.q⟩,
  -- classical-only seal, if one existed (h7s1)
  ⟨[devEcdh], fg, fun c => c.h7s1⟩,
  ⟨[brEcdh], kBen, fun c => c.h7s1⟩,
  -- seals to a recipient the adversary had bound
  ⟨[advKem, advEcdh], fg, fun c => c.advBound⟩,
  ⟨[advKem, advEcdh], shareBBen, fun c => c.advBound⟩
]

/-- What the adversary starts with. Under Q, the P-256 private keys of honest
recipients are recovered from their public keys. -/
def initial (c : Case) (extra : List Atom) : List Atom :=
  [advKem, advEcdh] ++ (if c.guess then [pw] else []) ++
    (if c.q then [devEcdh, brEcdh] else []) ++ extra

def step (c : Case) (k : List Atom) : List Atom :=
  rules.foldl (fun acc ru =>
    if ru.on c && ru.prem.all (fun a => decide (a ∈ acc)) && !(decide (ru.concl ∈ acc))
    then ru.concl :: acc else acc) k

def closure (c : Case) (extra : List Atom) : List Atom :=
  (List.range 12).foldl (fun k _ => step c k) (initial c extra)

/-- The iteration has reached a fixed point: one more step adds nothing. Every
result below checks it, so a bounded iteration never hides a derivation. -/
def saturated (c : Case) (extra : List Atom) : Bool :=
  (step c (closure c extra)).length == (closure c extra).length

def knows (c : Case) (extra : List Atom) (a : Atom) : Bool :=
  saturated c extra && decide (a ∈ closure c extra)

def knowsNot (c : Case) (extra : List Atom) (a : Atom) : Bool :=
  saturated c extra && !(decide (a ∈ closure c extra))

def targets : List Atom := [kOwner, kBen, kPack, fg, shareBBen, shareB2]

def safe (c : Case) (extra : List Atom) : Bool := targets.all (fun a => knowsNot c extra a)

/-- The Heritage 1.0 cases for conditions 1 and 2: the gate holds (no adversary
recipient), no classical-only seal, `S_K` not leaked. -/
def baseline (q round guess copyK : Bool) : Case := ⟨q, round, guess, copyK, false, false, false⟩

/-! ## Condition 1 and 2 together: CopyH, the network, K's database, Q -/

/-- With CopyH, the network, a copy of K's database without `S_K`, the
password guessed, every round passed and a quantum computer, the adversary
learns no target and neither `F_g` nor a Share B. -/
theorem rest_and_exit (q round guess copyK : Bool) :
    safe (baseline q round guess copyK) [] = true := by
  cases q <;> cases round <;> cases guess <;> cases copyK <;> decide

/-! ## Condition 1: what each target needs -/

/-- `F_g` with V gives the owner root. -/
theorem owner_root_fg_v : knows (baseline false false false false) [fg, v] kOwner = true := by decide

/-- `F_g` with an open Level 2 Share A gives the owner root without the
password (Level 2 recovery path). -/
theorem owner_root_fg_shareA : knows (baseline false true false false) [fg] kOwner = true := by decide

/-- `F_g` alone, before the round and without the password, does not. -/
theorem fg_alone : knowsNot (baseline false false false false) [fg] kOwner = true := by decide

/-- V or the password alone, with every round passed and Q, does not. -/
theorem password_alone : knowsNot (baseline true true true false) [] kOwner = true := by decide

/-- The beneficiary Share B with an open Share A gives the beneficiary key
and the packages; before the round, classically, it does not. -/
theorem share_b_ben :
    knows (baseline false true false false) [shareBBen] kPack = true ∧
      knowsNot (baseline false false false false) [shareBBen] kBen = true := by decide

/-- The beneficiary key gives the packages and nothing of the owner. -/
theorem ben_key_scope :
    knows (baseline true true true false) [kBen] kPack = true ∧
      knowsNot (baseline true true true false) [kBen] kOwner = true := by decide

/-! ## Condition 2: the single exit, and why the suite matters -/

/-- The storage key outside K's database: K's database without `S_K` gives nothing; with `S_K` it
gives `F_g`, and then the owner root with the password. -/
theorem storage_key_needed :
    knowsNot (baseline false false true true) [] kOwner = true ∧
      knows ⟨false, false, true, true, true, false, false⟩ [] kOwner = true := by decide

/-- A classical-only seal (h7s1) is harvested under Q: `F_g` from the network,
then the owner root with an open Share A. This is why Heritage 1.0 accepts the hybrid
suite only (hybrid sealing to the device, hybrid-only grants, parameter sets). -/
theorem classical_suite_harvest :
    knows ⟨true, false, false, false, false, false, true⟩ [] kOwner = true ∧
      knowsNot ⟨true, false, false, false, false, false, false⟩ [] kOwner = true := by decide

/-- If the gate binds the adversary's key (condition 3 fails), the exit gives
`F_g` and Share B, and with Q or a passed round, the owner root and the
beneficiary assets. Condition 2 is only as strong as the gate. -/
theorem exit_needs_gate :
    knows ⟨true, false, false, false, false, true, false⟩ [] kOwner = true ∧
      knows ⟨true, false, false, false, false, true, false⟩ [] kPack = true := by decide

end HeritageFormalSecurity.RestAndExit
