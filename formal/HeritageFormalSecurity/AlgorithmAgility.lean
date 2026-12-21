import HeritageFormalSecurity.Baseline
import HeritageFormalSecurity.ReleaseGate
import HeritageFormalSecurity.ReplayFresh

/-!
# Algorithm agility: which contract of which primitive each Heritage 1.0 result uses

Abstract model. Aim: measure how much of the protection comes from the
structure and how much from the algorithms chosen.

The Heritage 1.0 models use one flag `q` that drops a fixed set of classical
assumptions together. Here each primitive is a slot with a contract, and a
scenario is a break set: the slots whose contract fails. Slots:
- `kemC`, `kemPQ`: the two halves of the hybrid KEM (P-256 ECDH and
  ML-KEM-1024 in Heritage 1.0). Contract: the shared secret of a seal is learnt only
  with the recipient's private key of that half.
- `sigC`, `sigPQ`: the two halves of every hybrid signature (Ed25519 or ES256,
  and ML-DSA-87 in Heritage 1.0). Contract: no signature on a message the key holder did
  not sign.
- `aead`: XChaCha20-Poly1305 and AES-256-GCM. Contract: the ciphertext gives
  the plaintext only with the key.
- `kdf`: HKDF-SHA256, also the KEM combiner. Contract: the output is learnt
  only from all of its secret inputs.
- `pwh`: Argon2id. Contract: a password outside the adversary's dictionary
  stays unknown. A break counts as a guessed password.
- `tlock`: drand quicknet. Contract: a Share A opens only after its round. A
  break opens every Share A at once (a quantum computer, or a threshold of
  drand operators acting together).

Conventions, conservative for the secrecy results:
- a broken slot gives up what it protects, without any key;
- WebPKI certificates and the provider's sign-in token are treated as always
  forgeable, so no result relies on them.

What this module proves, and what it does not:
- Every result is symbolic: "not derivable" means not derivable in this
  model. It is not a statement about the advantage of a computational
  adversary.
- No algorithm is proved to meet its slot's contract. That is an external
  result or an assumption. Splitting `q` into slots is not
  a computational reduction: it states which contracts each result needs, not
  that a given algorithm meets them.
-/

namespace HeritageFormalSecurity.AlgorithmAgility

set_option maxRecDepth 200000

open HeritageFormalSecurity

/-- A break set: the slots whose contract fails in a scenario. -/
structure Breaks where
  kemC : Bool
  kemPQ : Bool
  sigC : Bool
  sigPQ : Bool
  aead : Bool
  kdf : Bool
  pwh : Bool
  tlock : Bool
  deriving DecidableEq, Repr

/-- No contract fails. -/
def intact : Breaks := ⟨false, false, false, false, false, false, false, false⟩

/-- The break set the Heritage 1.0 models call `q`: a quantum computer breaks the
classical KEM half, the classical signature half and the time-lock. -/
def qBreaks (q : Bool) : Breaks := ⟨q, false, q, false, false, false, false, q⟩

/-- Each hybrid pair keeps at least one half. -/
def hybridHolds (b : Breaks) : Bool := !(b.kemC && b.kemPQ) && !(b.sigC && b.sigPQ)

/-- The residual assumptions of the Heritage 1.0 design: each hybrid pair keeps one
half, and the symmetric slots hold. The password hash and the time-lock are
not among them. -/
def residual (b : Breaks) : Bool := hybridHolds b && !b.aead && !b.kdf

/-! ## Signature combiners -/

/-- How a verifier treats a pair of signatures. -/
inductive SigPolicy
  /-- One classical signature (before the hybrid signatures of Heritage 1.0). -/
  | classicalOnly
  /-- Classical required; the post-quantum one checked only if present (KA
  receipts before an ML-DSA key is pinned). -/
  | optional
  /-- Both required, but the post-quantum one is not over the same bytes. -/
  | splitBytes
  /-- Both required over the same bytes (pinned receipts; the hybrid
  signatures of Heritage 1.0). -/
  | both
  deriving DecidableEq, Repr

/-- The message under check. `genuine`: the honest signer signed it, with
both keys. `other`: the honest signer signed some other message, whose
signatures the adversary can copy. -/
structure SigEnv where
  genuine : Bool
  other : Bool
  deriving DecidableEq, Repr

/-- A classical signature over the message verifies. -/
def cOk (b : Breaks) (e : SigEnv) : Bool := e.genuine || b.sigC

/-- A post-quantum signature over the message verifies. -/
def pqOk (b : Breaks) (e : SigEnv) : Bool := e.genuine || b.sigPQ

/-- A post-quantum signature over some bytes verifies, not necessarily the
message: a copied one will do. -/
def pqAny (b : Breaks) (e : SigEnv) : Bool := e.genuine || e.other || b.sigPQ

/-- The verifier accepts. `pq`: the message carries a post-quantum signature;
the adversary chooses it. -/
def accept : SigPolicy → Breaks → SigEnv → Bool → Bool
  | .classicalOnly, b, e, _ => cOk b e
  | .optional, b, e, pq => cOk b e && (!pq || pqOk b e)
  | .splitBytes, b, e, _ => cOk b e && pqAny b e
  | .both, b, e, _ => cOk b e && pqOk b e

/-- The AND combiner: with both signatures required over the same bytes, a
message is accepted exactly when it is genuine or both halves are broken. -/
theorem sig_both_and (b : Breaks) (e : SigEnv) (pq : Bool) :
    accept .both b e pq = (e.genuine || (b.sigC && b.sigPQ)) := by
  rcases b with ⟨_, _, sc, sp, _, _, _, _⟩
  rcases e with ⟨g, o⟩
  cases sc <;> cases sp <;> cases g <;> rfl

/-- No downgrade: whatever the adversary attaches, a message the honest signer
did not sign is refused while one half holds. -/
theorem sig_no_downgrade (b : Breaks) (o pq : Bool) (h : (b.sigC && b.sigPQ) = false) :
    accept .both b ⟨false, o⟩ pq = false := by
  rw [sig_both_and]; simpa using h

/-- Why the pin matters: while the post-quantum signature is optional, the
adversary strips it, and a classical forgery alone is accepted. -/
theorem sig_strip (b : Breaks) (o : Bool) (h : b.sigC = true) :
    accept .optional b ⟨false, o⟩ false = true := by
  simp [accept, cOk, h]

/-- Why both signatures must cover the same bytes: if the post-quantum one may
be over other bytes, a copied genuine one passes, and a classical forgery
alone is accepted. -/
theorem sig_split (b : Breaks) (h : b.sigC = true) :
    accept .splitBytes b ⟨false, true⟩ true = true := by
  simp [accept, cOk, pqAny, h]

/-- A forged message is accepted: the castle's notion of a forgery, from the
verifier above. `hybrid`: both signatures required over the same bytes. -/
def forge (b : Breaks) (hybrid : Bool) : Bool :=
  accept (if hybrid then .both else .classicalOnly) b ⟨false, true⟩ true

theorem forge_eq (b : Breaks) (hybrid : Bool) :
    forge b hybrid = (b.sigC && (!hybrid || b.sigPQ)) := by
  rcases b with ⟨_, _, sc, sp, _, _, _, _⟩
  cases hybrid <;> cases sc <;> cases sp <;> rfl

/-! ## At rest and at the single exit, with the KEM combiner made explicit -/

namespace Rest

/-- The atoms of `RestAndExit`, with the two shared secrets and the combined
sealing key of each seal. -/
inductive Atom
  | kOwner | kBen | kPack
  | fg | shareB2 | shareBBen | storageKey
  | envelopeKey | escrowKey
  | pw | r | v
  | shareA2 | shareABen
  | devKem | devEcdh | brKem | brEcdh | advKem | advEcdh
  | ssDevKem | ssDevEcdh | ssBrKem | ssBrEcdh | ssAdvKem | ssAdvEcdh
  | sealDev | sealBr | sealAdv
  deriving DecidableEq, Repr

open Atom

/-- The cases of `RestAndExit`. The field `q` is not read: the break set
replaces it. -/
abbrev Case := RestAndExit.Case

structure Rule where
  prem : List Atom
  concl : Atom
  on : Case → Breaks → Bool

/-- The stored, held and transmitted forms of `RestAndExit.rules`, each with
the slot that protects it. -/
def rules : List Rule := [
  -- at H: owner envelope, AEAD under the wrap key
  ⟨[envelopeKey], kOwner, fun _ _ => true⟩,
  ⟨[], kOwner, fun _ b => b.aead⟩,
  -- owner wrap key = HKDF(V, salt F_g)
  ⟨[v, fg], envelopeKey, fun _ _ => true⟩,
  ⟨[], envelopeKey, fun _ b => b.kdf⟩,
  -- password chain: R = Argon2id(password), V = HKDF(R)
  ⟨[pw], r, fun _ _ => true⟩,
  ⟨[r], v, fun _ _ => true⟩,
  ⟨[], v, fun _ b => b.kdf⟩,
  -- Level 2: Share B = HKDF(F_g); Share A time-locked at H; XOR split
  ⟨[fg], shareB2, fun _ _ => true⟩,
  ⟨[], shareB2, fun _ b => b.kdf⟩,
  ⟨[], shareA2, fun c b => b.tlock || c.round⟩,
  ⟨[shareA2, shareB2], kOwner, fun _ _ => true⟩,
  -- beneficiary: Share A time-locked at H, Share B at K; XOR split
  ⟨[], shareABen, fun c b => b.tlock || c.round⟩,
  ⟨[shareABen, shareBBen], kBen, fun _ _ => true⟩,
  -- packages at H: escrow under HKDF(K_owner), AEAD; beneficiary wrap, AEAD
  ⟨[kOwner], escrowKey, fun _ _ => true⟩,
  ⟨[], escrowKey, fun _ b => b.kdf⟩,
  ⟨[escrowKey], kPack, fun _ _ => true⟩,
  ⟨[kBen], kPack, fun _ _ => true⟩,
  ⟨[], kPack, fun _ b => b.aead⟩,
  -- at K: F_g and Share B under S_K, AEAD (storage key outside K's database)
  ⟨[storageKey], fg, fun c _ => c.copyK⟩,
  ⟨[storageKey], shareBBen, fun c _ => c.copyK⟩,
  ⟨[], fg, fun c b => c.copyK && b.aead⟩,
  ⟨[], shareBBen, fun c b => c.copyK && b.aead⟩,
  ⟨[], storageKey, fun c _ => c.wrapLeak⟩,
  -- network: the two KEM halves of each seal
  ⟨[devKem], ssDevKem, fun _ _ => true⟩,
  ⟨[], ssDevKem, fun _ b => b.kemPQ⟩,
  ⟨[devEcdh], ssDevEcdh, fun _ _ => true⟩,
  ⟨[], ssDevEcdh, fun _ b => b.kemC⟩,
  ⟨[brKem], ssBrKem, fun _ _ => true⟩,
  ⟨[], ssBrKem, fun _ b => b.kemPQ⟩,
  ⟨[brEcdh], ssBrEcdh, fun _ _ => true⟩,
  ⟨[], ssBrEcdh, fun _ b => b.kemC⟩,
  ⟨[advKem], ssAdvKem, fun _ _ => true⟩,
  ⟨[advEcdh], ssAdvEcdh, fun _ _ => true⟩,
  -- the combiner: HKDF over both shared secrets, bound to the context
  ⟨[ssDevKem, ssDevEcdh], sealDev, fun _ _ => true⟩,
  ⟨[], sealDev, fun _ b => b.kdf⟩,
  ⟨[ssBrKem, ssBrEcdh], sealBr, fun _ _ => true⟩,
  ⟨[], sealBr, fun _ b => b.kdf⟩,
  ⟨[ssAdvKem, ssAdvEcdh], sealAdv, fun _ _ => true⟩,
  -- AEAD under the sealing key: F_g and Share B to the owner's device, the
  -- beneficiary key to the claim view
  ⟨[sealDev], fg, fun _ _ => true⟩,
  ⟨[sealDev], shareB2, fun _ _ => true⟩,
  ⟨[], fg, fun _ b => b.aead⟩,
  ⟨[], shareB2, fun _ b => b.aead⟩,
  ⟨[sealBr], kBen, fun _ _ => true⟩,
  ⟨[], kBen, fun _ b => b.aead⟩,
  -- classical-only seal, if one existed (h7s1): the key from ECDH alone
  ⟨[ssDevEcdh], fg, fun c _ => c.h7s1⟩,
  ⟨[ssBrEcdh], kBen, fun c _ => c.h7s1⟩,
  -- seals to a recipient the adversary had bound (the gate failed)
  ⟨[sealAdv], fg, fun c _ => c.advBound⟩,
  ⟨[sealAdv], shareBBen, fun c _ => c.advBound⟩
]

/-- What the adversary starts with: its own keys, and the password when it is
in the dictionary or the password hash is broken. -/
def initial (c : Case) (b : Breaks) (extra : List Atom) : List Atom :=
  [advKem, advEcdh] ++ (if c.guess || b.pwh then [pw] else []) ++ extra

/-- The adversary's knowledge is a set of atoms, held as a bitmask so that the
kernel evaluates the closure with its native arithmetic on numbers. -/
def bit (a : Atom) : Nat := 2 ^ a.ctorIdx

def mask (l : List Atom) : Nat := l.foldl (fun m a => m ||| bit a) 0

def has (k : Nat) (a : Atom) : Bool := k &&& bit a != 0

def step (c : Case) (b : Breaks) (k : Nat) : Nat :=
  rules.foldl (fun acc ru =>
    if ru.on c b && (acc &&& mask ru.prem == mask ru.prem) then acc ||| bit ru.concl else acc) k

def closure (c : Case) (b : Breaks) (extra : List Atom) : Nat :=
  (List.range 8).foldl (fun k _ => step c b k) (mask (initial c b extra))

/-- One more step adds nothing: no result hides a derivation behind the bound. -/
def saturated (c : Case) (b : Breaks) (extra : List Atom) : Bool :=
  step c b (closure c b extra) == closure c b extra

def knows (c : Case) (b : Breaks) (extra : List Atom) (a : Atom) : Bool :=
  saturated c b extra && has (closure c b extra) a

def knowsNot (c : Case) (b : Breaks) (extra : List Atom) (a : Atom) : Bool :=
  saturated c b extra && !has (closure c b extra) a

def targets : List Atom := [kOwner, kBen, kPack, fg, shareBBen, shareB2]

def safe (c : Case) (b : Breaks) (extra : List Atom) : Bool :=
  targets.all (fun a => knowsNot c b extra a)

/-- The Heritage 1.0 cases, as in `RestAndExit.baseline`. -/
def baseline (round guess copyK : Bool) : Case := RestAndExit.baseline false round guess copyK

/-- The atoms of `RestAndExit` in this model. -/
def lift : RestAndExit.Atom → Atom
  | .kOwner => kOwner | .kBen => kBen | .kPack => kPack
  | .fg => fg | .shareB2 => shareB2 | .shareBBen => shareBBen | .storageKey => storageKey
  | .envelopeKey => envelopeKey | .escrowKey => escrowKey
  | .pw => pw | .r => r | .v => v
  | .shareA2 => shareA2 | .shareABen => shareABen
  | .devKem => devKem | .devEcdh => devEcdh | .brKem => brKem | .brEcdh => brEcdh
  | .advKem => advKem | .advEcdh => advEcdh

/-- Same verdict as `RestAndExit` on every target. -/
def agrees (c : Case) : Bool :=
  RestAndExit.targets.all (fun a => knows c (qBreaks c.q) [] (lift a) == RestAndExit.knows c [] a)

/-- The same model as `RestAndExit`, with the break set of `q`: every target
gets the same verdict in the sixteen Heritage 1.0 cases of the result at rest, and in the cases
where one Heritage 1.0 element is missing (`S_K` leaked, a classical-only seal, a
recipient key bound by a failed gate), classically and under Q, before and
after the rounds. The Heritage 1.0 result is this model's instance at `qBreaks`. -/
theorem rest_bridge_baseline (q round guess copyK : Bool) : agrees (RestAndExit.baseline q round guess copyK) = true := by
  cases q <;> cases round <;> cases guess <;> cases copyK <;> decide +kernel

theorem rest_bridge_missing (q round : Bool) :
    agrees ⟨q, round, true, true, true, false, false⟩ = true ∧
      agrees ⟨q, round, false, false, false, false, true⟩ = true ∧
      agrees ⟨q, round, false, false, false, true, false⟩ = true := by
  cases q <;> cases round <;> decide +kernel

/-- The result at rest for every algorithm that meets the residual contracts: with
CopyH, the network, K's database without `S_K`, a guessed password, every
round passed, any break of the time-lock, of the password hash or of the
signatures, and either KEM half broken, the adversary learns no target and
neither `F_g` nor a Share B. -/
theorem rest_residual (b : Breaks) (round guess copyK : Bool)
    (hk : (b.kemC && b.kemPQ) = false) (ha : b.aead = false) (hd : b.kdf = false) :
    safe (baseline round guess copyK) b [] = true := by
  rcases b with ⟨kc, kp, sc, sp, ae, kd, ph, tl⟩
  simp only at hk ha hd
  subst ha hd
  revert sc sp
  cases kc <;> cases kp <;> cases ph <;> cases tl <;> cases round <;> cases guess <;>
    cases copyK <;> first | decide +kernel | simp at hk

/-- The combiner needs both shared secrets: without either private key of the
device, and with the KDF and the AEAD intact, the sealing key is learnt
exactly when both KEM halves are broken. -/
theorem kem_combiner_and (b : Breaks) (ha : b.aead = false) (hd : b.kdf = false) :
    knows (baseline false false false) b [] sealDev = (b.kemC && b.kemPQ) := by
  rcases b with ⟨kc, kp, sc, sp, ae, kd, ph, tl⟩
  simp only at ha hd
  subst ha hd
  revert sc sp
  cases kc <;> cases kp <;> cases ph <;> cases tl <;> decide +kernel

/-- Each half covers the other. With the device's classical private key in the
adversary's hands, the seal opens exactly when the post-quantum half is broken;
with its post-quantum private key, exactly when the classical half is broken.
The second case ("post-quantum half broken, classical half holds") is not
exercised by the `q` models. -/
theorem kem_each_half (b : Breaks) (ha : b.aead = false) (hd : b.kdf = false) :
    knows (baseline false false false) b [devEcdh] sealDev = b.kemPQ ∧
      knows (baseline false false false) b [devKem] sealDev = b.kemC := by
  rcases b with ⟨kc, kp, sc, sp, ae, kd, ph, tl⟩
  simp only at ha hd
  subst ha hd
  revert sc sp
  cases kc <;> cases kp <;> cases ph <;> cases tl <;> decide +kernel

/-! ### Which contracts the result at rest needs: each one dropped, a target falls -/

/-- Both KEM halves broken: the beneficiary key comes straight from the grant
seal, with no round passed and no password. -/
theorem needs_one_kem_half :
    knows (baseline false false false) ⟨true, true, false, false, false, false, false, false⟩ [] kBen = true := by
  decide +kernel

/-- The AEAD broken: the owner envelope at H gives the owner root. -/
theorem needs_aead :
    knows (baseline false false false) ⟨false, false, false, false, true, false, false, false⟩ [] kOwner = true := by
  decide +kernel

/-- The KDF broken: the owner wrap key needs no input, and the envelope opens. -/
theorem needs_kdf :
    knows (baseline false false false) ⟨false, false, false, false, false, true, false, false⟩ [] kOwner = true := by
  decide +kernel

/-- The time-lock and the password hash are not needed: both broken together,
with every other slot intact, no target falls. -/
theorem tlock_pwh_not_needed :
    safe (baseline false false false) ⟨false, false, false, false, false, false, true, true⟩ [] = true := by
  decide +kernel

end Rest

/-! ## The castle, with the signature slots made explicit -/

namespace Castle

open QuantumCastle

/-- The live-authority readback is chosen by the adversary: H's host signs it,
or a party with path control forges it. -/
def readback (o : Opt) (b : Breaks) (a : Adv) : Bool := a.hHost || (a.net && forge b o.pq1)

/-- A device key of the adversary becomes active at the KA: a forged device
proof (enrolment ticket) and an accepted readback. -/
def deviceGate (o : Opt) (b : Breaks) (a : Adv) : Bool := forge b o.pq2 && readback o b a

def factor (o : Opt) (b : Breaks) (a : Adv) : Bool := a.kAll || deviceGate o b a

/-- Owner root: H rows, `F_g`, and the password (guessed, or its hash broken)
or an open Level 2 Share A (its round passed, or the time-lock broken). -/
def ownerRoot (o : Opt) (b : Breaks) (a : Adv) : Bool :=
  rows a && factor o b a && (a.guess || b.pwh || b.tlock || a.ownMature)

/-- The KA releases Share B to the adversary's claim: an accepted readback and,
with O1, a forged direct check-in record. -/
def kaReleases (o : Opt) (o1 : Bool) (b : Breaks) (a : Adv) : Bool :=
  readback o b a && (!o1 || forge b o.pq2)

def benBefore (o : Opt) (o1 : Bool) (b : Breaks) (a : Adv) : Bool :=
  rows a && a.benMature && (a.kAll || kaReleases o o1 b a)

/-- The adversary of a case: `AdversaryCases.adv`, with the time-lock slot in place
of `q` (a broken time-lock makes every Share A mature). -/
def adv (d : AdversaryCases.Dom) (b : Breaks) (round guess : Bool) : Adv :=
  AdversaryCases.adv d b.tlock round guess

def reach (o : Opt) (o1 : Bool) (d : AdversaryCases.Dom) (b : Breaks) (round guess : Bool) : Bool :=
  ownerRoot o b (adv d b round guess) || benBefore o o1 b (adv d b round guess)

/-- The same model as `AdversaryCases`: with the break set of `q`, every option,
domain, round and password case gives the same verdict. -/
theorem castle_bridge (o : Opt) (o1 : Bool) (d : AdversaryCases.Dom) (q round guess : Bool) :
    reach o o1 d (qBreaks q) round guess = AdversaryCases.reach o o1 d q round guess := by
  rcases o with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;> cases o1 <;> cases d <;> cases q <;> cases round <;> cases guess <;> rfl

/-- The castle result for every algorithm that meets the residual signature contract:
with CopyH and the Heritage 1.0 options, nobody outside K reaches a target, with or
without a compromised H, after any round, with a guessed password, with the
time-lock and the password hash broken, while each hybrid signature keeps one
half. The KEM, AEAD and KDF slots are not read here: the castle takes the
stored and transmitted forms from the result at rest (`Rest.rest_residual`). -/
theorem castle_residual (b : Breaks) (d : AdversaryCases.Dom) (round guess : Bool) (hd : d ≠ .k)
    (hs : (b.sigC && b.sigPQ) = false) :
    reach Baseline.opt true d b round guess = false := by
  rcases b with ⟨kc, kp, sc, sp, ae, kd, ph, tl⟩
  simp only at hs
  cases d
  · cases sc <;> cases sp <;> cases ph <;> cases tl <;> cases round <;> cases guess <;>
      first | rfl | simp at hs
  · cases sc <;> cases sp <;> cases ph <;> cases tl <;> cases round <;> cases guess <;>
      first | rfl | simp at hs
  · exact absurd rfl hd

/-- Both signature halves broken: a compromised H reaches a target. The
signature contract is needed. -/
theorem needs_one_sig_half :
    reach Baseline.opt true .h ⟨false, false, true, true, false, false, false, false⟩ false false = true := by
  rfl

end Castle

/-! ## The time-lock opens early, the vault stays closed -/

/-- The routes to a target with L2W, as `Baseline.reachBaseline`, with the break
set in place of `q`. -/
def reachBaseline (d : AdversaryCases.Dom) (b : Breaks) (round : Bool) (P bK m t : Nat) : Bool :=
  Castle.reach Baseline.opt true d b round false ||
    (d == .h && Level2Wait.rootWait (Level2Wait.w2Wait (some P)) bK m t b.tlock)

/-- With the time-lock broken (every Share A open at once, by a quantum
computer or by a threshold of drand operators), and any other break that keeps
one half of each hybrid signature: while a direct check-in that K recorded lies
within the owner's interval, nobody outside K reaches a target by any route of
the model, the Level 2 release included. K's time rule, not the time-lock,
holds the release. -/
theorem tlock_open_vault_closed (b : Breaks) (d : AdversaryCases.Dom) (round : Bool) (hd : d ≠ .k)
    (hs : (b.sigC && b.sigPQ) = false) (P bK direct m t : Nat) (hb : direct ≤ bK)
    (ht : t < direct + P) :
    reachBaseline d b round P bK m t = false := by
  have h1 := Castle.castle_residual b d round false hd hs
  have h2 := Level2Wait.wait_punctual P bK direct m t b.tlock hb ht
  simp [reachBaseline, h1, h2]

/-- The release to a beneficiary, with the time-lock broken: a native owner
holds against a compromised H, silent or blocking, as in the release result, because
`ReleaseRules` reads the time-lock only as `q`. -/
theorem tlock_open_release_holds (P a s : Nat) (m : ReleaseRules.Mode) (ha : 1 ≤ a)
    (haP : a ≤ P) (hs : s < P) :
    ReleaseRules.run Baseline.rel true P (PresenceRules.window P) a s .prompted m = .holds ∧
      ReleaseRules.run Baseline.rel true P (PresenceRules.window P) a s .spontaneous m = .holds :=
  (Baseline.baseline_release_native true P a s m ha haP hs).1

/-- Without K's time rule, a broken time-lock gives the release at once: the
time rule is needed (`ReleaseGate.q_today_open`). -/
theorem tlock_open_needs_time_rule (F : Nat) (hb : List Nat) (sup : Nat → Bool) (t : Nat) :
    ReleaseGate.grantToday true F hb sup t = true :=
  ReleaseGate.q_today_open F hb sup t

/-! ## Replay and downgrade (P09) for any break set -/

/-- `ReplayFresh` reads `q` and `hybrid` only through its forgery condition,
which is `forge` at the break set of `q`. -/
theorem replay_bridge (q hybrid : Bool) (m : ReplayFresh.Msg) :
    ReplayFresh.sigOk q hybrid m = (m.genuine || forge (qBreaks q) hybrid) := by
  cases q <;> cases hybrid <;> simp [ReplayFresh.sigOk, forge_eq, qBreaks]

/-- For every break set that keeps one half of the hybrid signature, every
message the verifier accepts was signed by the honest signer: the replay model
run with that break set's forgery condition. -/
theorem replay_residual (b : Breaks) (hs : (b.sigC && b.sigPQ) = false)
    (es : List ReplayFresh.Ev) (m : ReplayFresh.Msg)
    (hm : m ∈ (ReplayFresh.run (forge b true) false ReplayFresh.init es).accepted) :
    m.genuine = true := by
  have hf : forge b true = false := by rw [forge_eq]; simpa using hs
  rw [hf] at hm
  exact ReplayFresh.classical_only_genuine false es m hm

/-! ## Profiles -/

/-- An algorithm in a slot, with the properties the profiles read. Both are
assumptions taken from the literature, not proved here. -/
structure Alg where
  name : String
  /-- Broken by a cryptographically relevant quantum computer (Shor's
  algorithm: elliptic-curve and pairing-based schemes). -/
  shor : Bool
  /-- Rests on a module-lattice assumption (ML-KEM, ML-DSA). -/
  lattice : Bool
  deriving DecidableEq, Repr

/-- A profile fills the slots. An empty slot (`none`) gives no protection: it
counts as broken. -/
structure Profile where
  kemC : Option Alg
  kemPQ : Option Alg
  sigC : Option Alg
  sigPQ : Option Alg
  aead : Option Alg
  kdf : Option Alg
  pwh : Option Alg
  tlock : Option Alg
  deriving Repr

/-- The adversary's scenario: a quantum computer, and a classical break of the
lattice assumption. -/
structure Scenario where
  q : Bool
  lattice : Bool
  deriving DecidableEq, Repr

def broken (s : Scenario) : Option Alg → Bool
  | none => true
  | some x => (s.q && x.shor) || (s.lattice && x.lattice)

def breaksOf (p : Profile) (s : Scenario) : Breaks :=
  ⟨broken s p.kemC, broken s p.kemPQ, broken s p.sigC, broken s p.sigPQ,
    broken s p.aead, broken s p.kdf, broken s p.pwh, broken s p.tlock⟩

def ecdhP256 : Alg := ⟨"P-256 ECDH", true, false⟩
def mlKem1024 : Alg := ⟨"ML-KEM-1024", false, true⟩
def ed25519Es256 : Alg := ⟨"Ed25519, ES256", true, false⟩
def mlDsa87 : Alg := ⟨"ML-DSA-87", false, true⟩
def aes256Xchacha : Alg := ⟨"XChaCha20-Poly1305, AES-256-GCM", false, false⟩
def hkdfSha256 : Alg := ⟨"HKDF-SHA256", false, false⟩
def argon2id : Alg := ⟨"Argon2id", false, false⟩
def drandQuicknet : Alg := ⟨"drand quicknet tlock (BLS12-381)", true, false⟩
def sm2Kex : Alg := ⟨"SM2 key agreement", true, false⟩
def sm2Sig : Alg := ⟨"SM2 signature", true, false⟩
def sm4Gcm : Alg := ⟨"SM4-GCM", false, false⟩
def hkdfSm3 : Alg := ⟨"HKDF with HMAC-SM3", false, false⟩
def aes256Gcm : Alg := ⟨"AES-256-GCM", false, false⟩

/-- The Heritage 1.0 profile. -/
def current : Profile :=
  ⟨some ecdhP256, some mlKem1024, some ed25519Es256, some mlDsa87,
    some aes256Xchacha, some hkdfSha256, some argon2id, some drandQuicknet⟩

/-- NIST post-quantum only: no classical half. -/
def nistPQ : Profile :=
  ⟨none, some mlKem1024, none, some mlDsa87,
    some aes256Gcm, some hkdfSha256, some argon2id, some drandQuicknet⟩

/-- National algorithms beside a post-quantum half: SM2 for the classical
halves, SM4 and SM3 for the symmetric slots. -/
def nationalPQ : Profile :=
  ⟨some sm2Kex, some mlKem1024, some sm2Sig, some mlDsa87,
    some sm4Gcm, some hkdfSm3, some argon2id, some drandQuicknet⟩

/-- National algorithms alone: SM2, SM3, SM4, with no post-quantum half. -/
def nationalOnly : Profile :=
  ⟨some sm2Kex, none, some sm2Sig, none,
    some sm4Gcm, some hkdfSm3, some argon2id, some drandQuicknet⟩

/-- The thesis results (at rest and the castle) hold in a scenario when the profile
meets the residual contracts there. -/
theorem thesis_of_residual (p : Profile) (s : Scenario) (h : residual (breaksOf p s) = true)
    (d : AdversaryCases.Dom) (hd : d ≠ .k) (round guess copyK : Bool) :
    Rest.safe (Rest.baseline round guess copyK) (breaksOf p s) [] = true ∧
      Castle.reach Baseline.opt true d (breaksOf p s) round guess = false := by
  simp only [residual, hybridHolds, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hk, hs⟩, ha⟩, hf⟩ := h
  exact ⟨Rest.rest_residual _ round guess copyK hk ha hf,
    Castle.castle_residual _ d round guess hd hs⟩

/-- The verdict table. The current and the national-with-PQ profiles keep the
residual contracts against a quantum computer and against a lattice break,
but not against both together. NIST post-quantum only falls to a lattice break
alone. National algorithms alone fall to a quantum computer. -/
theorem profile_table :
    (residual (breaksOf current ⟨false, false⟩), residual (breaksOf current ⟨true, false⟩),
      residual (breaksOf current ⟨false, true⟩), residual (breaksOf current ⟨true, true⟩)) =
      (true, true, true, false) ∧
    (residual (breaksOf nistPQ ⟨false, false⟩), residual (breaksOf nistPQ ⟨true, false⟩),
      residual (breaksOf nistPQ ⟨false, true⟩), residual (breaksOf nistPQ ⟨true, true⟩)) =
      (true, true, false, false) ∧
    (residual (breaksOf nationalPQ ⟨false, false⟩), residual (breaksOf nationalPQ ⟨true, false⟩),
      residual (breaksOf nationalPQ ⟨false, true⟩), residual (breaksOf nationalPQ ⟨true, true⟩)) =
      (true, true, true, false) ∧
    (residual (breaksOf nationalOnly ⟨false, false⟩), residual (breaksOf nationalOnly ⟨true, false⟩),
      residual (breaksOf nationalOnly ⟨false, true⟩), residual (breaksOf nationalOnly ⟨true, true⟩)) =
      (true, false, true, false) := by
  decide

/-- National algorithms alone, under a quantum computer: the beneficiary key
comes from the grant seal, and a compromised H reaches a target. -/
theorem national_only_q_falls :
    Rest.knows (Rest.baseline false false false) (breaksOf nationalOnly ⟨true, false⟩) [] Rest.Atom.kBen = true ∧
      Castle.reach Baseline.opt true .h (breaksOf nationalOnly ⟨true, false⟩) false false = true := by
  decide +kernel

/-- NIST post-quantum only, under a classical break of the lattice assumption:
the same two failures, with no quantum computer. -/
theorem nist_pq_lattice_falls :
    Rest.knows (Rest.baseline false false false) (breaksOf nistPQ ⟨false, true⟩) [] Rest.Atom.kBen = true ∧
      Castle.reach Baseline.opt true .h (breaksOf nistPQ ⟨false, true⟩) false false = true := by
  decide +kernel

/-- The current profile under a lattice break, with no quantum computer: both
thesis results hold (the classical halves carry them). -/
theorem current_lattice_holds (d : AdversaryCases.Dom) (hd : d ≠ .k) (round guess copyK : Bool) :
    Rest.safe (Rest.baseline round guess copyK) (breaksOf current ⟨false, true⟩) [] = true ∧
      Castle.reach Baseline.opt true d (breaksOf current ⟨false, true⟩) round guess = false :=
  thesis_of_residual current ⟨false, true⟩ (by decide) d hd round guess copyK

/-- The national profile with a post-quantum half, under a quantum computer:
both thesis results hold. -/
theorem national_pq_q_holds (d : AdversaryCases.Dom) (hd : d ≠ .k) (round guess copyK : Bool) :
    Rest.safe (Rest.baseline round guess copyK) (breaksOf nationalPQ ⟨true, false⟩) [] = true ∧
      Castle.reach Baseline.opt true d (breaksOf nationalPQ ⟨true, false⟩) round guess = false :=
  thesis_of_residual nationalPQ ⟨true, false⟩ (by decide) d hd round guess copyK

/-! ## Three scenarios, three properties

The scenarios: a quantum computer (`Q`), a classical break of the lattice
assumption, and both together. The properties, kept apart:
- grant secrecy: the beneficiary key carried in the grant seal is not
  derivable by the adversary of the result at rest (H's copy, the recorded traffic,
  K's database without `S_K`), in any Heritage 1.0 case;
- authenticity of each signed act: a hybrid act the honest signer did not
  sign is refused;
- the vault stays closed: the results at rest and the castle (`Rest.safe` in every Heritage 1.0 case,
  and nobody outside K reaches a target in the castle).

A third half, from a foundation that is neither elliptic-curve nor lattice,
enters as part of the post-quantum half: that half then breaks only when both
of its algorithms break. For signatures this is a theorem
(`sig_triple_merge`). For the KEM it is the KDF slot's contract (the output is
learnt only from all of its secret inputs) applied to a combiner with three
shared secrets; it is not derived here. -/

/-- Grant secrecy: the beneficiary key is not derivable in any Heritage 1.0 case. -/
def grantSecret (b : Breaks) : Bool :=
  [false, true].all fun round => [false, true].all fun guess => [false, true].all fun copyK =>
    Rest.knowsNot (Rest.baseline round guess copyK) b [] Rest.Atom.kBen

/-- Authenticity of each hybrid act (both signatures over the same bytes). -/
def authentic (b : Breaks) : Bool := !forge b true

/-- The vault stays closed: the result at rest in every Heritage 1.0 case, and the castle result for
the outsider with H's copy and path control and for a compromised H. -/
def vaultClosed (b : Breaks) : Bool :=
  ([false, true].all fun round => [false, true].all fun guess => [false, true].all fun copyK =>
      Rest.safe (Rest.baseline round guess copyK) b []) &&
    ([AdversaryCases.Dom.none, AdversaryCases.Dom.h].all fun d => [false, true].all fun round =>
      [false, true].all fun guess => !Castle.reach Baseline.opt true d b round guess)

/-- The three properties of a break set. -/
def props (b : Breaks) : Bool × Bool × Bool := (grantSecret b, authentic b, vaultClosed b)

def qOnly : Scenario := ⟨true, false⟩
def latticeOnly : Scenario := ⟨false, true⟩
def bothBreaks : Scenario := ⟨true, true⟩

/-- Hash-based signature (FIPS 205) and code-based KEM (HQC, selected by NIST
in March 2025): neither is broken by Shor's algorithm nor rests on a lattice
assumption. Assumptions taken from the literature, not proved here. -/
def slhDsa : Alg := ⟨"SLH-DSA", false, false⟩
def hqc : Alg := ⟨"HQC", false, false⟩

/-- A profile with optional third halves: `kemH` as a third input of the KEM
combiner, `sigH` as a third signature over the same bytes on every act. -/
def breaks3 (p : Profile) (kemH sigH : Option Alg) (s : Scenario) : Breaks :=
  let b := breaksOf p s
  { b with kemPQ := b.kemPQ && broken s kemH, sigPQ := b.sigPQ && broken s sigH }

/-- An empty third slot changes nothing. -/
theorem breaks3_none (p : Profile) (s : Scenario) : breaks3 p none none s = breaksOf p s := by
  simp [breaks3, broken]

/-- The current profile. Q: all three hold (the time-lock opens early, the
vault stays closed). A lattice break: all three hold. Both together: all
three are lost. -/
theorem current_three :
    (props (breaksOf current qOnly), props (breaksOf current latticeOnly),
      props (breaksOf current bothBreaks)) =
      ((true, true, true), (true, true, true), (false, false, false)) := by
  decide +kernel

/-- NIST post-quantum only: a lattice break alone loses all three. -/
theorem nist_pq_three :
    (props (breaksOf nistPQ qOnly), props (breaksOf nistPQ latticeOnly),
      props (breaksOf nistPQ bothBreaks)) =
      ((true, true, true), (false, false, false), (false, false, false)) := by
  decide +kernel

/-- National algorithms with a post-quantum half: as the current profile. -/
theorem national_pq_three :
    (props (breaksOf nationalPQ qOnly), props (breaksOf nationalPQ latticeOnly),
      props (breaksOf nationalPQ bothBreaks)) =
      ((true, true, true), (true, true, true), (false, false, false)) := by
  decide +kernel

/-- National algorithms alone: Q alone loses all three. -/
theorem national_only_three :
    (props (breaksOf nationalOnly qOnly), props (breaksOf nationalOnly latticeOnly),
      props (breaksOf nationalOnly bothBreaks)) =
      ((false, false, false), (true, true, true), (false, false, false)) := by
  decide +kernel

/-- Both together, with third halves added to the current profile. A third
signature alone keeps authenticity, but the grant seals open and the vault
opens from H's copy and the recorded traffic. A third KEM input alone keeps
grant secrecy, but forged acts open the vault. Both third halves together
keep all three. Losing a guarantee and opening the vault are separate. -/
theorem both_third_halves :
    props (breaks3 current none (some slhDsa) bothBreaks) = (false, true, false) ∧
      props (breaks3 current (some hqc) none bothBreaks) = (true, false, false) ∧
      props (breaks3 current (some hqc) (some slhDsa) bothBreaks) = (true, true, true) := by
  decide +kernel

/-- With Q alone or a lattice break alone, the third halves change nothing:
all three properties hold, as for the current profile. -/
theorem third_halves_single :
    [qOnly, latticeOnly].all (fun s =>
      props (breaks3 current none (some slhDsa) s) == (true, true, true) &&
        props (breaks3 current (some hqc) none s) == (true, true, true) &&
        props (breaks3 current (some hqc) (some slhDsa) s) == (true, true, true)) = true := by
  decide +kernel

/-- Both together, third signature on every act: the vault opens without any
forged act. With H's copy and the recorded seals, `F_g` comes from the device
seal, the Level 2 Share B from `F_g`, and Share A from the broken time-lock:
the owner root, with no password and no round. -/
theorem both_passive_owner_root :
    Rest.knows (Rest.baseline false false false) (breaks3 current none (some slhDsa) bothBreaks) []
      Rest.Atom.kOwner = true := by
  decide +kernel

/-! ## A third signature on one act (SLH-DSA) -/

/-- The verifier requires three signatures over the same bytes: classical,
lattice and hash-based. `sigH`: the hash-based half is broken. -/
def accept3 (b : Breaks) (sigH : Bool) (e : SigEnv) : Bool :=
  cOk b e && pqOk b e && (e.genuine || sigH)

/-- The AND combiner with three halves: a message is accepted exactly when it
is genuine or all three halves are broken. -/
theorem sig_triple_and (b : Breaks) (sigH : Bool) (e : SigEnv) :
    accept3 b sigH e = (e.genuine || (b.sigC && b.sigPQ && sigH)) := by
  rcases b with ⟨_, _, sc, sp, _, _, _, _⟩
  rcases e with ⟨g, o⟩
  cases sc <;> cases sp <;> cases g <;> cases sigH <;> rfl

/-- Three signatures over the same bytes are two, with the second half broken
only when both of its algorithms are. -/
theorem sig_triple_merge (b : Breaks) (sigH : Bool) (e : SigEnv) (pq : Bool) :
    accept3 b sigH e = accept .both { b with sigPQ := b.sigPQ && sigH } e pq := by
  rcases b with ⟨_, _, sc, sp, _, _, _, _⟩
  rcases e with ⟨g, o⟩
  cases sc <;> cases sp <;> cases g <;> cases sigH <;> rfl

/-- The gain: an act whose verifier requires the hash-based signature too is
authentic in all three scenarios, both together included. -/
theorem slh_act_authentic (s : Scenario) (o : Bool) :
    accept3 (breaksOf current s) (broken s (some slhDsa)) ⟨false, o⟩ = false := by
  rcases s with ⟨q, l⟩
  cases q <;> cases l <;> cases o <;> rfl

/-- No gain alone: with Q alone or a lattice break alone, the two halves
already refuse every forged act. -/
theorem slh_no_gain_single (o pq : Bool) :
    accept .both (breaksOf current qOnly) ⟨false, o⟩ pq = false ∧
      accept .both (breaksOf current latticeOnly) ⟨false, o⟩ pq = false := by
  cases o <;> cases pq <;> decide

/-- The counterexample: the signer holds all three keys, but an act whose
verifier requires only the classical and the lattice signature is forged when
both are broken. A third key protects only the acts whose verifier requires
its signature. -/
theorem slh_counterexample (o : Bool) :
    accept .both (breaksOf current bothBreaks) ⟨false, o⟩ true = true := by
  cases o <;> rfl

/-- A third signature on one act that the castle does not read leaves the
castle as it was: both together, a compromised H, or an outsider with H's
copy and path control, reaches a target with no round passed. -/
theorem slh_one_act_castle_open (d : AdversaryCases.Dom) (hd : d ≠ .k) :
    Castle.reach Baseline.opt true d (breaksOf current bothBreaks) false false = true := by
  cases d
  · rfl
  · rfl
  · exact absurd rfl hd

/-- A third signature on every act the castle reads (the readback, the device
proof, the check-in record) closes the castle in all three scenarios. -/
theorem slh_castle_acts_closed (s : Scenario) (d : AdversaryCases.Dom) (hd : d ≠ .k)
    (round guess : Bool) :
    Castle.reach Baseline.opt true d (breaks3 current none (some slhDsa) s) round guess = false := by
  apply Castle.castle_residual _ d round guess hd
  rcases s with ⟨q, l⟩
  cases q <;> cases l <;> rfl

/-! ## Share A available at once -/

/-- With Share A open from the start (the time-lock broken, or no time-lock),
and one half of each hybrid signature intact: a compromised H reaches the root
by the Level 2 route exactly from `T_K`, whatever the maturity M; the outsider
with H's copy and path control reaches no target. -/
theorem shareA_at_once (b : Breaks) (ht : b.tlock = true) (hs : (b.sigC && b.sigPQ) = false)
    (round : Bool) (P bK m t : Nat) :
    reachBaseline .h b round P bK m t = decide (bK + P ≤ t) ∧
      reachBaseline .none b round P bK m t = false := by
  have h1 := Castle.castle_residual b .h round false (by decide) hs
  have h2 := Castle.castle_residual b .none round false (by decide) hs
  simp [reachBaseline, h1, h2, ht, Level2Wait.rootWait, Level2Wait.waitOpen, Level2Wait.shareAOpen,
    Level2Wait.w2Wait, Level2Wait.periodOrDefault]
  exact decide_eq_decide.mpr Iff.rfl

/-- What Share A at once costs: the Level 2 route opens earlier than with the
time-lock exactly between `T_K` and a maturity M that lies beyond it. -/
theorem shareA_at_once_cost (b : Breaks) (hs : (b.sigC && b.sigPQ) = false)
    (round : Bool) (P bK m t : Nat) :
    (reachBaseline .h { b with tlock := true } round P bK m t &&
        !reachBaseline .h { b with tlock := false } round P bK m t) =
      (decide (bK + P ≤ t) && decide (t < m)) := by
  have h1 := Castle.castle_residual { b with tlock := true } .h round false (by decide) hs
  have h2 := Castle.castle_residual { b with tlock := false } .h round false (by decide) hs
  simp only [reachBaseline, h1, h2, Level2Wait.rootWait, Level2Wait.waitOpen, Level2Wait.shareAOpen,
    Level2Wait.w2Wait, Level2Wait.periodOrDefault, Option.getD]
  by_cases ha : bK + P ≤ t <;> by_cases hb : m ≤ t <;> simp [ha, hb] <;> omega

end HeritageFormalSecurity.AlgorithmAgility
