/-!
# Level 2 owner-recovery shares across owner rekeys

Abstract model of the candidate design. Not a model of the validated baseline.

Model:
- The owner root `K` is a 256-bit value.
- Each authority generation `g` has a live factor `F g` (held by the KA).
- Share B of generation `g` is `kdf (F g) g`. `kdf` is an arbitrary function:
  no property of HKDF is assumed, because the attack below only computes.
- Share A of generation `g` is `K xor kdf (F g) g`, time-locked to round `R g`.
- An owner rekey adds a new generation with a fresh factor and keeps `K`.

The theorems are about what an adversary can compute from retained data. They
assume a correct time-lock (it opens only at or after the round), so the
result does not rely on breaking the beacon.
-/

namespace HeritageFormalSecurity.Level2Generations

abbrev Key := BitVec 256

/-- One authority generation as stored by the KA (factor) and by the Heritage
database (time-locked Share A and its round). -/
structure Gen where
  index : Nat
  factor : Key
  round : Nat

/-- Owner state: the root and the generations created so far. -/
structure OwnerState where
  root : Key
  gens : List Gen

variable (kdf : Key → Nat → Key)

def shareB (gen : Gen) : Key := kdf gen.factor gen.index

def shareA (root : Key) (gen : Gen) : Key := root ^^^ shareB kdf gen

/-- Rekey as in the candidate: new factor and generation, same root bytes. -/
def rekeyPreserving (s : OwnerState) (gen : Gen) : OwnerState :=
  { s with gens := gen :: s.gens }

/-- A rekey that also replaces the root (the alternative to evaluate). -/
def rekeyFresh (s : OwnerState) (newRoot : Key) (gen : Gen) : OwnerState :=
  { root := newRoot, gens := gen :: s.gens }

/-- Time-lock opening: available only at or after the round. -/
def openTimeLock (now : Nat) (gen : Gen) (sealed : Key) : Option Key :=
  if gen.round ≤ now then some sealed else none

/-- What the coalition computes from a retained KA factor and a retained
Share A of the same generation. -/
def recover (gen : Gen) (openedShareA : Key) : Key :=
  openedShareA ^^^ shareB kdf gen

/-- Recombination is correct for any generation. -/
theorem recover_shareA (root : Key) (gen : Gen) :
    recover kdf gen (shareA kdf root gen) = root := by
  simp [recover, shareA, BitVec.xor_assoc, BitVec.xor_self]

/-- Root-preserving rekeys never change the root. -/
theorem rekeys_preserve_root (s : OwnerState) (later : List Gen) :
    (later.foldr (fun g st => rekeyPreserving st g) s).root = s.root := by
  induction later with
  | nil => rfl
  | cons g gs ih => simpa [rekeyPreserving] using ih

/-- Data of ANY past generation, retained by the KA (factor) and the
database (time-locked Share A), opened once that generation's round is
reached, yields the current root after any number of root-preserving rekeys.
No password, KYC step or beacon break is used. -/
theorem rotation_old_generation_gives_current_root
    (s : OwnerState) (old : Gen) (later : List Gen) (now : Nat)
    (hRound : old.round ≤ now) :
    (openTimeLock now old (shareA kdf s.root old)).map (recover kdf old) =
      some (later.foldr (fun g st => rekeyPreserving st g) s).root := by
  simp [openTimeLock, hRound, recover_shareA, rekeys_preserve_root]

/-- Before the round the time-lock gives nothing (the floor that remains). -/
theorem before_round_nothing (old : Gen) (now : Nat) (sealed : Key)
    (h : now < old.round) : openTimeLock now old sealed = none := by
  simp [openTimeLock, Nat.not_le.mpr h]

/-! ## Candidate correction: fresh root at every rekey -/

/-- With a fresh root, data of an old generation yields the old root, which is
not the current root. Holds for any KDF and any time. -/
theorem fresh_rekey_old_data_misses_current_root
    (s : OwnerState) (old new : Gen) (newRoot : Key) (now : Nat)
    (hFresh : newRoot ≠ s.root) :
    (openTimeLock now old (shareA kdf s.root old)).map (recover kdf old) ≠
      some (rekeyFresh s newRoot new).root := by
  unfold openTimeLock
  split
  · simp [recover_shareA, rekeyFresh]
    exact fun h => hFresh h.symm
  · simp

/-- P06 non-regression: after a fresh-root rekey, the shares of the NEW
generation still recombine to the current root once their round is reached. -/
theorem fresh_rekey_current_recovery
    (s : OwnerState) (new : Gen) (newRoot : Key) (now : Nat)
    (hRound : new.round ≤ now) :
    (openTimeLock now new (shareA kdf newRoot new)).map (recover kdf new) =
      some (rekeyFresh s newRoot new).root := by
  simp [openTimeLock, hRound, recover_shareA, rekeyFresh]

/-! ## Non-vacuity: a concrete trace with two rekeys -/

/-- A concrete, non-cryptographic stand-in for the KDF. -/
def toyKdf (f : Key) (i : Nat) : Key := f + BitVec.ofNat 256 (i + 1)

def g1 : Gen := ⟨1, 0x1111#256, 100⟩
def g2 : Gen := ⟨2, 0x2222#256, 200⟩
def g3 : Gen := ⟨3, 0x3333#256, 300⟩
def start : OwnerState := ⟨0xABCD#256, [g1]⟩
def afterTwoRekeys : OwnerState := rekeyPreserving (rekeyPreserving start g2) g3

/-- At time 150 only generation 1 has matured, and it already gives the
root that generation 3 protects. -/
example :
    (openTimeLock 150 g1 (shareA toyKdf start.root g1)).map (recover toyKdf g1) =
      some afterTwoRekeys.root := by decide

/-- The time-lock of the current generation is still closed at time 150. -/
example : openTimeLock 150 g3 (shareA toyKdf afterTwoRekeys.root g3) = none := by
  decide

/-- Contrast: with a fresh root at rekey, the old data gives the old root,
which differs from the current one. -/
example :
    (openTimeLock 150 g1 (shareA toyKdf start.root g1)).map (recover toyKdf g1) ≠
      some (rekeyFresh start 0x5555#256 g2).root := by decide

end HeritageFormalSecurity.Level2Generations
