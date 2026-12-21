import HeritageFormalSecurity.AuthorityState

/-!
# Device lifecycle at the Key Authority: enrolment, rebind, upgrade, concurrency

Abstract model. A new device needs a ticket signed by an existing device; the
hybrid device keys; the single-use check-in challenge; the revocation at K.

- Enrolment and rebind need a ticket or proof from an enrolled, active device
  of the owner, plus the sign-in token and H's readback.
- Hybrid device keys: once one device of the owner is hybrid, every enrolment, rebind and
  re-enrolment needs a hybrid proof and registers hybrid keys. A classical
  device upgrades with its current classical key, at unlock.
- Under Q, classical signatures are forgeable; hybrid ones are not.
- Check-in challenge: the KA consumes the challenge in the transaction that records the
  check-in; KA transactions are serial.
-/

namespace HeritageFormalSecurity.DeviceLifecycle

/-! ## Enrolment and rebind -/

structure Dev where
  active : Bool
  hybrid : Bool
  deriving DecidableEq, Repr

structure Owner where
  devs : Nat → Option Dev
  anyHybrid : Bool

/-- Who produces the device signature on a ticket or a rebind proof. -/
inductive Prover
  | device (id : Nat)      -- the genuine device
  | forger (q : Bool)      -- someone without the device key; `q`: has Q
  deriving DecidableEq, Repr

/-- Whether the KA accepts the device signature claimed for `id`. -/
def proofOk (o : Owner) (id : Nat) (p : Prover) : Bool :=
  match o.devs id with
  | none => false
  | some d =>
    d.active &&
    (match p with
     | .device i => i == id
     -- a forger succeeds only on a classical device, under Q, while the
     -- owner has no hybrid device (hybrid device keys)
     | .forger q => q && !d.hybrid && !o.anyHybrid)

/-- Enrolment of a new device, with a ticket from `signer`. -/
def enrollOk (o : Owner) (signer : Nat) (p : Prover) (newHybrid tokenOk readbackOk : Bool) : Bool :=
  proofOk o signer p && tokenOk && readbackOk && (newHybrid || !o.anyHybrid)

/-- A compromised H holds the token and the readback but no device key. -/
theorem server_cannot_enroll (o : Owner) (s : Nat) (h : Bool) :
    enrollOk o s (.forger false) h true true = false := by
  simp [enrollOk, proofOk]; split <;> simp

/-- Under Q, once the owner has a hybrid device, no forged ticket enrols. -/
theorem q_after_hybrid_keys_cannot_enroll (o : Owner) (s : Nat) (h t r : Bool) (hy : o.anyHybrid = true) :
    enrollOk o s (.forger true) h t r = false := by
  simp [enrollOk, proofOk]; split <;> simp [hy]

/-- Why hybrid device keys: before them, under Q, a forged ticket for an active classical
device enrols a device of the adversary when the token and readback pass. -/
theorem q_before_hybrid_keys_enrolls (o : Owner) (s : Nat) (d : Dev) (hd : o.devs s = some d)
    (ha : d.active = true) (hc : d.hybrid = false) (hn : o.anyHybrid = false) :
    enrollOk o s (.forger true) false true true = true := by
  simp [enrollOk, proofOk, hd, ha, hc, hn]

/-- With hybrid device keys, every enrolment registers hybrid keys. -/
theorem enrolled_hybrid (o : Owner) (s : Nat) (p : Prover) (h t r : Bool) (hy : o.anyHybrid = true)
    (hok : enrollOk o s p h t r = true) : h = true := by
  simp [enrollOk, hy] at hok; exact hok.2

/-- A revoked device signs no ticket. -/
theorem revoked_cannot_sign (o : Owner) (s : Nat) (d : Dev) (hd : o.devs s = some d)
    (hr : d.active = false) (p : Prover) (h t r : Bool) : enrollOk o s p h t r = false := by
  simp [enrollOk, proofOk, hd, hr]

/-- The bootstrap window of hybrid device keys: the upgrade is authorized by the classical key,
so under Q a forger can register its own hybrid keys for a device that has not
upgraded yet. Safe only while Ed25519 cannot be broken. -/
theorem upgrade_window (o : Owner) (s : Nat) (d : Dev) (hd : o.devs s = some d)
    (ha : d.active = true) (hc : d.hybrid = false) (hn : o.anyHybrid = false) :
    proofOk o s (.forger true) = true := by
  simp [proofOk, hd, ha, hc, hn]

/-! ## Concurrency: KA transactions are serial -/

/-- KA state for check-ins: the device's status and the consumed challenges. -/
structure Ka where
  active : Bool
  consumed : List Nat
  recorded : Nat
  deriving DecidableEq, Repr

inductive Tx
  | checkin (challenge : Nat)
  | revoke
  deriving DecidableEq, Repr

/-- One transaction. A check-in is recorded only from an active device and on
an unconsumed challenge, which it consumes in the same transaction (check-in
challenge). -/
def step (k : Ka) : Tx → Ka
  | .checkin c =>
    if k.active && !(k.consumed.contains c) then
      { k with consumed := c :: k.consumed, recorded := k.recorded + 1 }
    else k
  | .revoke => { k with active := false }

def run (k : Ka) (txs : List Tx) : Ka := txs.foldl step k

/-- Two concurrent uses of one challenge record exactly one check-in, in
either order. -/
theorem one_challenge_once (k : Ka) (c : Nat) (ha : k.active = true) (hc : c ∉ k.consumed) :
    (run k [.checkin c, .checkin c]).recorded = k.recorded + 1 := by
  simp [run, step, ha, hc]

theorem inactive_records_nothing (k : Ka) (rest : List Tx) (h : k.active = false) :
    (run k rest).recorded = k.recorded := by
  induction rest generalizing k with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | checkin c =>
      have hs : step k (.checkin c) = k := by simp [step, h]
      show (List.foldl step (step k (.checkin c)) rest).recorded = k.recorded
      rw [hs]; exact ih k h
    | revoke =>
      show (List.foldl step (step k .revoke) rest).recorded = k.recorded
      exact ih { k with active := false } rfl

/-- After a revocation commits, no later check-in is recorded. -/
theorem after_revoke_nothing (k : Ka) (rest : List Tx) :
    (run k (.revoke :: rest)).recorded = k.recorded := by
  have := inactive_records_nothing { k with active := false } rest rfl
  simpa [run, step] using this

/-- A check-in racing a revocation is either recorded before it, or refused:
never recorded after it. -/
theorem race_checkin_revoke (k : Ka) (c : Nat) (ha : k.active = true) (hc : c ∉ k.consumed) :
    (run k [.checkin c, .revoke]).recorded = k.recorded + 1 ∧
      (run k [.revoke, .checkin c]).recorded = k.recorded := by
  simp [run, step, ha, hc]

end HeritageFormalSecurity.DeviceLifecycle
