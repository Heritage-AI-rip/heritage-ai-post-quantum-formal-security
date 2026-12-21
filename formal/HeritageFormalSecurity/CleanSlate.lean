import HeritageFormalSecurity.DeviceLifecycle

/-!
# P11: the migration history in Heritage 1.0 is empty (clean start)

Heritage 1.0 assumes zero inherited accounts. This is a premise about the
initial population. The model starts each new owner at onboarding with one
active hybrid device and the hybrid flag set. Every enrolment trace from
that state preserves AllHybrid. The classical upgrade window described in
DeviceLifecycle.upgrade_window therefore never opens on these traces.
The model does not check the removal of earlier accounts or copies.
-/

namespace HeritageFormalSecurity.CleanSlate

open HeritageFormalSecurity.DeviceLifecycle

/-- Every registered device is hybrid, and the owner is marked as having one. -/
def AllHybrid (o : Owner) : Prop := o.anyHybrid = true ∧ ∀ i d, o.devs i = some d → d.hybrid = true

/-- An enrolment attempt: a new device `id` with key kind `newHybrid`, on a
ticket from `signer` produced by `p`. The KA adds it only if `enrollOk`. -/
def enroll (o : Owner) (id signer : Nat) (p : Prover) (newHybrid tokenOk readbackOk : Bool) : Owner :=
  if enrollOk o signer p newHybrid tokenOk readbackOk then
    { o with devs := fun i => if i = id then some ⟨true, newHybrid⟩ else o.devs i }
  else o

structure Att where
  id : Nat
  signer : Nat
  p : Prover
  newHybrid : Bool
  tokenOk : Bool
  readbackOk : Bool

def runEnroll (o : Owner) : List Att → Owner
  | [] => o
  | a :: as => runEnroll (enroll o a.id a.signer a.p a.newHybrid a.tokenOk a.readbackOk) as

theorem enroll_keeps (o : Owner) (h : AllHybrid o) (id signer : Nat) (p : Prover) (nh t r : Bool) :
    AllHybrid (enroll o id signer p nh t r) := by
  obtain ⟨ha, hd⟩ := h
  unfold enroll
  split
  · rename_i hok
    have hnh := enrolled_hybrid o signer p nh t r ha hok
    refine ⟨ha, ?_⟩
    intro i d hi
    simp only at hi
    split at hi
    · cases hi; exact hnh
    · exact hd i d hi
  · exact ⟨ha, hd⟩

/-- Along every enrolment trace, an owner who starts with only hybrid devices
keeps only hybrid devices. -/
theorem clean_slate_all_hybrid (as : List Att) : ∀ o, AllHybrid o → AllHybrid (runEnroll o as) := by
  induction as with
  | nil => intro o h; exact h
  | cons a as ih => intro o h; exact ih _ (enroll_keeps o h _ _ _ _ _ _)

/-- Then no forger, with or without Q, has a device proof accepted on any
device: the classical upgrade window of `upgrade_window` never opens. -/
theorem clean_slate_no_forged_proof (o : Owner) (h : AllHybrid o) (id : Nat) (q : Bool) :
    proofOk o id (.forger q) = false := by
  unfold proofOk
  cases hd : o.devs id with
  | none => rfl
  | some d => simp [h.1]

/-- The Heritage 1.0 start: one onboarding device with hybrid keys. -/
def baselineStart : Owner := ⟨fun i => if i = 0 then some ⟨true, true⟩ else none, true⟩

theorem baselineStart_all_hybrid : AllHybrid baselineStart := by
  refine ⟨rfl, ?_⟩
  intro i d hi
  simp only [baselineStart] at hi
  split at hi
  · cases hi; rfl
  · cases hi

/-- From the Heritage 1.0 start, after any enrolment trace, a forger with Q has no
device proof accepted. -/
theorem clean_start_no_upgrade_window (as : List Att) (id : Nat) (q : Bool) :
    proofOk (runEnroll baselineStart as) id (.forger q) = false :=
  clean_slate_no_forged_proof _ (clean_slate_all_hybrid as _ baselineStart_all_hybrid) id q

end HeritageFormalSecurity.CleanSlate
