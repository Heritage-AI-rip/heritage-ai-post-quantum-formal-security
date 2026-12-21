import HeritageFormalSecurity.PresenceRecording
import HeritageFormalSecurity.AuthorityState
import HeritageFormalSecurity.RekeyCommit

/-!
# P10 in Heritage 1.0: liveness and availability, with its two limits

P10 is proved, with two limits written in its statement:

- (E) the transitional case of the presence design: owners who exist before
  the rule. A device of theirs that holds no check value `v` sends no check-in
  while H does not answer; with no period at K, G uses the 30-day
  default (release window of G).
- (S) an owner with a single enrolled device, lost to a person who knows the
  password: that person can keep the owner present, and with no other device
  the owner cannot revoke it at K (revocation at K).

Outside them, `p10_baseline` covers every case of the models it joins:

- check-in (gesture rule, check value): every gesture with the right password, from any device
  value consistent with the active generation's password, with H answering or
  not; and a wrong password;
- revocation at K: an owner with another enrolled, active device revokes a
  lost device at K, after which its check-ins are refused; H cannot revoke;
- release (G): G opens once the window has passed since the latest of K's two
  records, whatever H does, and an honest delivery is never delayed;
- recovery: owner Level 2 completes from every point of every rotation trace
  (P07, rollback rule RLB).

K down and drand stopped for good are availability assumptions, stated in the
paper with `Availability` and `DrandFallback` (limit 7.6).
-/

namespace HeritageFormalSecurity.Liveness

open HeritageFormalSecurity

/-- A device whose `v` was written for the active generation records D with the
right password, whether H answers or not. -/
theorem current_v_records (ka : PresenceRecording.Ka) (hUp : Bool) :
    PresenceRecording.gesture ka (some ⟨ka.gen, ka.pw⟩) ka.pw hUp = (true, some ⟨ka.gen, ka.pw⟩) := by
  simp [PresenceRecording.gesture, PresenceRecording.kaAccepts]

/-- Every case of one gesture with the right password, for a device value
consistent with the active generation's password: D is recorded and the device
then holds `v` for the active generation; or H does not answer and the device's
`v` is missing (E) or was written for an earlier generation (a password change
made on another device; that device holds the current `v`). -/
theorem checkin_cases (ka : PresenceRecording.Ka) (v : Option PresenceRecording.V) (hUp : Bool)
    (hv : ∀ w, v = some w → w.gen = ka.gen → w.pw = ka.pw) :
    ((PresenceRecording.gesture ka v ka.pw hUp).1 = true ∧
        (PresenceRecording.gesture ka v ka.pw hUp).2 = some ⟨ka.gen, ka.pw⟩) ∨
      (hUp = false ∧ (PresenceRecording.gesture ka v ka.pw hUp).1 = false ∧
        (v = none ∨ ∃ w, v = some w ∧ w.gen ≠ ka.gen)) := by
  cases v with
  | none =>
    cases hUp
    · right; simp [PresenceRecording.gesture, PresenceRecording.verifier]
    · left; simp [PresenceRecording.gesture, PresenceRecording.verifier, PresenceRecording.kaAccepts]
  | some w =>
    by_cases hg : w.gen = ka.gen
    · have hp := hv w rfl hg
      have : w = ⟨ka.gen, ka.pw⟩ := by cases w; simp_all
      subst this
      left; exact ⟨by rw [current_v_records], by rw [current_v_records]⟩
    · have hk : PresenceRecording.kaAccepts ka w.gen = false := by simp [PresenceRecording.kaAccepts, hg]
      cases hUp
      · right
        refine ⟨rfl, ?_, Or.inr ⟨w, rfl, hg⟩⟩
        by_cases ht : ka.pw = w.pw <;> simp [PresenceRecording.gesture, PresenceRecording.verifier, hk, ht]
      · left
        by_cases ht : ka.pw = w.pw <;>
          simp [PresenceRecording.gesture, PresenceRecording.verifier, PresenceRecording.kaAccepts, hg, ht]

/-- P10, outside the two limits E and S: check-ins with the right password
are recorded in every case but the H-silent cases of `checkin_cases`, after
which the device records D without H; a wrong password never records D; an
owner with another enrolled, active device revokes a lost device at K and its
check-ins are then refused, and H cannot revoke; G opens once the window has
passed since K's latest record, whatever H does; G does not delay an honest
delivery when `L_K` does not exceed the ladder and the last direct check-in is
not later than the last generation commit; owner Level 2 can be completed from
every point of every rotation trace when the idealised steps of the rotation
model run, that is when a retried trigger, which a compromised H can withhold
(P07), runs them. -/
theorem p10_baseline :
    (∀ (ka : PresenceRecording.Ka) (v : Option PresenceRecording.V) (hUp : Bool),
        (∀ w, v = some w → w.gen = ka.gen → w.pw = ka.pw) →
        ((PresenceRecording.gesture ka v ka.pw hUp).1 = true ∧
            (PresenceRecording.gesture ka v ka.pw hUp).2 = some ⟨ka.gen, ka.pw⟩) ∨
          (hUp = false ∧ (PresenceRecording.gesture ka v ka.pw hUp).1 = false ∧
            (v = none ∨ ∃ w, v = some w ∧ w.gen ≠ ka.gen))) ∧
    (∀ (ka : PresenceRecording.Ka) (hUp : Bool),
        (PresenceRecording.gesture ka (some ⟨ka.gen, ka.pw⟩) ka.pw hUp).1 = true) ∧
    (∀ (ka : PresenceRecording.Ka) (v : Option PresenceRecording.V) (typed : Nat) (hUp : Bool),
        typed ≠ ka.pw → (∀ w, v = some w → w.gen = ka.gen → w.pw = ka.pw) →
        (PresenceRecording.gesture ka v typed hUp).1 = false) ∧
    (∀ (s : AuthorityState.St) (d t g : Nat), s.active d = true → d ≠ t →
        (AuthorityState.checkin (AuthorityState.revoke s (.device d) t) t g).1 = false ∧
          (AuthorityState.revoke s (.device d) t).active d = true) ∧
    (∀ (s : AuthorityState.St) (t : Nat), AuthorityState.revoke s .server t = s) ∧
    (∀ P gen direct t : Nat,
        max gen direct + PresenceRules.window P ≤ t → PresenceRules.gOpen P gen direct t = true) ∧
    (∀ P gen direct t lad : Nat, direct ≤ gen → PresenceRules.lKA ≤ lad → gen + P + lad ≤ t →
        PresenceRules.gOpen P gen direct t = true) ∧
    (∀ xs : List RekeyCommit.Step,
        (RekeyCommit.attempt (RekeyCommit.run RekeyCommit.start xs)).released =
          (RekeyCommit.run RekeyCommit.start xs).released + 1 ∧
        (RekeyCommit.attempt (RekeyCommit.run RekeyCommit.start xs)).pending = false) := by
  refine ⟨checkin_cases, fun ka hUp => by rw [current_v_records], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PresenceRecording.wrong_password_no_d
  · intro s d t g h hne
    exact ⟨AuthorityState.revoked_refused s d t g h hne, AuthorityState.revoke_keeps_signer s d t h⟩
  · exact AuthorityState.server_revoke_noop
  · intro P gen direct t h
    simp only [PresenceRules.gOpen, PresenceRules.base]
    exact decide_eq_true h
  · exact PresenceRules.g_no_delay
  · intro xs
    exact ⟨(RekeyCommit.rekey_commit_level2 xs).1, (RekeyCommit.rekey_commit_level2 xs).2.1⟩

/-- Limit E is real: a device without `v` sends no check-in while H is silent. -/
theorem limit_earlier_owners (ka : PresenceRecording.Ka) (typed : Nat) :
    (PresenceRecording.gesture ka none typed false).1 = false :=
  PresenceRecording.no_v_h_silent ka typed

/-- Limit S is real: an owner's only device cannot be revoked at K, by H or by
itself. -/
theorem limit_single_device (s : AuthorityState.St) (d : Nat) :
    AuthorityState.revoke s (.device d) d = s ∧ AuthorityState.revoke s .server d = s :=
  ⟨AuthorityState.self_revoke_noop s d, AuthorityState.server_revoke_noop s d⟩

end HeritageFormalSecurity.Liveness
