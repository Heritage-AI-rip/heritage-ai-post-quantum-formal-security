import HeritageFormalSecurity.Baseline
import HeritageFormalSecurity.ReleaseGate
import HeritageFormalSecurity.BeneficiaryIsolation
import HeritageFormalSecurity.PresenceRecording
import HeritageFormalSecurity.AuthorityState
import HeritageFormalSecurity.DeviceLifecycle
import HeritageFormalSecurity.Level2Route
import HeritageFormalSecurity.Level2Wait
import HeritageFormalSecurity.PsweOrder
import HeritageFormalSecurity.Level2Machine
import HeritageFormalSecurity.RekeyCommit
import HeritageFormalSecurity.ReplayFresh
import HeritageFormalSecurity.MinimalSets
import HeritageFormalSecurity.Availability
import HeritageFormalSecurity.FirstPeriod
import HeritageFormalSecurity.CleanSlate
import HeritageFormalSecurity.DrandFallback
import HeritageFormalSecurity.RekeyInterruption

/-!
# Non-vacuity: false variants of the main results, refuted

For each main result, a false variant on the same model: the claim with one
hypothesis dropped or one Heritage 1.0 element removed. Each is stated as a negation and
proved, so the build checks that the models do not prove everything and that
the dropped hypothesis or element is needed. Each theorem names the result it
belongs to.
-/

set_option maxRecDepth 200000

namespace HeritageFormalSecurity.NonVacuity

open HeritageFormalSecurity

/-! ## P01: `RestAndExit.rest_and_exit`, `fg_alone`, `password_alone` -/

/-- With `S_K` leaked as well as a copy of K's database, the guessed password
reaches a target: the Heritage 1.0 condition "`S_K` outside K's database" is needed. -/
theorem nv_rest_storage_key_leak : RestAndExit.safe ⟨false, false, true, true, true, false, false⟩ [] = false := by
  decide

/-- With a classical-only seal still in use, Q reaches a target (hybrid
sealing to the device, hybrid-only grants). -/
theorem nv_rest_classical_suite : ¬ (∀ round guess copyK : Bool,
    RestAndExit.safe ⟨true, round, guess, copyK, false, false, true⟩ [] = true) := by
  intro h; exact absurd (h true true true) (by decide)

/-- `F_g` with `v` reaches the root, so `fg_alone` is not trivially true. -/
theorem nv_fg_alone : RestAndExit.knowsNot (RestAndExit.baseline false false false false)
    [RestAndExit.Atom.fg, RestAndExit.Atom.v] RestAndExit.Atom.kOwner = false := by
  decide

/-! ## P02, P11: `Baseline.baseline_castle` -/

/-- The castle fails with a compromised K: the hypothesis `d ≠ .k` is needed. -/
theorem nv_castle_k : ¬ (∀ (d : AdversaryCases.Dom) (q round : Bool),
    AdversaryCases.reach Baseline.opt true d q round false = false) := by
  intro h; exact absurd (h .k true false) (by decide)

/-- Without hybrid device keys, a compromised H reaches a target under Q. -/
theorem nv_castle_no_hybrid_keys : AdversaryCases.reach ⟨true, false⟩ true .h true false false = true := by
  decide

/-! ## P04: `Baseline.baseline_release_native` -/

/-- A spontaneous owner whose interval equals the window does not hold. The
exact boundary is `s < P + L_KA` (`nv_release_s_boundary`). -/
theorem nv_release_slow_owner :
    ReleaseRules.run Baseline.rel false 30 (PresenceRules.window 30) 3 46 .spontaneous .block ≠ .holds := by
  decide

/-- Without L, an owner who waits for a reminder does not hold against a silent H. -/
theorem nv_release_no_l :
    ReleaseRules.run ReleaseRules.onlyD false 30 (PresenceRules.window 30) 3 20 .prompted .silent ≠ .holds := by
  decide

/-- Native owners only: the PWA-only owner does not hold (limit 7.2). -/
theorem nv_release_pwa :
    ReleaseRules.run Baseline.rel true 30 (PresenceRules.window 30) 3 20 .pwaOnly .block ≠ .holds := by
  decide

/-- With a window equal to the period (no ladder), some reminder of L comes too
late: `every_reminder_in_time` needs `L_KA`. -/
theorem nv_reminders_no_ladder :
    ¬ (∀ c ∈ PresenceRules.reminderDays 30, decide (c < 30) = true) := by
  intro h; exact absurd (h 30 (by decide)) (by decide)

/-! ## P03, P04: `ReleaseGate.gateG_live_owner`, `h_forces_absence` -/

/-- Without a live owner on K's record, G opens: the hypothesis `aliveAt` is
needed. -/
theorem nv_gateG_needs_alive :
    ReleaseGate.grantG false 30 46 [] (fun _ => false) 46 = true := by
  decide

/-- With G, suppressing heartbeats at H no longer forces the absence. -/
theorem nv_forces_absence_under_g :
    ReleaseGate.grantG false 30 46 [10] (fun t => decide (10 ≤ t)) 40 = false := by
  decide

/-! ## P05: `BeneficiaryIsolation.isolation` -/

/-- With a binding that is not honest, a beneficiary reads a package assigned
to another: isolation needs the honest binding (limit 7.3). -/
theorem nv_isolation_needs_binding :
    7 ∈ BeneficiaryIsolation.reads 2
      (BeneficiaryIsolation.kaGrants 0 [⟨7, 1, 0⟩] (fun _ => 2)) := by
  decide

/-! ## P08 to P10: `PresenceRecording`, `AuthorityState`, `DeviceLifecycle` -/

/-- The new password, with `v` current, does record: `old_password_after_change`
needs the old one. -/
theorem nv_new_password_records :
    (PresenceRecording.gesture ⟨2, 7⟩ (some ⟨2, 7⟩) 7 false).1 = true := by
  decide

/-- A check-in from an active device, current generation, is accepted:
`revoked_refused` and `stale_after_new_authority` refuse something real. -/
theorem nv_checkin_accepted :
    (AuthorityState.checkin { active := fun x => x == 1, ownerActive := true, authGen := 3, relGen := 0 } 1 3).1
      = true := by
  decide

/-- Under Q, before hybrid device keys, a forged ticket enrols (`q_before_hybrid_keys_enrolls` as a
concrete row): `server_cannot_enroll` depends on the absence of Q or on hybrid device keys. -/
theorem nv_enroll_q_classical :
    DeviceLifecycle.enrollOk ⟨fun i => if i = 1 then some ⟨true, false⟩ else none, false⟩ 1
      (.forger true) false true true = true := by
  decide

/-- Two different challenges record two check-ins: `one_challenge_once` is about
one challenge. -/
theorem nv_two_challenges :
    (DeviceLifecycle.run ⟨true, [], 0⟩ [.checkin 7, .checkin 8]).recorded = 2 := by
  decide

/-! ## P06: `Level2Route`, `Level2Wait` -/

/-- Without the token the route is closed, so `h_reaches_root` uses it. -/
theorem nv_route_needs_token : Level2Route.rootToday ⟨false, true⟩ true = false := by
  decide

/-- L2W does not close the route once W2 has passed without a direct check-in:
`wait_punctual` needs `t < direct + P`. Key activation on day 0, M on day 30, D on day 10, day 40. -/
theorem nv_wait_after_window :
    Level2Wait.rootWait (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 30 40 false = true := by
  decide

/-- Exact boundary of L2W: closed on day 39, open on day 40. -/
theorem nv_wait_boundary :
    Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 39 = false ∧
      Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 40 = true := by
  decide

/-- L2W with W2 = the period is not G: `var_same_as_g` holds only for the
discarded variant. -/
theorem nv_wait_not_g :
    Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 45 ≠ PresenceRules.gOpen 30 10 10 45 := by
  decide

/-- Distinct dates matter: with a Share A maturity after T_K, L2W open does not
give the root classically, because Share A is still locked. -/
theorem nv_key_change_distinct :
    Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 45 = true ∧
      Level2Wait.rootWait (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 50 45 false = false := by
  decide

/-- Composition: after one interval without D, the composed reach of Heritage 1.0 is
true for a compromised H, so `baseline_owner_root` needs its time hypothesis. -/
theorem nv_owner_root_needs_recent_d :
    Baseline.reachBaseline .h false false 30 (Level2Wait.baseK 10 10 0) 30 40 = true := by
  decide

/-- A D that K did not record does not count: with the last recorded D on day
10 and an H-only check-in on day 35, the route is open on day 40. -/
theorem nv_lost_d :
    Level2Wait.believesInTime 30 35 40 = true ∧
      Level2Wait.rootWait (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 0) 30 40 false = true := by
  decide

/-! ## Exact boundaries -/

/-- `s < P` is sufficient, not necessary: an unprompted owner with interval 45
and period 30 still holds; at 46, the window, they do not
(`Baseline.baseline_spontaneous_iff`). -/
theorem nv_release_s_boundary :
    ReleaseRules.run Baseline.rel false 30 (PresenceRules.window 30) 3 45 .spontaneous .block = .holds ∧
      ReleaseRules.run Baseline.rel false 30 (PresenceRules.window 30) 3 46 .spontaneous .block ≠ .holds := by
  decide

/-- The ladder margin for reminders is 10 days, not 16: with 9 the last
reminder comes too late (`PresenceRules.reminders_need_ten`). -/
theorem nv_reminders_nine : ¬ (∀ c ∈ PresenceRules.reminderDays 30, c < 30 + 9) := by
  intro h; exact absurd (h 39 (by decide)) (by decide)

/-- P01, the Level 2 Share B is now a target: with `S_K` leaked and a copy
of K's database it is derived, so its absence in Heritage 1.0 is not vacuous. -/
theorem nv_shareB2_target :
    RestAndExit.knowsNot ⟨false, false, false, true, true, false, false⟩ [] RestAndExit.Atom.shareB2 = false := by
  decide

/-- Each term of `base_K` moves T_K: with D, release commit or key activation
moved from day 10 to day 20, L2W is closed on day 45 (open with all three on
day 10, `nv_wait_boundary`). -/
theorem nv_baseK_three_terms :
    Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 20 10 10) 45 = false ∧
      Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 20 10) 45 = false ∧
      Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 20) 45 = false ∧
      Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 10 10 10) 45 = true := by
  decide

/-- `m_no_extra_wait` needs `M ≤ activation + W2`: with M beyond it, L2W is
open while the classical root is not. -/
theorem nv_m_extra_wait :
    Level2Wait.waitOpen (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 0 0 0) 40 = true ∧
      Level2Wait.rootWait (Level2Wait.w2Wait (some 30)) (Level2Wait.baseK 0 0 0) 90 40 false = false := by
  decide

/-! ## P06 PSWE: `PsweOrder.pswe_no_split` -/

/-- Without the resume from the journal mark, a PSWE attempt that ends right after the Auth call
splits the owner: `pswe_no_split` needs the journal mark and the resume. -/
theorem nv_pswe_needs_resume :
    PsweOrder.split (PsweOrder.runSteps PsweOrder.start ((PsweOrder.pswe true).take 4)) = true := by
  decide

/-- Without the activation guard (the record that Auth accepted the new
password), a full run whose Auth call
did not apply would activate the new envelope and split the owner. -/
theorem nv_pswe_needs_auth_committed :
    PsweOrder.split { PsweOrder.runSteps PsweOrder.start ((PsweOrder.pswe false).take 4) with env := .new } = true ∧
      PsweOrder.split (PsweOrder.runSteps PsweOrder.start (PsweOrder.pswe false)) = false := by
  decide

/-! ## P07: `RekeyInterruption.runFixed_usable` -/

/-- Without the complete-candidate rule the source order loses usability at one interruption point, so
the trace invariant needs the guarded switch. -/
theorem nv_p07_source : ¬ (∀ k : Nat,
    RekeyInterruption.usable (RekeyInterruption.run RekeyInterruption.start
      ((RekeyInterruption.rekeySource 2).take k)) = true) := by
  intro h; exact absurd (h 2) (by decide)

/-! ## P06 Level 2 machine: `Level2Machine.release_after_tk`, `open_after_m`, `split_only_authDone` -/

/-- K does not read M: with M on day 90, Share B is released on day 40 = T_K,
classically too. Under Q the maturity gives nothing: Share A opens on day 40,
so the classical half of `open_after_m` needs the absence of Q. -/
theorem nv_maturity_q_ignores_m :
    (Level2Machine.run 40 90 false Level2Machine.init [.release 40]).relT = some 40 ∧
      (Level2Machine.run 40 90 true Level2Machine.init [.release 40, .openA 40]).openT = some 40 ∧
      (Level2Machine.run 40 90 false Level2Machine.init [.release 40, .openA 40]).openT = none := by
  decide

/-- The split state is reachable, so `split_only_authDone` and
`authDone_no_end` are about a real state. -/
theorem nv_maturity_split_reachable :
    let s := Level2Machine.run 40 30 false Level2Machine.init [.release 40, .openA 40, .candidate, .mark, .authCall true]
    s.stage = .authDone ∧ s.auth ≠ s.env := by
  decide

/-! ## P07 in Heritage 1.0: `RekeyCommit.rekey_commit_usable` -/

/-- Without the database guard that waits for K's receipt (issued only after
K's activation), a switch right after the Share A registration leaves Level 2
unusable: the guard refuses it. -/
theorem nv_rekey_db_before_ka :
    let s := RekeyCommit.run RekeyCommit.start [.kaStart, .dbPrepare 2, .register 2]
    RekeyCommit.usable { s with dbCurrent := 2, dbCandidate := none } = false ∧
      RekeyCommit.step s (.dbActivate 2) = s := by
  decide

/-- Without one activation per rotation at K, a second (concurrent) activation
leaves the database's generation unserved: K refuses it. -/
theorem nv_rekey_double_activation :
    let s := RekeyCommit.run RekeyCommit.start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2]
    RekeyCommit.usable { s with kaPrev := s.kaActive, kaActive := 3 } = false ∧
      RekeyCommit.step s (.kaActivate 3) = s := by
  decide

/-- Without the rule for Level 2 during a key rotation (K serving only its
active generation while pending), the
state after K's activation is unusable. -/
theorem nv_rekey_needs_rollback_rule :
    let s := RekeyCommit.run RekeyCommit.start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2]
    (s.shares.contains s.dbCurrent && s.dbCurrent == s.kaActive) = false := by
  decide

/-- `level2_ends_rotation` is about a real state: a Level 2 reserved with the
superseded generation while a rotation is pending after K's activation. -/
theorem nv_rekey_level2_during_rotation :
    let s := RekeyCommit.run RekeyCommit.start [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .l2Reserve 1]
    s.pending = true ∧ s.kaActivated = true ∧ s.l2 = some s.dbCurrent ∧ s.dbCurrent = s.kaPrev := by
  decide

/-- `rekey_commit_usable` needs its second case: once K's receipt exists and is
lost before the database applies it, Level 2 is not usable at once, only after
K's refusal with the receipt. -/
theorem nv_rekey_refusal_reachable :
    let s := RekeyCommit.run RekeyCommit.start
      [.kaStart, .dbPrepare 2, .register 2, .kaActivate 2, .kaReceipt 2, .lose]
    RekeyCommit.ready s = false ∧ RekeyCommit.refuses s s.dbCurrent = true := by
  decide

/-! ## P09: `ReplayFresh.nonce_once`, `hybrid_only_genuine` -/

/-- Without hybrid callbacks (classical-only signatures), under Q a forged answer to a
pending request is accepted: `hybrid_only_genuine` needs the hybrid
signature. -/
theorem nv_replay_needs_hybrid_callbacks :
    (ReplayFresh.run true false ReplayFresh.init [.issue 7 1, .deliver ⟨7, 1, 100, false⟩ 10]).accepted
      = [⟨7, 1, 100, false⟩] := by
  decide

/-- Without consuming the nonce, the replayed answer would pass every other
check: `nonce_once` rests on the single use. -/
theorem nv_replay_needs_single_use :
    let s := ReplayFresh.run false true ReplayFresh.init [.issue 7 1, .deliver ⟨7, 1, 100, true⟩ 10]
    ReplayFresh.accepts false true { s with pending := [(7, 1)] } ⟨7, 1, 100, true⟩ 11 = true ∧
      ReplayFresh.step false true s (.deliver ⟨7, 1, 100, true⟩ 11) = s := by
  decide

/-! ## P02: `MinimalSets.no_single_compromise` -/

/-- Without G at K (`o1 = false`), the H host alone reaches a beneficiary key
once the beneficiary round has passed: the single-compromise result needs G. -/
theorem nv_min_sets_needs_g :
    AdversaryCases.benBefore Baseline.opt false ⟨false, true, false, false, false, false, true, false⟩ = true := by
  decide

/-! ## P03, P10: `Availability` -/

/-- A round before the drand shutdown still opens: `drand_halt_holds` needs the
round to be at or after the shutdown. -/
theorem nv_drand_round_before_halt :
    Availability.release (Availability.shareAOpen false true 50 40 45) true true = true := by
  decide

/-- Had K recorded the owner's D of day 50, G would be closed on day 56:
`k_outage_opens_g` comes from the D lost in the outage. -/
theorem nv_k_outage_lost_d :
    PresenceRules.gOpen 30 10 10 56 = true ∧ PresenceRules.gOpen 30 10 50 56 = false := by
  decide

/-! ## P04 first period: `FirstPeriod.first_period_needs_admission` -/

/-- With H's admission, the owner's change from an enrolled, active device does
write the first period: `first_period_needs_admission` needs the admission
withheld. -/
theorem nv_first_period_admitted_change_writes :
    (FirstPeriod.change ⟨none, 0⟩ (.device true true) true 15 0).held = some ⟨15, 1⟩ := by
  decide

/-! ## P11 clean start: `CleanSlate.clean_start_no_upgrade_window` -/

/-- Without the clean start, an owner whose only device registered classical
keys (a history before Heritage 1.0) accepts a forger with Q: `clean_start_no_upgrade_window` needs
the Heritage 1.0 start with a hybrid first device. -/
theorem nv_clean_slate_needs_hybrid_start :
    DeviceLifecycle.proofOk ⟨fun i => if i = 0 then some ⟨true, false⟩ else none, false⟩ 0
      (.forger true) = true := by
  rfl

/-! ## drand stopped for good: `DrandFallback` -/

/-- Under B, H's data and K's side with no round, no guess and no Q reach
nothing; under A the same pair reaches a target: `a_reach_iff` is not B's
formula. The same instance shows that `honest_k_as_running_drand` needs K
honest. -/
theorem nv_archive_a_differs_from_b :
    DrandFallback.reach .A ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
        ⟨true, true, false, false, false, false, false⟩ false = true ∧
      DrandFallback.reach .B ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
        ⟨true, true, false, false, false, false, false⟩ false = false := by
  decide

/-- `d_eq_b_before_stop` needs its condition: a Level 2 seal written after a
recorded stop opens to H's data and K's side with nothing else. -/
theorem nv_archive_d_needs_no_stop_record :
    DrandFallback.reach .D ⟨false, false, false, false⟩ ⟨false, false, false, false⟩
        ⟨true, true, false, false, false, false, false⟩ true = false ∧
      DrandFallback.reach .D ⟨false, false, false, true⟩ ⟨false, false, false, false⟩
        ⟨true, true, false, false, false, false, false⟩ true = true := by
  decide

/-- `dm_covered` needs M published before the stop: with M after it, the same
release seal does not complete. -/
theorem nv_archive_dm_needs_m :
    DrandFallback.delivers .DM true false false 10 0 10 5 true 8 2 20 20 true true true = true ∧
      DrandFallback.delivers .DM true false false 10 0 10 9 true 8 2 20 20 true true true = false := by
  decide

end HeritageFormalSecurity.NonVacuity
