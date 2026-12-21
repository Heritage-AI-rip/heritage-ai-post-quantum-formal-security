import HeritageFormalSecurity.RekeyHold

/-!
# Hold rules: the grant trigger under G, presence, the device-free tail

Sections 1 to 6: drafts of a revised form of the hold rules, then its three
amendments. Section 7: the decided form, the hold rules and the device-free
tail. Section 8: check-ins during a rotation, the check-in rule at K amended
with the presence rule: the decided form becomes `gstep .always`.

Base: `RekeyHold`, rule `fixed`. Its K decision
`kTerminate` is the decision of the revised Part 2, from K's records
only, also from the safety hold: abort before K's activation; rollback after it
without K's record of the database switch; once that is recorded, K's receipt, then H's switch
and commit (completion on the active generation). Its `hApply` is the revised
form: H applies the receipt only, bound to the rotation, idempotent.

This module adds, on K's clock:
- `lastK`: the last presence K recorded, G's base (time source of G);
- `tried`: the owner's last check-in attempt, recorded by K or not;
- `dlv`: the first beneficiary grant K commits.

Events: a step of `RekeyHold` under `fixed`; the owner's direct check-in (D);
the grant trigger (K's grant step with presence, under G, window `w` = P + L_KA);
the Level 2 trigger (one owner attempt under L2W, window `w2` = W2); the third
trigger of amendment 2, the owner's key operation from an
active device (section 6).

Three presence rules at K, for a request of an active device of the owner
other than the rotation's own (D, and the third trigger of section 6):
- `code`: the deployed code. K's recording of a direct check-in records D only
  while K's head is active. K's head
  is a pending rotation from the factor's consumption
  and held on a hold, so D is refused during a pending or held
  rotation. H also refuses check-ins on a held head.
- `timeOnly`: amendment 1 with K's generation check
  unchanged. K records D on a pending or held head, but D names an authority
  generation that must equal K's active one, and K's
  active generation moves to the candidate at K's activation. The device names
  the generation H serves.
- `always`: amendment 1 in full: K records D on a pending or held head for the
  owner's unfinished rotation, also when it names the superseded generation
  between K's activation and H's switch.

Not modelled: H's Worker and H's grant admission (the trigger needs them to call
K on a held head); the activation term of L2W; the Auth password (the revised
Part 1 by phase); identities and authority (every step is authorized).
-/

namespace HeritageFormalSecurity.HoldGrant

open HeritageFormalSecurity.RekeyCommit
open HeritageFormalSecurity.RekeyHold

inductive Presence
  | code
  | timeOnly
  | always
  deriving DecidableEq, Repr

structure GSt where
  h : HSt
  lastK : Nat
  tried : Nat
  dlv : Option Nat
  deriving DecidableEq, Repr

structure Par where
  /-- G's window, P + L_KA. -/
  w : Nat
  /-- The window of L2W, W2 = P. -/
  w2 : Nat
  deriving Repr

inductive Ev
  | h (x : HStep)
  /-- The owner's direct check-in at K, at K-time `t`. -/
  | checkin (t : Nat)
  /-- K's grant step with presence at `t`: G, then K's decision on a pending or
  held rotation, then the grant on K's active generation. -/
  | grant (t : Nat)
  /-- One owner Level 2 attempt at `t`, L2W at K. -/
  | level2 (t : Nat)
  /-- The third trigger (amendment 2): an owner key operation that
  K's candidate reservation accepts with an active device binding. -/
  | keyop (t : Nat)
  deriving DecidableEq, Repr

def gOpen (p : Par) (s : GSt) (t : Nat) : Bool := decide (s.lastK + p.w ≤ t)

def waitOpen (p : Par) (s : GSt) (t : Nat) : Bool := decide (s.lastK + p.w2 ≤ t)

/-- K grants only on its active generation, with no rotation pending, on the
generation H names (H's current one). -/
def grantable (h : HSt) : Bool := !h.b.pending && h.b.kaActive == h.b.dbCurrent

/-- K refuses the request of an active device other than the rotation's own. -/
def refusesDev : Presence → St → Bool
  | .code, b => b.pending
  | .timeOnly, b => b.dbCurrent != b.kaActive
  | .always, _ => false

def gstep (m : Presence) (p : Par) (s : GSt) : Ev → GSt
  | .h x => { s with h := hstep .fixed s.h x }
  | .checkin t =>
      if refusesDev m s.h.b then { s with tried := max s.tried t }
      else { s with tried := max s.tried t, lastK := max s.lastK t }
  | .grant t =>
      if gOpen p s t then
        let h1 := hstep .fixed s.h .terminate
        if grantable h1 && s.dlv.isNone then { s with h := h1, dlv := some t }
        else { s with h := h1 }
      else s
  | .level2 t => if waitOpen p s t then { s with h := attemptH s.h } else s
  | .keyop _ =>
      if refusesDev m s.h.b then s
      else { s with h := hstep .fixed (endRot s.h) (.base .kaStart) }

def grun (m : Presence) (p : Par) (s : GSt) : List Ev → GSt
  | [] => s
  | e :: es => grun m p (gstep m p s e) es

def gstart : GSt := ⟨hstart, 0, 0, none⟩

/-! ## Invariant -/

theorem hi_terminate (s : HSt) (h : HI s) : HI (hstep .fixed s .terminate) :=
  hi_step .fixed s .terminate h

theorem hi_hApply (s : HSt) (h : HI s) : HI (hApply s) := by
  simpa [hstep] using hi_step .fixed s .hApply h

theorem hi_attemptH (s : HSt) (h : HI s) : HI (attemptH s) := by
  simp only [attemptH]
  split
  · exact hi_hApply _ (hi_step _ _ _ (hi_step _ _ _ h))
  · exact hi_hApply _ (hi_step _ _ _ (hi_step _ _ _ (hi_hApply _ (hi_step _ _ _ h))))

theorem hi_endRot (s : HSt) (h : HI s) : HI (endRot s) :=
  hi_step _ _ _ (hi_hApply _ (hi_terminate _ h))

theorem hi_gstep (m : Presence) (p : Par) (s : GSt) (e : Ev) (h : HI s.h) :
    HI (gstep m p s e).h := by
  cases e with
  | h x => exact hi_step _ _ _ h
  | checkin t => simp only [gstep]; split <;> exact h
  | grant t =>
      simp only [gstep]; split
      · split <;> exact hi_terminate _ h
      · exact h
  | level2 t =>
      simp only [gstep]; split
      · exact hi_attemptH _ h
      · exact h
  | keyop t =>
      simp only [gstep]; split
      · exact h
      · exact hi_step _ _ _ (hi_endRot _ h)

theorem hi_grun (m : Presence) (p : Par) (es : List Ev) :
    ∀ s : GSt, HI s.h → HI (grun m p s es).h := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (hi_gstep m p s e h)

theorem hi_greach (m : Presence) (p : Par) (es : List Ev) : HI (grun m p gstart es).h :=
  hi_grun m p es gstart hi_start

/-! ## 1. The grant trigger releases nothing and waits for G -/

theorem terminate_released (s : HSt) :
    (hstep .fixed s .terminate).b.released = s.b.released := by
  simp only [hstep, lift, kTerminate]
  repeat' split
  all_goals rfl

/-- The grant trigger never releases the Level 2 Share B. -/
theorem grant_no_share_b (m : Presence) (p : Par) (s : GSt) (t : Nat) :
    (gstep m p s (.grant t)).h.b.released = s.h.b.released := by
  simp only [gstep]
  split
  · split <;> exact terminate_released _
  · rfl

/-- Before G, the trigger does nothing: no decision on the rotation, no grant. -/
theorem grant_closed_inert (m : Presence) (p : Par) (s : GSt) (t : Nat) (ht : t < s.lastK + p.w) :
    gstep m p s (.grant t) = s := by
  simp [gstep, gOpen, Nat.not_le.mpr ht]

theorem level2_closed_inert (m : Presence) (p : Par) (s : GSt) (t : Nat) (ht : t < s.lastK + p.w2) :
    gstep m p s (.level2 t) = s := by
  simp [gstep, waitOpen, Nat.not_le.mpr ht]

/-- Two triggers under the owner lock: the second finds the rotation decided and
changes nothing more. -/
theorem terminate_idem (s : HSt) :
    hstep .fixed (hstep .fixed s .terminate) .terminate = hstep .fixed s .terminate := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  cases p <;> cases ka <;> cases ha <;> simp [hstep, lift, kTerminate]

/-! ## 2. The grant trigger ends a held or pending rotation and delivers -/

/-- The owner is silent: G opens; K decides the rotation; if K's outcome is the
completion and H has not switched, K's grant refuses with K's receipt, H applies
it and commits, and the grant is called again. -/
def grantEnd (m : Presence) (p : Par) (s : GSt) (t : Nat) : GSt :=
  let g1 := gstep m p s (.grant t)
  let g2 := { g1 with h := hApply g1.h }
  let g3 := { g2 with h := hstep .fixed g2.h (.base (.commit g2.h.b.kaActive)) }
  gstep m p g3 (.grant t)

theorem terminate_idle (s : HSt) (h : s.b.pending = false) : hstep .fixed s .terminate = s := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  simp only at h; subst h
  simp [hstep, lift, kTerminate]

theorem grant_open (m : Presence) (p : Par) (s : GSt) (t : Nat) (hg : s.lastK + p.w ≤ t) :
    (gstep m p s (.grant t)).h = hstep .fixed s.h .terminate ∧
      (gstep m p s (.grant t)).lastK = s.lastK ∧
      ((gstep m p s (.grant t)).dlv = s.dlv ∨ (gstep m p s (.grant t)).dlv = some t) := by
  simp only [gstep, gOpen, hg, decide_true, ite_true]
  split <;> simp

/-- Revised Part 2 with the grant trigger, from every point of every trace
(rotations, holds placed by H at any time, Part 1 steps, Level 2 at any point,
check-ins): once G is open, the grant trigger ends the rotation, H's head
returns to current, the stores agree, the Level 2 Share B is not released,
and the grant is committed at `t`. -/
theorem grant_trigger_delivers (m : Presence) (p : Par) (s : GSt) (t : Nat) (hi : HI s.h)
    (hg : s.lastK + p.w ≤ t) (hd : s.dlv = none) :
    (grantEnd m p s t).dlv = some t ∧ (grantEnd m p s t).h.held = none ∧
      (grantEnd m p s t).h.b.pending = false ∧
      (grantEnd m p s t).h.b.dbCurrent = (grantEnd m p s t).h.b.kaActive ∧
      (grantEnd m p s t).h.b.released = s.h.b.released := by
  obtain ⟨h1, hl, hdl⟩ := grant_open m p s t hg
  obtain ⟨hr, hp, hc, hh⟩ := endRot_of_hi s.h hi
  have hd1 : (gstep m p s (.grant t)).dlv = none ∨ (gstep m p s (.grant t)).dlv = some t := by
    rcases hdl with e | e <;> simp [e, hd]
  simp only [grantEnd]
  generalize gstep m p s (.grant t) = g1 at h1 hl hd1 ⊢
  rcases g1 with ⟨h1v, l1, tr1, d1⟩
  simp only at h1 hl hd1 ⊢
  subst h1 hl
  have h3 : hstep .fixed (hApply (hstep .fixed s.h .terminate))
      (.base (.commit (hApply (hstep .fixed s.h .terminate)).b.kaActive)) = endRot s.h := rfl
  rw [h3]
  have hgr : grantable (endRot s.h) = true := by simp [grantable, hp, hc]
  simp only [gstep, gOpen, hg, decide_true, ite_true, terminate_idle _ hp, hgr, Bool.true_and]
  rcases hd1 with rfl | rfl <;> simp [hh, hp, hc, hr]

theorem grant_trigger_reach (m : Presence) (p : Par) (es : List Ev) (t : Nat)
    (hg : (grun m p gstart es).lastK + p.w ≤ t) (hd : (grun m p gstart es).dlv = none) :
    (grantEnd m p (grun m p gstart es) t).dlv = some t ∧
      (grantEnd m p (grun m p gstart es) t).h.held = none ∧
      (grantEnd m p (grun m p gstart es) t).h.b.pending = false :=
  let r := grant_trigger_delivers m p _ t (hi_greach m p es) hg hd
  ⟨r.1, r.2.1, r.2.2.1⟩

/-- The Level 2 trigger under L2W (`RekeyHold.rekey_hold_level2`, now behind L2W). -/
theorem level2_trigger_ends (m : Presence) (p : Par) (s : GSt) (t : Nat) (hi : HI s.h)
    (hk : s.lastK + p.w2 ≤ t) :
    (gstep m p s (.level2 t)).h.b.released = s.h.b.released + 1 ∧
      (gstep m p s (.level2 t)).h.b.pending = false ∧
      (gstep m p s (.level2 t)).h.held = none := by
  have := attemptH_of_hi s.h hi
  simp only [gstep, waitOpen, decide_eq_true hk, ite_true]
  exact ⟨this.1, this.2.1, this.2.2.2⟩

/-! ## 3. Presence during a held or pending rotation -/

/-- In the deployed code K refuses the owner's D while a rotation is pending or held. -/
theorem code_refuses_presence (p : Par) (s : GSt) (t : Nat) (h : s.h.b.pending = true) :
    (gstep .code p s (.checkin t)).lastK = s.lastK := by
  simp [gstep, refusesDev, h]

/-- With the code's presence rule, the grant trigger releases a living owner:
a rotation starts, H holds it, the owner checks in on days 5 and 9 (K refuses
both), and on day 10 G opens on the last recorded presence (day 0): K ends the
rotation and grants, one day after the owner's last check-in, with a window of
10 days. With K recording D, the same trace grants nothing. -/
theorem code_releases_live_owner :
    let es := [Ev.h (.base .kaStart), .h .hold, .checkin 5, .checkin 9, .grant 10]
    let p : Par := ⟨10, 8⟩
    (grun .code p gstart es).dlv = some 10 ∧ (grun .code p gstart es).tried = 9 ∧
      (grun .always p gstart es).dlv = none := by
  decide

/-- With K recording D during the rotation, the owner's attempts never exceed
K's base. -/
theorem always_tried_le (p : Par) (es : List Ev) :
    ∀ s : GSt, s.tried ≤ s.lastK → (grun .always p s es).tried ≤ (grun .always p s es).lastK := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih =>
      intro s h
      apply ih
      cases e <;> simp only [gstep, refusesDev] <;> (repeat' split) <;> simp_all <;> omega

/-- With K recording D during the rotation, a grant comes at least one window
after every check-in the owner attempted before it. -/
theorem always_no_release_while_checking_in (p : Par) (es : List Ev) (t : Nat)
    (hd : (grun .always p gstart es).dlv = none)
    (hg : (gstep .always p (grun .always p gstart es) (.grant t)).dlv = some t) :
    (grun .always p gstart es).tried + p.w ≤ t := by
  have hle := always_tried_le p es gstart (by simp [gstart])
  generalize grun .always p gstart es = s at hle hd hg
  by_cases ho : s.lastK + p.w ≤ t
  · omega
  · simp [gstep, gOpen, ho] at hg; simp_all

/-- The other side: an owner who checks in keeps both triggers closed, so a
hold that no device of the owner can end lasts while the owner checks in. The
owner's exit is then Level 2, W2 after the last check-in. -/
theorem checkin_closes_triggers (p : Par) (s : GSt) (t t' : Nat) (hw : p.w2 ≤ p.w)
    (ht : t' < t + p.w2) :
    gstep .always p (gstep .always p s (.checkin t)) (.grant t') =
        gstep .always p s (.checkin t) ∧
      gstep .always p (gstep .always p s (.checkin t)) (.level2 t') =
        gstep .always p s (.checkin t) := by
  have hl : t ≤ (gstep .always p s (.checkin t)).lastK := by
    simp [gstep, refusesDev]; exact Nat.le_max_right _ _
  exact ⟨grant_closed_inert _ _ _ _ (by omega), level2_closed_inert _ _ _ _ (by omega)⟩

/-! ## 4. The tail after the positive, without the attempt's device -/

/-- After K's activation, K records the database switch on H's readback (the
candidate registered with its Share A) and its own activation record, H switches
with that receipt and commits. No step of the attempt's device, no release. -/
theorem tail_device_free (b : St) (h : Inv b) (hk : b.kaActivated = true) (hh : b.kaHAct = false)
    (hc : b.dbCandidate = some b.kaActive) (hs : b.shares.contains b.kaActive = true) :
    (run b [.kaReceipt b.kaActive, .dbActivate b.kaActive, .commit b.kaActive]).pending = false ∧
      (run b [.kaReceipt b.kaActive, .dbActivate b.kaActive, .commit b.kaActive]).dbCurrent =
        b.kaActive ∧
      (run b [.kaReceipt b.kaActive, .dbActivate b.kaActive, .commit b.kaActive]).kaActive =
        b.kaActive ∧
      (run b [.kaReceipt b.kaActive, .dbActivate b.kaActive, .commit b.kaActive]).released =
        b.released := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := h
  simp only at hk hh hc hs hph
  subst hk hh hc
  obtain ⟨hp, -, -, -⟩ := hph
  subst hp
  have hs' : act ∈ sh := by simpa using hs
  simp [run, step, hs']

/-! ## Examples -/

/-- The owner dies after K recorded the database switch; the receipt was lost and
H holds the rotation. G opens: K's grant refuses with K's receipt (H has not
switched), H applies it and commits, and the grant is committed. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart
      [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
       .h (.base (.kaActivate 2)), .h (.base (.kaReceipt 2)), .h (.base .lose), .h .hold]
    (gstep .always p s (.grant 10)).dlv = none ∧ (grantEnd .always p s 10).dlv = some 10 ∧
      (grantEnd .always p s 10).h.b.dbCurrent = 2 ∧ (grantEnd .always p s 10).h.held = none := by
  decide

/-- The owner dies before K's activation, with the rotation held: the first
grant aborts the rotation and is committed in the same K transaction. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart
      [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h .hold]
    (gstep .always p s (.grant 10)).dlv = some 10 ∧
      (gstep .always p s (.grant 10)).h.b.pending = false ∧
      (gstep .always p s (.grant 10)).h.b.dbCurrent = 1 := by
  decide

/-! ## 5. Four traces against the revised form

Four traces, in the model. Each theorem names the trace it answers. -/

/-- Trace 1: a Level 2 reservation on a held head keeps the hold and releases
nothing. -/
theorem reserve_keeps_hold (s : HSt) (g : Nat) :
    (hstep .fixed s (.base (.l2Reserve g))).held = s.held ∧
      (hstep .fixed s (.base (.l2Reserve g))).b.released = s.b.released := by
  refine ⟨?_, only_commit_releases .fixed s _ (by simp)⟩
  simp [hstep, hSide, isReserve, lift]

/-- Trace 1, the race between the lost device A and the enrolled device B: once
K's abort is recorded under the owner lock, the lost attempt's later K steps,
its switch and its commit change nothing. Who may call the abort (B, not A's
candidate key) is not modelled. -/
theorem abort_closes_rotation (b : St) (h : Inv b) (hp : b.pending = true)
    (hk : b.kaActivated = false) (n : Nat) :
    run (kTerminate b) [.kaActivate n, .kaReceipt n, .dbActivate n, .commit n] = kTerminate b := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := h
  simp only at hp hk hph
  subst hp hk
  cases ha <;> simp only at hph
  obtain ⟨-, hr⟩ := hph
  subst hr
  simp [kTerminate, run, step]

/-- In every state of the invariant, a receipt exists only once K has recorded
the database switch. -/
theorem rcpt_needs_hact (b : St) (h : Inv b) (n : Nat) (hr : b.rcpt = some n) :
    b.kaActivated = true ∧ b.kaHAct = true := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := h
  simp only at hr hph ⊢
  cases ka <;> cases ha <;> simp_all

/-- Trace 2: H's generation moves only on a receipt that K issues after it has
recorded the database switch. K's activation alone gives H no switch authority.
-/
theorem switch_needs_hact (r : Rule) (s : HSt) (x : HStep) (h : HI s)
    (hd : (hstep r s x).b.dbCurrent ≠ s.b.dbCurrent) : s.b.kaHAct = true := by
  cases hk : s.b.kaHAct with
  | true => rfl
  | false =>
  exfalso
  have hr : s.b.rcpt = none := by
    cases hr : s.b.rcpt with
    | none => rfl
    | some n => have := (rcpt_needs_hact s.b h.1 n hr).2; simp_all
  apply hd
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, rc, rel⟩, ep, held⟩
  simp only at hr; subst hr
  cases x with
  | base y =>
      cases y <;> simp only [hstep, lift, step, l2End] <;> (repeat' split) <;> simp_all
  | hold => simp only [hstep]; split <;> rfl
  | resume => simp only [hstep]; split <;> rfl
  | terminate => simp only [hstep, lift, kTerminate]; (repeat' split) <;> simp_all
  | hApply =>
      simp only [hstep, hApply, applyRcpt]; (repeat' split) <;> simp_all

/-- Trace 2, corrected: if K's rollback wins the owner lock
before K records the database switch, the tail honors it. K's record, H's switch
and H's commit for that candidate change nothing. -/
theorem tail_honors_rollback (b : St) (h : Inv b) (hk : b.kaActivated = true)
    (hh : b.kaHAct = false) (n : Nat) :
    run (kTerminate b) [.kaReceipt n, .dbActivate n, .commit n] = kTerminate b := by
  rcases b with ⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩
  obtain ⟨-, -, -, hph⟩ := h
  simp only at hk hh hph
  subst hk hh
  obtain ⟨hp, -, -, hr⟩ := hph
  subst hp hr
  simp [kTerminate, run, step]

/-- The other order: once K has recorded the database switch, K's decision is
the completion on the active generation, never a rollback. -/
theorem hact_no_rollback (b : St) (hh : b.kaHAct = true) :
    (kTerminate b).kaActive = b.kaActive := by
  simp only [kTerminate]; (repeat' split) <;> simp_all

/-- Trace 2 in the model. K activates; H tries to switch on the
activation alone (no receipt: nothing happens); the grant trigger wins the lock
before K records the database switch; K rolls back and the grant is committed on
the old generation; the late record, switch and commit change nothing. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart
      [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
       .h (.base (.kaActivate 2)), .h (.base (.dbActivate 2)), .grant 10,
       .h (.base (.kaReceipt 2)), .h (.base (.dbActivate 2)), .h (.base (.commit 2))]
    s.dlv = some 10 ∧ s.h.b.dbCurrent = 1 ∧ s.h.b.kaActive = 1 ∧ s.h.b.pending = false := by
  decide

/-- Trace 3: replaying an outcome receipt reconciles at most that rotation. It
commits no grant, releases no Share B, moves no base, and a second replay changes
nothing. -/
theorem replay_no_grant_no_release (m : Presence) (p : Par) (s : GSt) :
    (gstep m p s (.h .hApply)).dlv = s.dlv ∧ (gstep m p s (.h .hApply)).lastK = s.lastK ∧
      (gstep m p s (.h .hApply)).h.b.released = s.h.b.released ∧
      gstep m p (gstep m p s (.h .hApply)) (.h .hApply) = gstep m p s (.h .hApply) := by
  refine ⟨rfl, rfl, only_commit_releases .fixed s.h _ (by simp), ?_⟩
  simp [gstep, hstep, hApply_idem]

/-- Only the grant trigger commits a grant. -/
theorem dlv_only_grant (m : Presence) (p : Par) (s : GSt) (e : Ev) (he : ∀ t, e ≠ .grant t) :
    (gstep m p s e).dlv = s.dlv := by
  cases e with
  | grant t => exact absurd rfl (he t)
  | h x => rfl
  | checkin t => simp only [gstep]; split <;> rfl
  | level2 t => simp only [gstep]; split <;> rfl
  | keyop t => simp only [gstep]; split <;> rfl

/-- Trace 4, first counterexample. The owner keeps checking in and no
trigger comes at or after W2 from K's last recorded presence; no device and no
H step. -/
def fed (p : Par) : GSt → List Ev → Bool
  | _, [] => true
  | s, .checkin t :: es => fed p (gstep .always p s (.checkin t)) es
  | s, .grant t :: es => decide (t < s.lastK + p.w2) && fed p s es
  | s, .level2 t :: es => decide (t < s.lastK + p.w2) && fed p s es
  | _, .h _ :: _ => false
  | _, .keyop _ :: _ => false

/-- Trace 4, first counterexample, proved: with an honest H and an owner who
keeps checking in, a hold that
no device of the owner ends (held at an Auth phase, journal lost) persists as
long as the owner checks in within W2. Progress needs an eligible trigger. -/
theorem hold_persists_while_fed (p : Par) (hw : p.w2 ≤ p.w) (es : List Ev) :
    ∀ s : GSt, fed p s es = true → (grun .always p s es).h = s.h := by
  induction es with
  | nil => intro s _; rfl
  | cons e es ih =>
      intro s hf
      cases e with
      | h x => simp [fed] at hf
      | keyop t => simp [fed] at hf
      | checkin t =>
          simp only [fed] at hf
          simp only [grun]
          rw [ih _ hf]
          simp only [gstep]; split <;> rfl
      | grant t =>
          simp only [fed, Bool.and_eq_true, decide_eq_true_eq] at hf
          simp only [grun, grant_closed_inert _ _ _ _ (by omega : t < s.lastK + p.w)]
          exact ih s hf.2
      | level2 t =>
          simp only [fed, Bool.and_eq_true, decide_eq_true_eq] at hf
          simp only [grun, level2_closed_inert _ _ _ _ hf.1]
          exact ih s hf.2

/-- The counterexample is reachable: a Level 1 rotation held before K's
activation, the owner checking in every 7 days, triggers refused; the hold is
still there. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h .hold]
    let es := [Ev.checkin 7, .grant 14, .level2 14, .checkin 14, .grant 21, .level2 21]
    fed p s es = true ∧ (grun .always p s es).h.held = some 1 ∧
      (grun .always p s es).h.b.pending = true := by
  decide

/-- Trace 4, second counterexample, with the correction: the device is lost on
an unheld pending rotation after K's activation. A grant trigger that covers a
pending rotation with or without a hold rolls it back and commits the grant. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart
      [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
       .h (.base (.kaActivate 2))]
    s.h.held = none ∧ s.h.b.pending = true ∧ (gstep .always p s (.grant 10)).dlv = some 10 ∧
      (gstep .always p s (.grant 10)).h.b.pending = false ∧
      (gstep .always p s (.grant 10)).h.b.dbCurrent = 1 := by
  decide

/-! ## 6. Three amendments

Amendment 1 changes the check-in rule at K: K records D on a pending or held head, time only.
Amendment 2 adds the third trigger, the owner's key operation. Amendment 3
applies the triggers to a rotation stalled without a hold. The verdict on the
grant trigger is given for each presence rule. -/

/-- Amendment 1 records only the time: a check-in changes neither the rotation,
nor a grant. -/
theorem checkin_time_only (m : Presence) (p : Par) (s : GSt) (t : Nat) :
    (gstep m p s (.checkin t)).h = s.h ∧ (gstep m p s (.checkin t)).dlv = s.dlv := by
  simp only [gstep]; split <;> exact ⟨rfl, rfl⟩

/-- With amendment 1 in full, every check-in moves G's base, whatever the
rotation's state: G behaves as with no rotation. -/
theorem always_checkin_base (p : Par) (s : GSt) (t : Nat) :
    (gstep .always p s (.checkin t)).lastK = max s.lastK t := by
  simp [gstep, refusesDev]

/-- The grant trigger without the change to the check-in rule (`code`), with amendment 1 as
written (`timeOnly`), and with amendment 1 in full (`always`). The owner is
alive and checks in on days 5 and 9; the window is 10 days.
- Held before K's activation: `code` releases on day 10; `timeOnly` and
  `always` do not.
- Held after K's activation: `code` and `timeOnly` release on day 10 (the
  device names the generation H serves, K's active generation is the
  candidate's, D is stale); `always` does not. -/
theorem grant_trigger_by_presence :
    let p : Par := ⟨10, 8⟩
    let pre := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2))]
    let late := [Ev.h .hold, .checkin 5, .checkin 9, .grant 10]
    let before := pre ++ late
    let after := pre ++ Ev.h (.base (.kaActivate 2)) :: late
    (grun .code p gstart before).dlv = some 10 ∧ (grun .timeOnly p gstart before).dlv = none ∧
      (grun .always p gstart before).dlv = none ∧
      (grun .code p gstart after).dlv = some 10 ∧ (grun .timeOnly p gstart after).dlv = some 10 ∧
      (grun .always p gstart after).dlv = none := by
  decide

/-- With amendment 1 as written, K refuses the other devices' D from K's
activation until H's switch. -/
theorem timeOnly_refuses_after_activation (p : Par) (s : GSt) (t : Nat) (hi : HI s.h)
    (hk : s.h.b.kaActivated = true) (hh : s.h.b.kaHAct = false) :
    (gstep .timeOnly p s (.checkin t)).lastK = s.lastK := by
  have hd := (no_hact_not_switched s.h.b hi.1 hk hh).2
  have : refusesDev .timeOnly s.h.b = true := by simp [refusesDev, hd]
  simp [gstep, this]

/-- The third trigger (amendment 2): K ends the held or stalled rotation by its
own record in the same transaction (abort, rollback or completion), and the new
rotation starts. H's head leaves the hold, the stores agree at the new start,
no grant, no release, G's base unchanged. -/
theorem keyop_ends (m : Presence) (p : Par) (s : GSt) (t : Nat) (hi : HI s.h)
    (hr : refusesDev m s.h.b = false) :
    (gstep m p s (.keyop t)).h.held = none ∧ (gstep m p s (.keyop t)).h.b.pending = true ∧
      (gstep m p s (.keyop t)).h.b.kaActivated = false ∧
      (gstep m p s (.keyop t)).h.b.dbCurrent = (gstep m p s (.keyop t)).h.b.kaActive ∧
      (gstep m p s (.keyop t)).h.b.released = s.h.b.released ∧
      (gstep m p s (.keyop t)).dlv = s.dlv ∧ (gstep m p s (.keyop t)).lastK = s.lastK := by
  obtain ⟨hrel, hp, hc, hh⟩ := endRot_of_hi s.h hi
  have hg : gstep m p s (.keyop t) = { s with h := hstep .fixed (endRot s.h) (.base .kaStart) } := by
    simp [gstep, hr]
  rw [hg]
  generalize endRot s.h = e at hrel hp hc hh
  rcases e with ⟨⟨p', ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  simp only at hrel hp hc hh ⊢
  subst hp hh
  simp [hstep, lift, step, hc, hrel]

/-- The order inside the third trigger: if K decides the held rotation before
its compare-and-swap on the expected generation, a device naming the generation
H serves passes after an abort or a rollback. Only the completion case needs
K's receipt first. -/
theorem decide_then_cas (s : HSt) (h : HI s) (hh : s.b.kaHAct = false) :
    (kTerminate s.b).kaActive = s.b.dbCurrent := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  obtain ⟨⟨-, -, -, hph⟩, -⟩ := h
  simp only at hh hph ⊢
  subst hh
  cases ka <;> simp only at hph
  · obtain ⟨hd, -⟩ := hph; subst hd
    cases p <;> simp [kTerminate]
  · obtain ⟨hp, -, hd, -⟩ := hph; subst hp hd
    simp [kTerminate]

/-- Trace 4, first counterexample, with the amendments: an owner who keeps checking in holds an active
device, and ends the hold with the third trigger at any time. -/
theorem fed_then_keyop (p : Par) (hw : p.w2 ≤ p.w) (es : List Ev) (s : GSt) (t : Nat)
    (hi : HI s.h) (hf : fed p s es = true) :
    (gstep .always p (grun .always p s es) (.keyop t)).h.held = none ∧
      (gstep .always p (grun .always p s es) (.keyop t)).h.b.released = s.h.b.released := by
  have he := hold_persists_while_fed p hw es s hf
  have hi' : HI (grun .always p s es).h := he ▸ hi
  obtain ⟨h1, -, -, -, h5, -, -⟩ := keyop_ends .always p _ t hi' rfl
  exact ⟨h1, by rw [h5, he]⟩

/-- Amendment 3: a rotation stalled without a hold after K's activation (the
device lost). The third trigger rolls it back and starts the new rotation. -/
example :
    let p : Par := ⟨10, 8⟩
    let s := grun .always p gstart
      [.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
       .h (.base (.kaActivate 2))]
    let k := gstep .always p s (.keyop 3)
    s.h.held = none ∧ k.h.b.kaActive = 1 ∧ k.h.b.dbCurrent = 1 ∧ k.h.b.pending = true ∧
      k.h.b.kaActivated = false ∧ k.dlv = none := by
  decide

/-! ## 7. The hold rules and the device-free tail, as decided

- presence: the check-in rule at K as decided at this stage (`code`): K refuses D on a pending or held head;
- the grant trigger under G for a Level 1 rotation is not in force until
  check-ins during a rotation are decided (section 8): K's grant keeps refusing on that head;
- the Level 2 trigger under L2W (`attemptH`);
- the third trigger with the key-operation rule: K decides the held or stalled rotation
  before its compare-and-swap on the expected generation; in the completion case
  K refuses with its receipt, H switches and commits, and the device retries
  (`endRot`, then the new rotation);
- Part 1 by phase and by device (`deviceReconcile`, `deviceStep`).

The Auth phase is a parameter of Part 1, not a state of `RekeyCommit`: the effect
of the Auth password on the owner (the split) is modelled for PSWE in
`PsweClosure`, section 7. -/

def holdStep (p : Par) (s : GSt) : Ev → GSt
  | .h x => { s with h := hstep .fixed s.h x }
  | .checkin t => gstep .code p s (.checkin t)
  | .grant t =>
      if gOpen p s t && grantable s.h && s.dlv.isNone then { s with dlv := some t } else s
  | .level2 t => gstep .code p s (.level2 t)
  | .keyop _ => { s with h := hstep .fixed (endRot s.h) (.base .kaStart) }

def holdRun (p : Par) (s : GSt) : List Ev → GSt
  | [] => s
  | e :: es => holdRun p (holdStep p s e) es

theorem hi_holdStep (p : Par) (s : GSt) (e : Ev) (h : HI s.h) : HI (holdStep p s e).h := by
  cases e with
  | h x => exact hi_step _ _ _ h
  | checkin t => exact hi_gstep .code p s _ h
  | grant t => simp only [holdStep]; split <;> exact h
  | level2 t => exact hi_gstep .code p s _ h
  | keyop t => exact hi_step _ _ _ (hi_endRot _ h)

theorem hi_holdRun (p : Par) (es : List Ev) : ∀ s : GSt, HI s.h → HI (holdRun p s es).h := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (hi_holdStep p s e h)

theorem hi_holdReach (p : Par) (es : List Ev) : HI (holdRun p gstart es).h :=
  hi_holdRun p es gstart hi_start

/-- `rekey_commit_usable` with holds: every trace of the hold model, with any
number of rotations, holds placed by H at any time, reconciliations,
terminations and Level 2 steps, leaves Level 2 usable at K. -/
theorem hold_usable (r : Rule) (xs : List HStep) : usable (hrun r hstart xs).b = true :=
  inv_usable _ (hi_reach r xs).1

/-- The same for every trace of the hold rules (check-ins, the grant, the Level 2
and the third trigger included). -/
theorem hold_rules_usable (p : Par) (es : List Ev) : usable (holdRun p gstart es).h.b = true :=
  inv_usable _ (hi_holdReach p es).1

/-- From every point of every trace of the hold rules (`hi_holdReach`), held or not,
stalled or not, one Level 2 that L2W accepts releases the Level 2 Share B once,
ends the rotation and the hold, and leaves the two stores on one generation. -/
theorem hold_level2 (p : Par) (s : GSt) (t : Nat) (hi : HI s.h) (hk : s.lastK + p.w2 ≤ t) :
    (holdStep p s (.level2 t)).h.b.released = s.h.b.released + 1 ∧
      (holdStep p s (.level2 t)).h.b.pending = false ∧ (holdStep p s (.level2 t)).h.held = none ∧
      (holdStep p s (.level2 t)).h.b.dbCurrent = (holdStep p s (.level2 t)).h.b.kaActive := by
  have h := attemptH_of_hi s.h hi
  simp only [holdStep, gstep, waitOpen, decide_eq_true hk, ite_true]
  exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- The grant trigger for a Level 1 rotation is not in force: on a pending or
held head K's grant refuses and changes nothing. -/
theorem hold_grant_refused (p : Par) (s : GSt) (t : Nat) (hp : s.h.b.pending = true) :
    holdStep p s (.grant t) = s := by
  simp [holdStep, grantable, hp]

/-- The grant never decides a rotation and never releases the Level 2 Share B. -/
theorem hold_grant_keeps_rotation (p : Par) (s : GSt) (t : Nat) :
    (holdStep p s (.grant t)).h = s.h := by
  simp only [holdStep]; split <;> rfl

/-- The third trigger with the key-operation rule, from every point of every trace: K ends the
held or stalled rotation (abort, rollback, or completion after its receipt),
the new rotation starts with the stores on one generation, H's head leaves the
hold; no grant, no release, G's base unchanged. -/
theorem hold_keyop_ends (p : Par) (s : GSt) (t : Nat) (hi : HI s.h) :
    (holdStep p s (.keyop t)).h.held = none ∧ (holdStep p s (.keyop t)).h.b.pending = true ∧
      (holdStep p s (.keyop t)).h.b.kaActivated = false ∧
      (holdStep p s (.keyop t)).h.b.dbCurrent = (holdStep p s (.keyop t)).h.b.kaActive ∧
      (holdStep p s (.keyop t)).h.b.released = s.h.b.released ∧
      (holdStep p s (.keyop t)).dlv = s.dlv ∧ (holdStep p s (.keyop t)).lastK = s.lastK := by
  have e : holdStep p s (.keyop t) = gstep .always p s (.keyop t) := by
    simp [holdStep, gstep, refusesDev]
  rw [e]; exact keyop_ends .always p s t hi rfl

/-- Events that need no act of the owner: the Worker's grant, and check-ins
(of devices K refuses on that head). -/
def silent : Ev → Bool
  | .grant _ | .checkin _ => true
  | _ => false

/-- Declared limit of the hold rules without check-ins during a rotation: a Level 1 rotation pending or
held at the owner's death keeps the beneficiaries blocked. Grants and check-ins
change neither the rotation, nor the delivery, nor G's base. -/
theorem hold_blocks (p : Par) (es : List Ev) (s : GSt) (hp : s.h.b.pending = true)
    (hs : es.all silent = true) :
    (holdRun p s es).h = s.h ∧ (holdRun p s es).dlv = s.dlv ∧ (holdRun p s es).lastK = s.lastK := by
  induction es generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have h1 : (holdStep p s e).h = s.h ∧ (holdStep p s e).dlv = s.dlv ∧
        (holdStep p s e).lastK = s.lastK := by
      cases e with
      | grant t => rw [hold_grant_refused p s t hp]; exact ⟨rfl, rfl, rfl⟩
      | checkin t => simp [holdStep, gstep, refusesDev, hp]
      | _ => simp [silent] at hs
    obtain ⟨a, b, c⟩ := ih (holdStep p s e) (by rw [h1.1]; exact hp) hs.2
    exact ⟨a.trans h1.1, b.trans h1.2.1, c.trans h1.2.2⟩

/-! ### Part 1 by phase and by device -/

/-- The rotation's Auth phase before K's activation. -/
inductive APh
  /-- Before the step that requires the Auth change: no Auth call made (PSWE order). -/
  | pre
  /-- At the step that requires the Auth change: the Auth call may have taken. -/
  | acr
  /-- The record that Auth accepted the new password. -/
  | acd
  deriving DecidableEq, Repr

/-- The device that finds the hold at the unlock, with the password step-up. -/
inductive Dev
  /-- A, the rotation's own device, with or without the matching journal. -/
  | own (journal : Bool)
  /-- B, another enrolled device: it cannot drive A's candidate. -/
  | other
  deriving DecidableEq, Repr

/-- What the device proved about the Auth password. -/
inductive Proof
  | none
  /-- The proved positive (PSWE closure). -/
  | pos
  /-- The proved negative: A's own, or B's check-value verifier of the active generation. -/
  | neg
  deriving DecidableEq, Repr

inductive P1
  | abort
  | resume
  | stays
  deriving DecidableEq, Repr

/-- Part 1 as decided. `act`: K's activation recorded. -/
def deviceReconcile (act : Bool) (a : APh) (d : Dev) (pf : Proof) : P1 :=
  match act, d, a, pf with
  | true, .own _, _, _ => .resume
  | true, .other, _, _ => .stays
  | false, .own _, .pre, _ => .abort
  | false, .own true, _, .neg => .abort
  | false, .own true, _, _ => .resume
  | false, .other, .pre, _ => .abort
  | false, .other, .acr, .neg => .abort
  | false, _, _, _ => .stays

/-- The device's act on H's held head: an abort is K's abort under the owner
lock with the abort cleanup (`endRot`); a resume is K's reconcile receipt. -/
def deviceStep (a : APh) (d : Dev) (pf : Proof) (s : HSt) : HSt :=
  if s.held.isNone then s
  else match deviceReconcile s.b.kaActivated a d pf with
    | .abort => endRot s
    | .resume => hstep .fixed s .resume
    | .stays => s

theorem hi_deviceStep (a : APh) (d : Dev) (pf : Proof) (s : HSt) (h : HI s) :
    HI (deviceStep a d pf s) := by
  simp only [deviceStep]
  split
  · exact h
  · split
    · exact hi_endRot _ h
    · exact hi_step _ _ _ h
    · exact h

/-- A device aborts only before K's activation (so K's decision is an abort,
never a rollback), and only before the Auth call or with the proved negative:
no device's abort leaves the Auth password changed. -/
theorem device_abort_safe (act : Bool) (a : APh) (d : Dev) (pf : Proof)
    (h : deviceReconcile act a d pf = .abort) : act = false ∧ (a = .pre ∨ pf = .neg) := by
  cases act <;> cases a <;> rcases d with ⟨_ | _⟩ | _ <;> cases pf <;> simp_all [deviceReconcile]

/-- B never drives A's candidate: it never resumes, from the record that Auth accepted the new password on, it
never aborts, and after K's activation it leaves the hold to the triggers. -/
theorem other_device_rules (act : Bool) (a : APh) (pf : Proof) :
    deviceReconcile act a .other pf ≠ .resume ∧ deviceReconcile act .acd .other pf = .stays ∧
      deviceReconcile true a .other pf = .stays := by
  cases act <;> cases a <;> cases pf <;> simp [deviceReconcile]

/-- A without the journal, after the Auth call: the hold stays, and the
triggers end it. -/
theorem no_journal_hold_stays (a : APh) (pf : Proof) (ha : a ≠ .pre) :
    deviceReconcile false a (.own false) pf = .stays := by
  cases a <;> cases pf <;> simp_all [deviceReconcile]

/-- An abort of Part 1 ends the rotation and the hold, with the stores on one
generation and no release. -/
theorem device_abort_ends (a : APh) (d : Dev) (pf : Proof) (s : HSt) (h : HI s)
    (hh : s.held.isSome = true) (ha : deviceReconcile s.b.kaActivated a d pf = .abort) :
    (deviceStep a d pf s).held = none ∧ (deviceStep a d pf s).b.pending = false ∧
      (deviceStep a d pf s).b.dbCurrent = (deviceStep a d pf s).b.kaActive ∧
      (deviceStep a d pf s).b.released = s.b.released := by
  have hn : s.held.isNone = false := by cases hs : s.held <;> simp_all
  have e : deviceStep a d pf s = endRot s := by simp [deviceStep, hn, ha]
  obtain ⟨h1, h2, h3, h4⟩ := endRot_of_hi s h
  rw [e]; exact ⟨h4, h2, h3, h1⟩

/-! ### Examples of the hold rules -/

/-- A Level 1 rotation held after K's activation; the owner is silent (dead).
The Worker's grant on days 10, 20 and 100 delivers nothing: the declared limit
without check-ins during a rotation. -/
example :
    let p : Par := ⟨10, 8⟩
    let es := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
      .h (.base (.kaActivate 2)), .h .hold, .grant 10, .grant 20, .grant 100]
    (holdRun p gstart es).dlv = none ∧ (holdRun p gstart es).h.held.isSome = true := by
  decide

/-- The same rotation ended by the owner's Level 2 under L2W (a rollback): the
hold ends, Share B is released once, and then the grant delivers. -/
example :
    let p : Par := ⟨10, 8⟩
    let es := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
      .h (.base (.kaActivate 2)), .h .hold, .level2 8, .grant 10]
    (holdRun p gstart es).dlv = some 10 ∧ (holdRun p gstart es).h.held = none ∧
      (holdRun p gstart es).h.b.kaActive = 1 ∧ (holdRun p gstart es).h.b.released = 1 := by
  decide

/-- The third trigger with the key-operation rule in the completion case: K recorded
the database switch before the hold. K refuses with its receipt, H switches and
commits, and the new password change starts on generation 2. -/
example :
    let p : Par := ⟨10, 8⟩
    let es := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
      .h (.base (.kaActivate 2)), .h (.base (.kaReceipt 2)), .h .hold, .keyop 3]
    let s := holdRun p gstart es
    s.h.held = none ∧ s.h.b.kaActive = 2 ∧ s.h.b.dbCurrent = 2 ∧ s.h.b.pending = true ∧
      s.dlv = none := by
  decide

/-- Part 1 on B before the Auth call: B aborts; H's head leaves the hold, the
stores stay on generation 1. -/
example :
    let s := hrun .fixed hstart [.base .kaStart, .base (.dbPrepare 2), .base (.register 2), .hold]
    let s' := deviceStep .pre .other .none s
    s.held.isSome = true ∧ s'.held = none ∧ s'.b.pending = false ∧ s'.b.kaActive = 1 ∧
      s'.b.dbCurrent = 1 := by
  decide

/-! ## 8. Check-ins during a rotation

The check-in rule at K amended with the presence rule. K records a direct
check-in, time only, also on a head with a pending rotation or on safety hold. D names
the active generation; during the owner's unfinished rotation, from K's
activation of its candidate to the rotation's end, K also accepts the
superseded generation, from an active device binding. So the grant trigger under
G is in force for Level 1 rotations, and the limit of section 7
at the owner's death is withdrawn.

The decided form is `gstep .always`: D recorded on every head
(`presence_accepts_served`, under the named-generation rule), the grant trigger, the Level 2 trigger under
L2W, and the third trigger with the key-operation rule (`keyop_ends` with `refusesDev .always`
false). -/

/-- The presence rule: the generations K accepts in D. -/
def presenceAccepts (b : St) (g : Nat) : Bool :=
  g == b.kaActive || (b.pending && b.kaActivated && g == b.kaPrev)

/-- With the presence rule, a device that names the generation H serves is accepted at every
reachable point: before K's activation, between it and H's switch, after the
switch, and between rotations. So, if every device names the generation H serves
(the named-generation rule, check 11 of the release design), the presence rule records every D: the rule `always`. -/
theorem presence_accepts_served (s : HSt) (h : HI s) : presenceAccepts s.b s.b.dbCurrent = true := by
  rcases s with ⟨⟨p, ka, ha, act, prev, cur, cand, sh, l, r, rel⟩, ep, held⟩
  obtain ⟨⟨-, -, -, hph⟩, -⟩ := h
  simp only [presenceAccepts] at hph ⊢
  cases ka <;> cases ha <;> simp only at hph
  · obtain ⟨hd, -⟩ := hph; simp [hd]
  · obtain ⟨hp, -, hd, -⟩ := hph; simp [hp, hd]
  · obtain ⟨hp, -, hd | ⟨hd, -⟩⟩ := hph <;> simp [hp, hd]

/-- Once the rotation has ended, the superseded generation is stale again: K
accepts only its active generation (check value). -/
theorem presence_stale_after_end (b : St) (g : Nat) (hp : b.pending = false) :
    presenceAccepts b g = (g == b.kaActive) := by
  simp [presenceAccepts, hp]

/-- Every trace of check-ins during a rotation leaves Level 2 usable at K. -/
theorem full_presence_usable (p : Par) (es : List Ev) : usable (grun .always p gstart es).h.b = true :=
  inv_usable _ (hi_greach .always p es).1

/-- The limit of section 7 is withdrawn: a Level 1 rotation held after K's
activation, the owner silent (dead). On day 10 G opens, K rolls the rotation
back in the grant's transaction, the grant is committed, and H applies K's
outcome and leaves the hold; under the hold rules alone the grant stayed refused. With check-ins on days 5 and 9 the same grant is
refused (`grant_trigger_by_presence`, rule `always`). -/
theorem silent_owner_released :
    let p : Par := ⟨10, 8⟩
    let es := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
      .h (.base (.kaActivate 2)), .h .hold, .grant 10, .h .hApply]
    (grun .always p gstart es).dlv = some 10 ∧ (grun .always p gstart es).h.held = none ∧
      (grun .always p gstart es).h.b.pending = false ∧
      (grun .always p gstart es).h.b.kaActive = 1 ∧
      (grun .always p gstart es).h.b.released = 0 ∧
      (holdRun p gstart es).dlv = none := by
  decide

/-- A check-in that names the superseded generation between K's activation and
H's switch is accepted under the presence rule and moves G's base; the grant on day 12 is then
refused, the rotation unchanged. -/
example :
    let p : Par := ⟨10, 8⟩
    let es := [Ev.h (.base .kaStart), .h (.base (.dbPrepare 2)), .h (.base (.register 2)),
      .h (.base (.kaActivate 2)), .h .hold]
    let s := grun .always p gstart es
    presenceAccepts s.h.b 1 = true ∧ presenceAccepts s.h.b 2 = true ∧
      (grun .always p s [.checkin 5, .grant 12]).dlv = none ∧
      (grun .always p s [.checkin 5, .grant 12]).h = s.h := by
  decide

end HeritageFormalSecurity.HoldGrant
