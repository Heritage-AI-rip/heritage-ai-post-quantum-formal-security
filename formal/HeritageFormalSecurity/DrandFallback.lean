import HeritageFormalSecurity.MinimalSets

/-!
# drand stopped for good, options A, B, C, D

Abstract model. The design keeps option B with the beacon
store. The server keeps the verified beacons, with Quicknet's key and chain
hash pinned, of past rounds that ciphertexts target: round M of each key
generation and the round of each release seal that already matured; a row
stays while a ciphertext targets its round. Options A, C, D and DM are
rejected. The paper cites the B theorems (`b_halt_never`,
`b_passed_round_store`, `b_level2_store`); the other options stay as the
record of the comparison.

Construction (A, C, D). A seal s with Share A `A_s` and Share B `B_s` also
carries, at H, `A'_s = AEAD(k_s, A_s)` with `k_s = HKDF(B_s, digest(manifest_s))`.
There is no new key at K: whoever holds `B_s` opens `A'_s`. K never receives
`A'`. K's release of `B_s` for a seal with a registered manifest adds a date
rule: the date is the later of the target round's time and K's record time
plus the interval; while drand runs K also needs a verified beacon at or after
the target; after K has recorded a stop (its latest verified beacon older
than S by its clock), its clock past the date suffices.
- A: every new seal, both purposes.
- C: only seals written after a recorded stop.
- D: release seals, whose `A'` is also time-locked to round M of the owner's
  active key generation; Level 2 seals only after a recorded stop. Seals
  written after a recorded stop carry no M layer.
- DM (a variant of D): D without the rule for seals written after a
  recorded stop: release seals always carry the M layer, Level 2 none.
- B: no second lock; the beacons are kept (beacon store).

Model:
- **Storage.** `rows` (H's data, host or copy): the drand-sealed Share A, `A'`,
  the envelope, the pack wraps. `kAll` (K's side): every current Share B and
  `F_g`, K's clock and K's stop record.
- **Interfaces.** `l2`, `rel`: K's Level 2 gate or release gate passes for a
  request of the adversary, with a recipient key it holds. K then releases
  `B_s` if the date rule allows. In Heritage 1.0, while the owner checks in from a
  native app within the interval, neither passes for an adversary without K
  (L2W, G): the scope of P02 (`MinimalSets`).
- **Time.** Per seal: `beacon` (a verified beacon at or after the target
  exists), `time` (K's clock past the seal's date). `stop`: K's stop record.
-/

namespace HeritageFormalSecurity.DrandFallback

open HeritageFormalSecurity.QuantumCastle

inductive Plan | A | B | C | D | DM
  deriving DecidableEq, Repr

/-- One Share A seal. Its purpose is given apart: `ben = false` for the Level
2 seal (round M of its key generation), `ben = true` for a release seal. -/
structure Seal where
  beacon : Bool
  time : Bool
  /-- Written before the plan was deployed, without a registered manifest. -/
  legacy : Bool
  /-- Written after K recorded a stop. -/
  afterStop : Bool
  deriving DecidableEq, Repr

/-- The seal carries the second lock `A'`. -/
def written : Plan → Bool → Seal → Bool
  | .A, _, s => !s.legacy
  | .B, _, _ => false
  | .C, _, s => !s.legacy && s.afterStop
  | .D, ben, s => !s.legacy && (ben || s.afterStop)
  | .DM, ben, s => !s.legacy && ben

/-- `A'` is also time-locked to round M. -/
def mLayer : Plan → Bool → Seal → Bool
  | .D, ben, s => ben && !s.afterStop
  | .DM, ben, _ => ben
  | _, _, _ => false

structure Who where
  rows : Bool
  kAll : Bool
  q : Bool
  /-- A colluding drand threshold: opens every round early, as Q does. -/
  thr : Bool
  guess : Bool
  l2 : Bool
  rel : Bool
  deriving DecidableEq, Repr

/-- K's date rule for a seal with a registered manifest. -/
def dateOk (p : Plan) (ben : Bool) (s : Seal) (stop : Bool) : Bool :=
  !written p ben s || (s.time && (s.beacon || stop))

/-- `B_s`: at rest at K, or released by K through the gate and the date rule. -/
def shareB (p : Plan) (ben : Bool) (s : Seal) (a : Who) (gate stop : Bool) : Bool :=
  a.kAll || (gate && dateOk p ben s stop)

/-- Share A from H's data: drand (beacon, Q or a threshold), or `A'` opened
with `B_s` once the M layer, if any, is open (`m`: M published). -/
def shareA (p : Plan) (ben m : Bool) (s : Seal) (a : Who) (gate stop : Bool) : Bool :=
  a.rows && (a.q || a.thr || s.beacon ||
    (written p ben s && (!mLayer p ben s || m || a.q || a.thr) && shareB p ben s a gate stop))

/-- Owner root: the envelope with `F_g` and the password, or the Level 2
Share A with its Share B. -/
def ownerRoot (p : Plan) (own : Seal) (a : Who) (stop : Bool) : Bool :=
  a.rows && ((a.kAll && a.guess) ||
    (shareA p false own.beacon own a a.l2 stop && shareB p false own a a.l2 stop))

/-- Beneficiary assets: pack wraps, the release Share A and Share B. -/
def benAssets (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) : Bool :=
  a.rows && shareA p true own.beacon ben a a.rel stop && shareB p true ben a a.rel stop

def reach (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) : Bool :=
  ownerRoot p own a stop || benAssets p own ben a stop

/-- The second lock usable by whoever holds `B_s`. -/
def fb (p : Plan) (ben : Bool) (own s : Seal) (a : Who) : Bool :=
  written p ben s && (!mLayer p ben s || own.beacon || a.q || a.thr)

theorem shareB_closed (p : Plan) (ben : Bool) (s : Seal) (a : Who) (stop : Bool) :
    shareB p ben s a false stop = a.kAll := by simp [shareB]

/-! ## P02 restated -/

/-- In scope (no gate passes for the adversary), under every plan: a target is
reached exactly when the adversary holds H's data and K's side, plus a
guessed password, Q, a drand threshold, a published round, or a usable second
lock on one of the seals. -/
theorem reach_iff (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false) :
    reach p own ben a stop = (a.rows && a.kAll &&
      (a.guess || a.q || a.thr || own.beacon || ben.beacon || fb p false own own a || fb p true own ben a)) := by
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  rcases own with ⟨ob, ot, ol, oa⟩
  rcases ben with ⟨bb, bt, bl, ba⟩
  simp only at h2 hr
  subst h2 hr
  simp only [reach, ownerRoot, benAssets, shareA, shareB_closed, fb]
  cases p <;> simp only [written, mLayer] <;> revert r k q th g ob ol oa bb bl ba <;> decide

/-- B is today's Heritage 1.0, `MinimalSets.baseline_reach_iff`, a round passed read as
"published by drand, or opened by a threshold". -/
theorem b_is_p02 (own ben : Seal) (stop q hh hc k n g th : Bool) :
    reach .B own ben ⟨hc || hh, k, q, th, g, false, false⟩ stop =
      MinimalSets.reachBaselineAlive ⟨q, hh, hc, k, n, g, ben.beacon || th, own.beacon || th⟩ := by
  rw [reach_iff _ _ _ _ _ rfl rfl, MinimalSets.baseline_reach_iff]
  simp only [fb, written, Bool.false_and, Bool.or_false, rows]
  generalize own.beacon = ob; generalize ben.beacon = bb
  revert q hh hc k g th ob bb; decide

/-- A: with the new Level 2 seal (any key generation), H's data and K's side
reach a target with nothing else. -/
theorem a_reach_iff (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false)
    (ho : own.legacy = false) : reach .A own ben a stop = (a.rows && a.kAll) := by
  rw [reach_iff _ _ _ _ _ h2 hr]; simp [fb, written, mLayer, ho]

/-- DM: P02 unchanged, unconditionally. -/
theorem dm_eq_b (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false) :
    reach .DM own ben a stop = reach .B own ben a stop := by
  rw [reach_iff _ _ _ _ _ h2 hr, reach_iff _ _ _ _ _ h2 hr]
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  rcases own with ⟨ob, ot, ol, oa⟩
  rcases ben with ⟨bb, bt, bl, ba⟩
  simp only [fb, written, mLayer]
  decide +revert

/-- D: P02 unchanged for the seals written while no stop is recorded
(the claim for D, with that condition). -/
theorem d_eq_b_before_stop (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false)
    (ho : own.afterStop = false) (hb : ben.afterStop = false) :
    reach .D own ben a stop = reach .B own ben a stop := by
  rw [reach_iff _ _ _ _ _ h2 hr, reach_iff _ _ _ _ _ h2 hr]
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  rcases own with ⟨ob, ot, ol, oa⟩
  rcases ben with ⟨bb, bt, bl, ba⟩
  simp only at ho hb
  subst ho hb
  simp only [fb, written, mLayer]
  decide +revert

/-- D: a seal written after a recorded stop opens to H's data and K's side at
once. K's side writes the stop record, so it can make every later seal such a
seal: for them D is A. -/
theorem d_after_stop (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false)
    (ho : own.afterStop = true) (hl : own.legacy = false) :
    reach .D own ben a stop = (a.rows && a.kAll) := by
  rw [reach_iff _ _ _ _ _ h2 hr]; simp [fb, written, mLayer, ho, hl]

/-- C before a recorded stop is B; after it, for seals written since, it is A. -/
theorem c_before_stop (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false)
    (ho : own.afterStop = false) (hb : ben.afterStop = false) :
    reach .C own ben a stop = reach .B own ben a stop := by
  rw [reach_iff _ _ _ _ _ h2 hr, reach_iff _ _ _ _ _ h2 hr]; simp [fb, written, ho, hb]

theorem c_after_stop (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hr : a.rel = false)
    (ho : own.afterStop = true) (hl : own.legacy = false) :
    reach .C own ben a stop = (a.rows && a.kAll) := by
  rw [reach_iff _ _ _ _ _ h2 hr]; simp [fb, written, mLayer, ho, hl]

/-! ## Single compromises, with drand adversarial (P03) -/

/-- Under every plan, with a colluding drand threshold, Q, a guessed password
and any stop record: without H's data, or without K's side, nothing. -/
theorem single_with_drand (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false)
    (hr : a.rel = false) (h : a.rows = false ∨ a.kAll = false) : reach p own ben a stop = false := by
  rw [reach_iff _ _ _ _ _ h2 hr]; rcases h with h | h <;> simp [h]

/-- K's side alone (no H data) never holds Share A, under every plan, with Q. -/
theorem k_alone_no_shareA (p : Plan) (ben m : Bool) (s : Seal) (a : Who) (gate stop : Bool)
    (h : a.rows = false) : shareA p ben m s a gate stop = false := by simp [shareA, h]

/-! ## With K honest: nothing beyond a running drand -/

theorem honest_k_root (p : Plan) (own : Seal) (a : Who) (stop : Bool) (hk : a.kAll = false)
    (h : ownerRoot p own a stop = true) :
    ownerRoot .B { own with beacon := own.beacon || (stop && own.time) } a stop = true := by
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  rcases own with ⟨ob, ot, ol, oa⟩
  simp only at hk
  subst hk
  revert h
  simp only [ownerRoot, shareA, shareB, dateOk]
  cases p <;> simp only [written, mLayer] <;> revert r q th g l2 ob ot ol oa stop <;> decide

theorem honest_k_ben (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) (hk : a.kAll = false)
    (h : benAssets p own ben a stop = true) :
    benAssets .B { own with beacon := own.beacon || (stop && own.time) }
      { ben with beacon := ben.beacon || (stop && ben.time) } a stop = true := by
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  rcases own with ⟨ob, ot, ol, oa⟩
  rcases ben with ⟨bb, bt, bl, ba⟩
  simp only at hk
  subst hk
  revert h
  simp only [benAssets, shareA, shareB, dateOk]
  cases p <;> simp only [written, mLayer] <;> revert r q th rl ob ot bb bt bl ba stop <;> decide

/-- With K honest, no plan opens anything beyond what drand would open if it
published every round whose date K's clock has passed after a recorded stop.
For any gate, so on the paths of limits 7.3 and 7.4 too. K's record and clock
are honest here: the stop needs S of real silence. -/
theorem honest_k_as_running_drand (p : Plan) (own ben : Seal) (a : Who) (stop : Bool) (hk : a.kAll = false)
    (h : reach p own ben a stop = true) :
    reach .B { own with beacon := own.beacon || (stop && own.time) }
      { ben with beacon := ben.beacon || (stop && ben.time) } a stop = true := by
  simp only [reach, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (honest_k_root p own a stop hk h)
  · exact Or.inr (honest_k_ben p own ben a stop hk h)

/-! ## Legacy and mixed seals under A -/

/-- A Level 2 seal without a registered manifest (key generation not renewed
since A) keeps today's bound for the owner root against H and K. -/
theorem a_legacy_root (own : Seal) (a : Who) (stop : Bool) (h2 : a.l2 = false) (hl : own.legacy = true) :
    ownerRoot .A own a stop = (a.rows && a.kAll && (a.guess || a.q || a.thr || own.beacon)) := by
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  simp only at h2
  subst h2
  rcases own with ⟨ob, ot, ol, oa⟩
  simp only at hl
  subst hl
  simp only [ownerRoot, shareA, shareB_closed, written, mLayer]
  decide +revert

/-- Mixed: a new release seal beside a legacy Level 2 seal. H and K reach the
beneficiary assets at once, the owner root only as today. -/
theorem a_mixed_ben (own ben : Seal) (a : Who) (stop : Bool) (hr : a.rel = false) (hl : ben.legacy = false) :
    benAssets .A own ben a stop = (a.rows && a.kAll) := by
  rcases a with ⟨r, k, q, th, g, l2, rl⟩
  simp only at hr
  subst hr
  rcases own with ⟨ob, ot, ol, oa⟩
  rcases ben with ⟨bb, bt, bl, ba⟩
  simp only at hl
  subst hl
  simp only [benAssets, shareA, shareB_closed, written, mLayer]
  decide +revert

/-! ## H and K compromised at different times -/

/-- Snapshot intrusions: H's data copied at `tH`, K's side copied at `tK`; the
adversary keeps both. `gen t`: the owner's key generation at `t`; `mAt g`: the
round time M of generation `g`; drand stops at `haltAt` if `halted`.
`afterStop`: the generation's Level 2 seal was written after a recorded stop.
The owner root through Level 2. -/
def splitRoot (p : Plan) (gen mAt : Nat → Nat) (halted : Bool) (haltAt tH tK t : Nat) (afterStop : Bool) : Bool :=
  let mg := mAt (gen tH)
  let pub := decide (mg ≤ t) && (!halted || decide (mg < haltAt))
  decide (tH ≤ t) && decide (tK ≤ t) && decide (gen tH = gen tK) &&
    ownerRoot p ⟨pub, decide (mg ≤ t), false, afterStop⟩ ⟨true, true, false, false, false, false, false⟩ afterStop

/-- A: for every key generation, H and K snapshots of that generation, in
either order and with any gap, reach the owner root at the later one, with no
round. -/
theorem split_a_immediate (gen mAt : Nat → Nat) (halted afterStop : Bool) (haltAt tH tK : Nat)
    (hg : gen tH = gen tK) : splitRoot .A gen mAt halted haltAt tH tK (max tH tK) afterStop = true := by
  simp [splitRoot, ownerRoot, shareA, shareB, written, mLayer, hg]; omega

/-- B: only once M of that generation is published. -/
theorem split_b_iff (gen mAt : Nat → Nat) (halted afterStop : Bool) (haltAt tH tK t : Nat) :
    splitRoot .B gen mAt halted haltAt tH tK t afterStop =
      (decide (tH ≤ t) && decide (tK ≤ t) && decide (gen tH = gen tK) &&
        (decide (mAt (gen tH) ≤ t) && (!halted || decide (mAt (gen tH) < haltAt)))) := by
  simp [splitRoot, ownerRoot, shareA, shareB, written]

theorem split_dm_eq_b (gen mAt : Nat → Nat) (halted afterStop : Bool) (haltAt tH tK t : Nat) :
    splitRoot .DM gen mAt halted haltAt tH tK t afterStop = splitRoot .B gen mAt halted haltAt tH tK t afterStop := by
  simp [splitRoot, ownerRoot, shareA, shareB, written]

/-- D: as B for a Level 2 seal written while no stop is recorded; at once for
one written after a recorded stop. -/
theorem split_d_before_stop (gen mAt : Nat → Nat) (halted : Bool) (haltAt tH tK t : Nat) :
    splitRoot .D gen mAt halted haltAt tH tK t false = splitRoot .B gen mAt halted haltAt tH tK t false := by
  simp [splitRoot, ownerRoot, shareA, shareB, written]

theorem split_d_after_stop (gen mAt : Nat → Nat) (halted : Bool) (haltAt tH tK : Nat)
    (hg : gen tH = gen tK) : splitRoot .D gen mAt halted haltAt tH tK (max tH tK) true = true := by
  simp [splitRoot, ownerRoot, shareA, shareB, written, mLayer, hg]; omega

/-- A key renewal between the two intrusions defeats the pair under every plan. -/
theorem split_new_generation (p : Plan) (gen mAt : Nat → Nat) (halted afterStop : Bool) (haltAt tH tK t : Nat)
    (hg : gen tH ≠ gen tK) : splitRoot p gen mAt halted haltAt tH tK t afterStop = false := by
  simp [splitRoot, hg]

/-! ## Availability: when the alternative path completes -/

/-- The legitimate path for one seal (`ben`: release or Level 2) at time `t`,
with K's gate passing on its records as they are (`gate`). The client sealed
to `round`; K recorded the seal at `recT`; `I`: the owner's interval; `mRound`:
M of the generation. drand stops at `haltAt` if `halted`; K records the stop
once its clock `kc` passes `haltAt + S`. H serves `A'` and the sealed Share A
(`hServes`); K is up and honest (`kUp`). `pub r`: a verified beacon of round
`r` exists and is kept. -/
def delivers (p : Plan) (ben legacy afterStop : Bool) (round recT I mRound : Nat) (halted : Bool)
    (haltAt S t kc : Nat) (hServes kUp gate : Bool) : Bool :=
  let pub (r : Nat) : Bool := decide (r ≤ t) && (!halted || decide (r < haltAt))
  let stop : Bool := halted && decide (haltAt + S ≤ kc)
  let s : Seal := ⟨pub round, decide (max round (recT + I) ≤ kc), legacy, afterStop⟩
  hServes && kUp && gate && dateOk p ben s stop &&
    (s.beacon || (written p ben s && (!mLayer p ben s || pub mRound)))

/-- No plan loses a delivery that B makes, for a seal whose target is at least
one interval after K recorded it (an honest client) and with K's clock right. -/
theorem ge_b (p : Plan) (ben legacy afterStop : Bool) (round recT I mRound : Nat) (halted : Bool)
    (haltAt S t : Nat) (hServes kUp gate : Bool) (hc : recT + I ≤ round)
    (h : delivers .B ben legacy afterStop round recT I mRound halted haltAt S t t hServes kUp gate = true) :
    delivers p ben legacy afterStop round recT I mRound halted haltAt S t t hServes kUp gate = true := by
  have hm : max round (recT + I) = round := Nat.max_eq_left hc
  simp only [delivers, dateOk, written, mLayer, hm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨hs, hk⟩, hg⟩, -⟩, hb⟩ := h
  rcases hb with hb | hb
  · refine ⟨⟨⟨⟨hs, hk⟩, hg⟩, ?_⟩, Or.inl hb⟩
    cases p <;> simp_all
  · simp at hb

/-- A: with K up and honest and its clock right, a seal with a registered
manifest completes at its date after a stop, once K has recorded it. -/
theorem a_available (ben afterStop : Bool) (round recT I mRound haltAt S t : Nat)
    (hd : max round (recT + I) ≤ t) (hs : haltAt + S ≤ t) :
    delivers .A ben false afterStop round recT I mRound true haltAt S t t true true true = true := by
  simp [delivers, dateOk, written, mLayer, hd, hs]

/-- The clock rule waits for S of silence: before it, a seal whose round is
after the stop does not complete. -/
theorem stop_waits_S (p : Plan) (ben afterStop : Bool) (round recT I mRound haltAt S t kc : Nat)
    (hServes kUp gate : Bool) (hr : haltAt ≤ round) (hk : kc < haltAt + S) :
    delivers p ben false afterStop round recT I mRound true haltAt S t kc hServes kUp gate = false := by
  have h1 : ¬ round < haltAt := by omega
  have h2 : ¬ haltAt + S ≤ kc := by omega
  cases p <;> cases ben <;> cases afterStop <;> simp [delivers, dateOk, written, mLayer, h1, h2]

/-- B: a seal whose round is at or after the stop never completes. With the
beacon store, a Level 2 seal whose M came before the stop does. -/
theorem b_halt_never (ben : Bool) (round recT I mRound haltAt S t kc : Nat) (hServes kUp gate : Bool)
    (h : haltAt ≤ round) :
    delivers .B ben false false round recT I mRound true haltAt S t kc hServes kUp gate = false := by
  have : ¬ round < haltAt := by omega
  simp [delivers, dateOk, written, this]

/-- B with the beacon store: a seal of either purpose whose round came before
the stop completes, with H serving, K up and K's gate passed. This covers a
release whose round had already passed before the stop and a Level 2 seal of
a generation whose M came before it. -/
theorem b_passed_round_store (ben : Bool) (round recT I mRound haltAt S t kc : Nat)
    (hr : round < haltAt) (ht : round ≤ t) :
    delivers .B ben false false round recT I mRound true haltAt S t kc true true true = true := by
  simp [delivers, dateOk, written, hr, ht]

theorem b_level2_store (round recT I mRound haltAt S t kc : Nat) (hr : round < haltAt) (ht : round ≤ t) :
    delivers .B false false false round recT I mRound true haltAt S t kc true true true = true := by
  simp [delivers, dateOk, written, hr, ht]

/-- Every plan: a seal without a registered manifest is B. -/
theorem legacy_is_b (p : Plan) (ben afterStop : Bool) (round recT I mRound : Nat) (halted : Bool)
    (haltAt S t kc : Nat) (hServes kUp gate : Bool) :
    delivers p ben true afterStop round recT I mRound halted haltAt S t kc hServes kUp gate =
      delivers .B ben true afterStop round recT I mRound halted haltAt S t kc hServes kUp gate := by
  cases p <;> simp [delivers, dateOk, written, mLayer]

/-- C: a seal written before K recorded the stop never completes. -/
theorem c_before_record_never (ben : Bool) (round recT I mRound haltAt S t kc : Nat) (hServes kUp gate : Bool)
    (h : haltAt ≤ round) :
    delivers .C ben false false round recT I mRound true haltAt S t kc hServes kUp gate = false := by
  have : ¬ round < haltAt := by omega
  simp [delivers, dateOk, written, this]

/-- DM and D: a release seal of a generation whose M came before the stop
completes at its date once the stop is recorded. -/
theorem dm_covered (round recT I mRound haltAt S t : Nat) (hm : mRound < haltAt) (hmt : mRound ≤ t)
    (hd : max round (recT + I) ≤ t) (hs : haltAt + S ≤ t) :
    delivers .DM true false false round recT I mRound true haltAt S t t true true true = true ∧
      delivers .D true false false round recT I mRound true haltAt S t t true true true = true := by
  simp [delivers, dateOk, written, mLayer, hm, hmt, hd, hs]

/-- DM and D: a release seal of a generation whose M is at or after the stop,
written before the stop was recorded, never completes. -/
theorem m_after_stop_never (round recT I mRound haltAt S t kc : Nat) (hServes kUp gate : Bool)
    (hm : haltAt ≤ mRound) (h : haltAt ≤ round) :
    delivers .DM true false false round recT I mRound true haltAt S t kc hServes kUp gate = false ∧
      delivers .D true false false round recT I mRound true haltAt S t kc hServes kUp gate = false := by
  have h1 : ¬ round < haltAt := by omega
  have h2 : ¬ mRound < haltAt := by omega
  simp [delivers, dateOk, written, mLayer, h1, h2]

/-- DM: the Level 2 seal is B's (beacon store). -/
theorem dm_level2_is_b (legacy afterStop : Bool) (round recT I mRound : Nat) (halted : Bool)
    (haltAt S t kc : Nat) (hServes kUp gate : Bool) :
    delivers .DM false legacy afterStop round recT I mRound halted haltAt S t kc hServes kUp gate =
      delivers .B false legacy afterStop round recT I mRound halted haltAt S t kc hServes kUp gate := by
  simp [delivers, dateOk, written, mLayer]

/-- D: a seal of either purpose written after the stop was recorded completes
at its date. This is the rule DM drops. -/
theorem d_after_record_covered (ben : Bool) (round recT I mRound haltAt S t : Nat)
    (hd : max round (recT + I) ≤ t) (hs : haltAt + S ≤ t) :
    delivers .D ben false true round recT I mRound true haltAt S t t true true true = true := by
  cases ben <;> simp [delivers, dateOk, written, mLayer, hd, hs]

end HeritageFormalSecurity.DrandFallback
