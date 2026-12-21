import HeritageFormalSecurity.ReleaseGate

/-!
# G, D and L: three pieces against a compromised server

Abstract model:
- G: the KA refuses a release until a window `W` has passed since the last
  check-in it recorded;
- D: a check-in sent also directly to the KA, which only records it; G then
  counts from the later of the two records;
- L: a reminder the native app schedules on the device, `a` days before the
  period `P` ends.

The model runs in cycles. A cycle starts at the last check-in the KA
recorded (day 0) and ends at the owner's next recorded check-in, or when H
obtains the assets. Each recorded check-in starts an identical cycle, so a
case holds when its cycles hold.
- `bothBase`: the cycle starts at a check-in accepted on both sides: a new
  generation, Share A resealed to day `P`. Otherwise (D only, H refusing)
  the generation is old and Share A is taken as already open.
- `lD`: L is rescheduled also after a check-in the KA alone recorded.

Facts of the deployed design: no reminder before the due
date; the Share A round is the period only; the native app shows a refused
check-in; H serves the PWA's code.
-/

namespace HeritageFormalSecurity.ReleaseRules

open HeritageFormalSecurity.ReleaseGate

inductive Owner | spontaneous | prompted | pwaOnly
  deriving DecidableEq, Repr

inductive Mode | silent | block
  deriving DecidableEq, Repr

/-- `falls d seen`: H obtains the assets on day `d` of the cycle; `seen`: the
owner saw a refused check-in before. -/
inductive Out | holds | falls (day : Nat) (seen : Bool)
  deriving DecidableEq, Repr

def native : Owner → Bool
  | .pwaOnly => false | _ => true

structure Opts where
  g : Bool
  d : Bool
  l : Bool
  lD : Bool
  deriving DecidableEq, Repr

/-- One cycle. `s`: the spontaneous owner's interval. -/
def cycle (o : Opts) (q : Bool) (P W a s : Nat) (w : Owner) (m : Mode) (bothBase : Bool) : Out :=
  let shareA := if q then 0 else if bothBase then P else 0
  let e := max shareA (if o.g || o.d then W else 0)
  let rem := o.l && native w && (bothBase || o.lD)
  let att : Option Nat :=
    match w with
    | .spontaneous => some s
    | .prompted => if rem then some (P - a) else none
    | .pwaOnly => some s
  let recd := match m with
    | .silent => true
    | .block => o.d && native w
  match att with
  | none => .falls e false
  | some c => if c < e then (if recd then .holds else .falls e (native w)) else .falls e false

/-- A case: the first cycle starts at a check-in accepted on both sides; if it
holds while H blocks, the next one starts at a D-only record. -/
def run (o : Opts) (q : Bool) (P W a s : Nat) (w : Owner) (m : Mode) : Out :=
  match m, cycle o q P W a s w m true with
  | .block, .holds => cycle o q P W a s w m false
  | _, r => r

/-! ## The case table, with the defaults -/

/-- Period 30, local reminder 3 days before, spontaneous check-in every 20
days, window equal to the signed period. -/
def t67 (o : Opts) (q : Bool) (w : Owner) (m : Mode) : Out := run o q 30 30 3 20 w m

def today : Opts := ⟨false, false, false, false⟩
def onlyG : Opts := ⟨true, false, false, false⟩
def onlyL : Opts := ⟨false, false, true, true⟩
def onlyD : Opts := ⟨true, true, false, false⟩
def dl : Opts := ⟨true, true, true, true⟩

/-- Row: native, spontaneous, H blocks. Under Q "at 0" nothing is seen,
because H does not need to wait. -/
theorem row_spontaneous_block :
    (t67 today false .spontaneous .block, t67 today true .spontaneous .block) = (.falls 30 true, .falls 0 false) ∧
    (t67 onlyG false .spontaneous .block, t67 onlyG true .spontaneous .block) = (.falls 30 true, .falls 30 true) ∧
    (t67 onlyL false .spontaneous .block, t67 onlyL true .spontaneous .block) = (.falls 30 true, .falls 0 false) ∧
    (t67 onlyD false .spontaneous .block, t67 onlyD true .spontaneous .block) = (.holds, .holds) ∧
    (t67 dl false .spontaneous .block, t67 dl true .spontaneous .block) = (.holds, .holds) := by decide

theorem row_spontaneous_silent :
    (t67 today false .spontaneous .silent, t67 today true .spontaneous .silent) = (.holds, .falls 0 false) ∧
    (t67 onlyG false .spontaneous .silent, t67 onlyG true .spontaneous .silent) = (.holds, .holds) ∧
    (t67 onlyL false .spontaneous .silent, t67 onlyL true .spontaneous .silent) = (.holds, .falls 0 false) ∧
    (t67 onlyD false .spontaneous .silent, t67 onlyD true .spontaneous .silent) = (.holds, .holds) ∧
    (t67 dl false .spontaneous .silent, t67 dl true .spontaneous .silent) = (.holds, .holds) := by decide

theorem row_prompted_silent :
    (t67 today false .prompted .silent, t67 today true .prompted .silent) = (.falls 30 false, .falls 0 false) ∧
    (t67 onlyG false .prompted .silent, t67 onlyG true .prompted .silent) = (.falls 30 false, .falls 30 false) ∧
    (t67 onlyL false .prompted .silent, t67 onlyL true .prompted .silent) = (.holds, .falls 0 false) ∧
    (t67 onlyD false .prompted .silent, t67 onlyD true .prompted .silent) = (.falls 30 false, .falls 30 false) ∧
    (t67 dl false .prompted .silent, t67 dl true .prompted .silent) = (.holds, .holds) := by decide

theorem row_prompted_block :
    (t67 today false .prompted .block, t67 today true .prompted .block) = (.falls 30 false, .falls 0 false) ∧
    (t67 onlyG false .prompted .block, t67 onlyG true .prompted .block) = (.falls 30 false, .falls 30 false) ∧
    (t67 onlyL false .prompted .block, t67 onlyL true .prompted .block) = (.falls 30 true, .falls 0 false) ∧
    (t67 onlyD false .prompted .block, t67 onlyD true .prompted .block) = (.falls 30 false, .falls 30 false) ∧
    (t67 dl false .prompted .block, t67 dl true .prompted .block) = (.holds, .holds) := by decide

/-- PWA only, H blocking: G sets the day to 30 under Q; L and D add nothing. -/
theorem row_pwa :
    (t67 today false .pwaOnly .block, t67 today true .pwaOnly .block) = (.falls 30 false, .falls 0 false) ∧
    (t67 onlyG false .pwaOnly .block, t67 onlyG true .pwaOnly .block) = (.falls 30 false, .falls 30 false) ∧
    t67 dl false .pwaOnly .block = t67 onlyG false .pwaOnly .block ∧
    t67 dl true .pwaOnly .block = t67 onlyG true .pwaOnly .block := by decide

/-! ## Two further points -/

/-- (a) G with the 15-day constant guarantees 15 days. With period 30, under
Q, the local reminder at day 27 comes too late, even with D and L. -/
theorem constant_window_too_short :
    run dl true 30 15 3 20 .prompted .silent = .falls 15 false ∧
      run dl true 30 30 3 20 .prompted .silent = .holds := by decide

/-- (a'), found by the model: with the constant, D also fails classically
once H blocks, for an owner who checks in spontaneously every 20 days: after
a D-only record the old Share A is open, and 15 < 20. -/
theorem constant_window_breaks_d :
    run dl false 30 15 3 20 .spontaneous .block = .falls 15 false ∧
      run dl false 30 30 3 20 .spontaneous .block = .holds := by decide

/-- (b) L must be rescheduled also after a check-in the KA alone recorded;
otherwise, once H blocks, the owner who waits for reminders gets none. -/
theorem l_reschedule_after_d :
    run ⟨true, true, true, false⟩ false 30 30 3 20 .prompted .block = .falls 30 false ∧
      run ⟨true, true, true, true⟩ false 30 30 3 20 .prompted .block = .holds := by decide

/-! ## General results -/

/-- D + L on top of G, window equal to the signed period, L rescheduled after
every recorded check-in, reminder at least a day before: every native owner
who answers reminders holds, in both modes, classically and under Q. -/
theorem dl_holds_prompted (q : Bool) (P a s : Nat) (m : Mode) (ha : 1 ≤ a) (haP : a ≤ P) :
    run dl q P P a s .prompted m = .holds := by
  have h : P - a < P := by omega
  cases q <;> cases m <;> simp [run, cycle, dl, native, h]

/-- The same for a spontaneous native owner whose interval is shorter than the
period. -/
theorem dl_holds_spontaneous (q : Bool) (P a s : Nat) (m : Mode) (hs : s < P) :
    run dl q P P a s .spontaneous m = .holds := by
  cases q <;> cases m <;> simp [run, cycle, dl, native, hs]

/-- G never refuses an honest release when the window is not longer than the
period. Every release needs the Share A of the active generation, whose round
is `P` after the last check-in `g`; with every KA record at or before `g`, the
gate is open whenever the time-lock is. -/
theorem g_never_refuses_honest (P W g t : Nat) (hb : List Nat) (sup : Nat → Bool)
    (hs : ∀ x ∈ hb, x ≤ g) (ht : g + P ≤ t) (hW : W ≤ P) :
    grantG false P W hb sup t = true := by
  have h1 : latest hb t ≤ g := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    exact hs x (List.mem_filter.mp hx).1
  have h2 : latest (accepted hb sup) t ≤ g := by
    unfold latest
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro x hx
    simp only [accepted, List.mem_filter] at hx
    exact hs x hx.1.1
  simp [grantG, grantToday, shareAOpen]
  omega

/-- With D, a record later than the last generation (a check-in H refused,
for instance in an outage) delays an honest release until that record plus
`W`, and no further: from then on the gate is open. -/
theorem d_delay_bounded (P W d t : Nat) (hb : List Nat) (sup : Nat → Bool)
    (hs : ∀ x ∈ hb, x ≤ d) (ht : d + P ≤ t) (hW : W ≤ P) :
    grantG false P W hb sup t = true :=
  g_never_refuses_honest P W d t hb sup hs ht hW

end HeritageFormalSecurity.ReleaseRules
