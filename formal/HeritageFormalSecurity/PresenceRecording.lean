import HeritageFormalSecurity.PresenceRules

/-!
# Release window of G, check-in order, gesture rule and check value

Abstract model. Time in days.

- Release window of G: the window uses the KA's current period; the base gives only the time.
  With no period at the KA, the default of 30 days applies. The
  check runs inside the begin and the commit transaction. While the KA time is
  below the latest time the KA recorded for the owner, both refuse.
- Check-in order: in each entry, the presence gesture, then D, then any blocking read from H.
- Gesture rule: D attests the gesture: a tap and a password checked on the device.
- Check value: the device check value `v` is bound to the owner's authority generation
  `g`. D signs `g` (check-in challenge). The KA refuses a D whose `g` is not the active
  generation, and names the active one in a signed answer. The app then marks
  `v` stale and checks the password once with the existing verifier, which
  passes through H; on success it rewrites `v` for the active generation.

Passwords are modelled by an identifier; the active generation and its
password are the KA's state.
-/

namespace HeritageFormalSecurity.PresenceRecording

open HeritageFormalSecurity.PresenceRules

/-! ## Release window of G: the KA's current period, the 30-day default, the clock mark -/

/-- The period the release window uses: the KA's current one, or 30 days if it holds none. -/
def period (ka : Option Nat) : Nat := ka.getD 30

/-- The release window at one call: `mark` is the latest time the KA recorded for the owner. -/
def windowOpen (ka : Option Nat) (b t mark : Nat) : Bool :=
  decide (mark ≤ t) && decide (b + window (period ka) ≤ t)

/-- With the clock below the mark, both functions refuse. -/
theorem clock_below_mark (ka : Option Nat) (b t mark : Nat) (h : t < mark) :
    windowOpen ka b t mark = false := by
  simp [windowOpen]; intro h'; omega

/-- The default never opens earlier than a period of at most 30 days would. -/
theorem default_not_earlier (p b t mark : Nat) (hp : p ≤ 30)
    (h : windowOpen none b t mark = true) : windowOpen (some p) b t mark = true := by
  simp only [windowOpen, period, window, lKA, Option.getD, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨by omega, decide_eq_true (by have := of_decide_eq_true h.2; omega)⟩

/-- The opposite risk: the default delays an owner with a shorter period, by
at most `30 - p` days. It concerns only owners with no period at the KA (limit E). -/
theorem default_delay_bounded (p b t mark : Nat)
    (h : windowOpen (some p) b t mark = true) : windowOpen none b (t + (30 - p)) mark = true := by
  simp only [windowOpen, period, window, lKA, Option.getD, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨by omega, decide_eq_true (by have := of_decide_eq_true h.2; omega)⟩

theorem default_delays_15 :
    windowOpen (some 15) 0 31 0 = true ∧ windowOpen none 0 31 0 = false := by decide

/-- The check inside the commit transaction: a check-in the KA recorded at `c`
after the begin moves the base, and the commit refuses within the window. -/
theorem checkin_between_refuses_commit (ka : Option Nat) (gen c tc mark : Nat)
    (h : tc < c + window (period ka)) :
    windowOpen ka (base gen c) tc mark = false := by
  have hm := Nat.le_max_right gen c
  simp only [windowOpen, base, Bool.and_eq_false_iff]
  right; apply decide_eq_false
  generalize max gen c = m at *; omega

/-! ## Check-in order and gesture rule: gesture, then D, then H -/

inductive Step | gesture | direct | readH | other
  deriving DecidableEq, Repr

/-- D is recorded under a stalling H only if a gesture comes first (gesture
rule) and D comes before the first blocking read from H (check-in order). -/
def recorded (seen : Bool) : List Step → Bool
  | [] => false
  | .gesture :: rest => recorded true rest
  | .direct :: _ => seen
  | .readH :: _ => false
  | .other :: rest => recorded seen rest

/-- The check-in order: each entry is gesture, D, then the rest. -/
def entry (rest : List Step) : List Step := .gesture :: .direct :: rest

theorem ordered_checkin_recorded (rest : List Step) : recorded false (entry rest) = true := rfl

/-- Opening a screen, app start or a sync with no gesture sends no D. A vault
change in the app open in the owner's session also sends D; that session is the
owner's custody, outside the model. -/
theorem no_gesture_no_d (rest : List Step) (h : Step.gesture ∉ rest) :
    recorded false rest = false := by
  induction rest with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | gesture => simp at h
    | direct => rfl
    | readH => rfl
    | other => exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

/-- Why the reads before the prompt stop gating it: today's order loses D. -/
theorem read_before_prompt_loses :
    recorded false [.readH, .gesture, .direct] = false := rfl

/-! ## The check value bound to the authority generation -/

/-- The KA's state: active authority generation and its password. -/
structure Ka where
  gen : Nat
  pw : Nat
  deriving DecidableEq, Repr

/-- The device's check value: the generation and password it was written for. -/
structure V where
  gen : Nat
  pw : Nat
  deriving DecidableEq, Repr

/-- The existing verifier, through H. `hUp`: H answers. It checks the password
of the KA's active generation: assumption A2 (K releases the live factor only
for its active generation). -/
def verifier (ka : Ka) (typed : Nat) (hUp : Bool) : Bool := hUp && typed == ka.pw

/-- The KA accepts D only for the active generation. -/
def kaAccepts (ka : Ka) (g : Nat) : Bool := g == ka.gen

/-- One gesture: returns whether a D is recorded at the KA, and the device's
value afterwards. -/
def gesture (ka : Ka) (v : Option V) (typed : Nat) (hUp : Bool) : Bool × Option V :=
  let viaVerifier : Bool × Option V :=
    if verifier ka typed hUp then (kaAccepts ka ka.gen, some ⟨ka.gen, typed⟩) else (false, none)
  match v with
  | some w =>
    if typed == w.pw then
      if kaAccepts ka w.gen then (true, v)
      -- refused as stale: `v` is marked stale, the verifier runs once
      else viaVerifier
    else viaVerifier
  | none => viaVerifier

/-- Same generation, right password: D is recorded with H down. -/
theorem local_check_no_h (ka : Ka) :
    (gesture ka (some ⟨ka.gen, ka.pw⟩) ka.pw false).1 = true := by
  simp [gesture, kaAccepts]

/-- A wrong password never records D, whatever H does. -/
theorem wrong_password_no_d (ka : Ka) (v : Option V) (typed : Nat) (hUp : Bool)
    (hw : typed ≠ ka.pw) (hv : ∀ w, v = some w → w.gen = ka.gen → w.pw = ka.pw) :
    (gesture ka v typed hUp).1 = false := by
  have hver : verifier ka typed hUp = false := by simp [verifier, hw]
  cases v with
  | none => simp [gesture, hver]
  | some w =>
    by_cases hg : w.gen = ka.gen
    · have := hv w rfl hg
      have : (typed == w.pw) = false := by simp; omega
      simp [gesture, hver, this]
    · have : kaAccepts ka w.gen = false := by simp [kaAccepts, hg]
      by_cases ht : typed = w.pw
      · subst ht; simp [gesture, hver, this]
      · simp [gesture, hver, ht]

/-- After a password change elsewhere (generation `g` to `g + 1`), the old
password gives no recorded D, with H up or down. -/
theorem old_password_after_change (g old new : Nat) (hne : old ≠ new) (hUp : Bool) :
    (gesture ⟨g + 1, new⟩ (some ⟨g, old⟩) old hUp).1 = false := by
  simp [gesture, kaAccepts, verifier, hne]

/-- The new password needs H once: with H down no D; with H up, D is recorded
and `v` is rewritten for the active generation, after which H is not needed. -/
theorem new_password_needs_h_once (g old new : Nat) (hne : old ≠ new) :
    (gesture ⟨g + 1, new⟩ (some ⟨g, old⟩) new false).1 = false ∧
    gesture ⟨g + 1, new⟩ (some ⟨g, old⟩) new true = (true, some ⟨g + 1, new⟩) ∧
    (gesture ⟨g + 1, new⟩ (some ⟨g + 1, new⟩) new false).1 = true := by
  have : (new == old) = false := by simp; omega
  refine ⟨?_, ?_, ?_⟩ <;> simp [gesture, kaAccepts, verifier, this]

/-- No `v` and H silent: no D (the transitional case of the check value). -/
theorem no_v_h_silent (ka : Ka) (typed : Nat) : (gesture ka none typed false).1 = false := by
  simp [gesture, verifier]

/-- What the generation binding rests on. If the verifier H relays accepted a
password of an earlier generation (for example an old envelope served by a
compromised H, with no check at the KA), whoever holds the device and the old
password would record D again. -/
def verifierAnyGen (oldPw : Nat) (typed : Nat) (hUp : Bool) : Bool := hUp && typed == oldPw

theorem binding_needs_active_verifier (g old new : Nat) (hne : old ≠ new) :
    verifier ⟨g + 1, new⟩ old true = false ∧ verifierAnyGen old old true = true := by
  simp [verifier, verifierAnyGen, hne]

/-- A D for an earlier generation is refused: no replay across a password change. -/
theorem stale_generation_refused (ka : Ka) (g : Nat) (h : g < ka.gen) : kaAccepts ka g = false := by
  simp [kaAccepts]; omega

end HeritageFormalSecurity.PresenceRecording
