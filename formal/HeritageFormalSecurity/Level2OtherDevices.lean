import HeritageFormalSecurity.Level2Wait

/-!
# The owner's other devices during a Level 2 attempt

A Level 2 attempt pins a new device of the owner, its target. This module
compares three rules for the owner's other devices, at H and at K:

- `atSession`: when the target opens its session at H, H retires every other
  device of the owner at H; K retires none, before or after the commit.
- `allAtCommit`: K retires every other device in the transaction of the commit,
  and H retires the same set once it accepts that commit.
- `declaredAtCommit`: as `allAtCommit`, but only the devices that the attempt
  declared lost, a set pinned at completion that never holds the target.

Heritage 1.0 adopts `declaredAtCommit`. Before the candidate is prepared, the
attempt asks on the target which of the owner's other active devices are lost,
whenever there is one; the owner may mark none, and the list is never inferred
from the use of a new installation. The model pins the chosen set at completion:
no candidate exists without it, so a choice not yet made never reaches the
commit. K retires the declared devices in the transaction of the
commit; H retires the same devices once, when it accepts K's commit. Nothing is
retired when the target opens its session. A retirement changes the status of
devices only: it never touches the vault or the assets.

The target follows the provisional rule: it becomes an active device at K only
at the commit. A device is active at K and at H separately: a direct check-in
D and the owner's deletion at K need an active device at K; a check-in through
H needs an active device at H. A device id is bound once: a retired device never
becomes active again, and a new target is always a new id.

Not modelled: authority generations and check values (after a committed Level 2
a device of the previous generation records a check-in only with the new
password, through H once), the owner's token at K (D needs none, by the gate
of Heritage 1.0, `CheckInGate`; for the owner's deletion at K, assumed: a
password reset made by the attempt does not end the other devices' sessions at
the service that authenticates them), the safety hold, the stop
link and its timing, the vault, and the owner's revocation of a device.
-/

namespace HeritageFormalSecurity.Level2OtherDevices

open HeritageFormalSecurity.PresenceRules
open HeritageFormalSecurity.Level2Wait

inductive Rule
  | atSession
  | allAtCommit
  | declaredAtCommit
  deriving DecidableEq, Repr

inductive Phase
  | idle
  | prepared
  | activated
  | committed
  | closed
  deriving DecidableEq, Repr

def isOpen : Phase → Bool
  | .prepared => true
  | .activated => true
  | _ => false

structure St where
  k : Nat → Bool
  h : Nat → Bool
  seen : Nat → Bool
  target : Option Nat
  lost : Nat → Bool
  phase : Phase
  rel : Nat
  direct : Nat
  act : Nat
  material : Bool

inductive Ev
  | complete (d : Nat) (declared : List Nat)
  | establish
  | activate (t : Nat)
  | close
  | rollback
  | commit
  | checkIn (d t : Nat)
  | hCheckIn (d t : Nat)
  | delete (d : Nat)
  deriving DecidableEq, Repr

def init (devs : List Nat) : St :=
  ⟨fun x => devs.contains x, fun x => devs.contains x, fun x => devs.contains x,
   none, fun _ => false, .idle, 0, 0, 0, true⟩

def upd (f : Nat → Bool) (d : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x = d then v else f x

theorem if_ne {α : Type} {x d : Nat} (a b : α) (h : d ≠ x) : (if x = d then a else b) = b :=
  by
    split
    · rename_i hx; exact absurd hx.symm h
    · rfl

/-- The devices other than the target `d` that the rule retires at the commit. -/
def retired (r : Rule) (s : St) (d x : Nat) : Bool :=
  match r with
  | .atSession => false
  | .allAtCommit => x != d
  | .declaredAtCommit => s.lost x

def dropTarget (s : St) : Nat → Bool :=
  match s.target with
  | some d => upd s.h d false
  | none => s.h

def step (r : Rule) (s : St) : Ev → St
  | .complete d L =>
    if !isOpen s.phase && !s.seen d then
      { s with seen := upd s.seen d true, target := some d,
               lost := fun x => L.contains x && x != d, phase := .prepared }
    else s
  | .establish =>
    match s.target with
    | some d =>
      if s.phase = .prepared then
        { s with h := fun x => if x = d then true else (r != .atSession && s.h x) }
      else s
    | none => s
  | .activate t =>
    if s.phase = .prepared then { s with phase := .activated, act := max s.act t } else s
  | .close =>
    if s.phase = .prepared then { s with phase := .closed, h := dropTarget s } else s
  | .rollback =>
    if s.phase = .activated then { s with phase := .closed, h := dropTarget s } else s
  | .commit =>
    match s.target with
    | some d =>
      if s.phase = .activated then
        { s with phase := .committed,
                 k := fun x => if x = d then true else (s.k x && !retired r s d x),
                 h := fun x => if x = d then true else (s.h x && !retired r s d x) }
      else s
    | none => s
  | .checkIn d t => if s.k d then { s with direct := max s.direct t } else s
  | .hCheckIn d t => if s.h d then { s with rel := max s.rel t } else s
  | .delete d => if s.k d then { s with material := false } else s

def run (r : Rule) (s : St) (es : List Ev) : St := es.foldl (step r) s

def baseG (s : St) : Nat := base s.rel s.direct

def baseL2 (s : St) : Nat := baseK s.rel s.direct s.act

/-! ## An attempt that stops before the commit -/

/-- Under every rule, only the commit changes which devices are active at K. -/
theorem k_only_at_commit (r : Rule) (s : St) (ev : Ev) (hev : ev ≠ .commit) :
    (step r s ev).k = s.k := by
  cases ev with
  | complete d L => simp only [step]; split <;> rfl
  | establish => simp only [step]; split <;> (try split) <;> rfl
  | activate t => simp only [step]; split <;> rfl
  | close => simp only [step]; split <;> rfl
  | rollback => simp only [step]; split <;> rfl
  | commit => exact absurd rfl hev
  | checkIn d t => simp only [step]; split <;> rfl
  | hCheckIn d t => simp only [step]; split <;> rfl
  | delete d => simp only [step]; split <;> rfl

/-- Under every rule, an attempt that stops before the commit changes no
device's status at K: every device of the owner keeps its direct check-in. -/
theorem stop_keeps_k (r : Rule) :
    ∀ (es : List Ev) (s : St), Ev.commit ∉ es → (run r s es).k = s.k := by
  intro es
  induction es with
  | nil => intro s _; rfl
  | cons e es ih =>
    intro s hn
    have he : e ≠ .commit := fun h => hn (by simp [h])
    have hr : Ev.commit ∉ es := fun h => hn (by simp [h])
    simp only [run, List.foldl] at ih ⊢
    rw [ih _ hr, k_only_at_commit r s e he]

/-- A device active at H and never the target of the open attempt. -/
def HInv (e : Nat) (s : St) : Prop :=
  s.h e = true ∧ s.seen e = true ∧ ∀ d, s.target = some d → isOpen s.phase = true → d ≠ e

theorem dropTarget_other (s : St) (e : Nat)
    (h : ∀ d, s.target = some d → d ≠ e) : dropTarget s e = s.h e := by
  unfold dropTarget
  cases hd : s.target with
  | none => rfl
  | some d => simp only [upd]; exact if_ne _ _ (h d hd)

theorem hinv_step (r : Rule) (hr : r ≠ .atSession) (e : Nat) (s : St) (ev : Ev)
    (hev : ev ≠ .commit) (hi : HInv e s) : HInv e (step r s ev) := by
  obtain ⟨hh, hs, ht⟩ := hi
  cases ev with
  | complete d L =>
    simp only [step]; split
    · rename_i hc
      have hd : d ≠ e := by intro hde; subst hde; simp [hs] at hc
      refine ⟨hh, ?_, ?_⟩
      · simp [upd, hs]
      · intro d' hd' _; simp at hd'; subst hd'; exact hd
    · exact ⟨hh, hs, ht⟩
  | establish =>
    simp only [step]; split
    · rename_i d hd; split
      · rename_i hph
        have hde := ht d hd (by rw [hph]; rfl)
        refine ⟨?_, hs, ?_⟩
        · simp only; rw [if_ne _ _ hde]; simp [hr, hh]
        · intro d' hd' hp; exact ht d' hd' hp
      · exact ⟨hh, hs, ht⟩
    · exact ⟨hh, hs, ht⟩
  | activate t =>
    simp only [step]; split
    · rename_i hph
      exact ⟨hh, hs, fun d hd _ => ht d hd (by rw [hph]; rfl)⟩
    · exact ⟨hh, hs, ht⟩
  | close =>
    simp only [step]; split
    · rename_i hph
      refine ⟨?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only; rw [dropTarget_other s e (fun d hd => ht d hd (by rw [hph]; rfl))]; exact hh
    · exact ⟨hh, hs, ht⟩
  | rollback =>
    simp only [step]; split
    · rename_i hph
      refine ⟨?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only; rw [dropTarget_other s e (fun d hd => ht d hd (by rw [hph]; rfl))]; exact hh
    · exact ⟨hh, hs, ht⟩
  | commit => exact absurd rfl hev
  | checkIn d t => simp only [step]; split <;> exact ⟨hh, hs, ht⟩
  | hCheckIn d t => simp only [step]; split <;> exact ⟨hh, hs, ht⟩
  | delete d => simp only [step]; split <;> exact ⟨hh, hs, ht⟩

/-- When the rule retires devices at the commit, an attempt that stops before
the commit retires no device of the owner at H either. -/
theorem stop_keeps_h (r : Rule) (hr : r ≠ .atSession) (e : Nat) :
    ∀ (es : List Ev) (s : St), Ev.commit ∉ es → HInv e s → HInv e (run r s es) := by
  intro es
  induction es with
  | nil => intro s _ hi; exact hi
  | cons ev es ih =>
    intro s hn hi
    have he : ev ≠ .commit := fun h => hn (by simp [h])
    have hrest : Ev.commit ∉ es := fun h => hn (by simp [h])
    exact ih _ hrest (hinv_step r hr e s ev he hi)

theorem hinv_init (devs : List Nat) (e : Nat) (he : devs.contains e = true) :
    HInv e (init devs) :=
  ⟨he, he, fun d hd => by simp [init] at hd⟩

/-- Today: the target's session retires the owner's other device at H, and a
closure before the commit does not give it back; K still holds it active. -/
theorem session_retires_before_commit :
    (run .atSession (init [0]) [.complete 1 [], .establish, .close]).h 0 = false ∧
    (run .atSession (init [0]) [.complete 1 [], .establish, .close]).k 0 = true := by
  decide

/-- Today: after the commit a device retired at H is still active at K, and its
direct check-in moves both bases. -/
theorem session_k_keeps_after_commit :
    (run .atSession (init [0]) [.complete 1 [0], .establish, .activate 5, .commit]).h 0 = false ∧
    baseG (run .atSession (init [0])
      [.complete 1 [0], .establish, .activate 5, .commit, .checkIn 0 9]) = 9 ∧
    baseL2 (run .atSession (init [0])
      [.complete 1 [0], .establish, .activate 5, .commit, .checkIn 0 9]) = 9 := by
  decide

/-! ## A retired device stays retired -/

/-- A device retired at K and at H, never the target of the open attempt. -/
def RInv (x : Nat) (s : St) : Prop :=
  s.k x = false ∧ s.h x = false ∧ s.seen x = true ∧
    ∀ d, s.target = some d → isOpen s.phase = true → d ≠ x

theorem rinv_step (r : Rule) (x : Nat) (s : St) (ev : Ev) (hi : RInv x s) :
    RInv x (step r s ev) := by
  obtain ⟨hk, hh, hs, ht⟩ := hi
  cases ev with
  | complete d L =>
    simp only [step]; split
    · rename_i hc
      have hd : d ≠ x := by intro hdx; subst hdx; simp [hs] at hc
      refine ⟨hk, hh, ?_, ?_⟩
      · simp [upd, hs]
      · intro d' hd' _; simp at hd'; subst hd'; exact hd
    · exact ⟨hk, hh, hs, ht⟩
  | establish =>
    simp only [step]; split
    · rename_i d hd; split
      · rename_i hph
        have hdx := ht d hd (by rw [hph]; rfl)
        refine ⟨hk, ?_, hs, ht⟩
        simp only; rw [if_ne _ _ hdx]; simp [hh]
      · exact ⟨hk, hh, hs, ht⟩
    · exact ⟨hk, hh, hs, ht⟩
  | activate t =>
    simp only [step]; split
    · rename_i hph
      exact ⟨hk, hh, hs, fun d hd _ => ht d hd (by rw [hph]; rfl)⟩
    · exact ⟨hk, hh, hs, ht⟩
  | close =>
    simp only [step]; split
    · rename_i hph
      refine ⟨hk, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only; rw [dropTarget_other s x (fun d hd => ht d hd (by rw [hph]; rfl))]; exact hh
    · exact ⟨hk, hh, hs, ht⟩
  | rollback =>
    simp only [step]; split
    · rename_i hph
      refine ⟨hk, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only; rw [dropTarget_other s x (fun d hd => ht d hd (by rw [hph]; rfl))]; exact hh
    · exact ⟨hk, hh, hs, ht⟩
  | commit =>
    simp only [step]; split
    · rename_i d hd; split
      · rename_i hph
        have hdx := ht d hd (by rw [hph]; rfl)
        refine ⟨?_, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
        · simp only; rw [if_ne _ _ hdx]; simp [hk]
        · simp only; rw [if_ne _ _ hdx]; simp [hh]
      · exact ⟨hk, hh, hs, ht⟩
    · exact ⟨hk, hh, hs, ht⟩
  | checkIn d t => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩
  | hCheckIn d t => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩
  | delete d => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩

theorem rinv_run (r : Rule) (x : Nat) :
    ∀ (es : List Ev) (s : St), RInv x s → RInv x (run r s es) := by
  intro es
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (rinv_step r x s e h)

/-- Under either commit rule, a device the commit retires has, from then on,
neither a direct check-in nor the deletion at K, nor a check-in through H. -/
theorem commit_retired_final (r : Rule) (s : St) (d x : Nat)
    (hph : s.phase = .activated) (ht : s.target = some d) (hx : x ≠ d)
    (hr : retired r s d x = true) (hs : s.seen x = true) (es : List Ev) (t : Nat) :
    step r (run r (step r s .commit) es) (.checkIn x t) = run r (step r s .commit) es ∧
    step r (run r (step r s .commit) es) (.delete x) = run r (step r s .commit) es ∧
    step r (run r (step r s .commit) es) (.hCheckIn x t) = run r (step r s .commit) es := by
  have h0 : RInv x (step r s .commit) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [step, ht, hph, hx, hr]
    · simp [step, ht, hph, hx, hr]
    · simp [step, ht, hph, hs]
    · intro d' _ hp; simp [step, ht, hph, isOpen] at hp
  obtain ⟨hk, hh, _, _⟩ := rinv_run r x es _ h0
  generalize run r (step r s .commit) es = s' at hk hh ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, hk]; rfl
  · simp only [step, hk]; rfl
  · simp only [step, hh]; rfl

/-! ## A kept device -/

/-- A device active at K and at H, never the target, never declared lost. -/
def KInv (e : Nat) (s : St) : Prop :=
  s.k e = true ∧ s.h e = true ∧ s.seen e = true ∧
    ∀ d, s.target = some d → isOpen s.phase = true → d ≠ e ∧ s.lost e = false

theorem kinv_step (e : Nat) (s : St) (ev : Ev)
    (hL : ∀ d L, ev = .complete d L → e ∉ L) (hi : KInv e s) :
    KInv e (step .declaredAtCommit s ev) := by
  obtain ⟨hk, hh, hs, ht⟩ := hi
  cases ev with
  | complete d L =>
    simp only [step]; split
    · rename_i hc
      have hd : d ≠ e := by intro hde; subst hde; simp [hs] at hc
      have hnl := hL d L rfl
      refine ⟨hk, hh, ?_, ?_⟩
      · simp [upd, hs]
      · intro d' hd' _; simp at hd'; subst hd'
        exact ⟨hd, by simp [hnl]⟩
    · exact ⟨hk, hh, hs, ht⟩
  | establish =>
    simp only [step]; split
    · rename_i d hd; split
      · rename_i hph
        have hde := (ht d hd (by rw [hph]; rfl)).1
        refine ⟨hk, ?_, hs, ht⟩
        simp only; rw [if_ne _ _ hde]; simp [hh]
      · exact ⟨hk, hh, hs, ht⟩
    · exact ⟨hk, hh, hs, ht⟩
  | activate t =>
    simp only [step]; split
    · rename_i hph
      exact ⟨hk, hh, hs, fun d hd _ => ht d hd (by rw [hph]; rfl)⟩
    · exact ⟨hk, hh, hs, ht⟩
  | close =>
    simp only [step]; split
    · rename_i hph
      refine ⟨hk, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only
      rw [dropTarget_other s e (fun d hd => (ht d hd (by rw [hph]; rfl)).1)]; exact hh
    · exact ⟨hk, hh, hs, ht⟩
  | rollback =>
    simp only [step]; split
    · rename_i hph
      refine ⟨hk, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
      simp only
      rw [dropTarget_other s e (fun d hd => (ht d hd (by rw [hph]; rfl)).1)]; exact hh
    · exact ⟨hk, hh, hs, ht⟩
  | commit =>
    simp only [step]; split
    · rename_i d hd; split
      · rename_i hph
        obtain ⟨hde, hl⟩ := ht d hd (by rw [hph]; rfl)
        refine ⟨?_, ?_, hs, fun d _ hp => by simp [isOpen] at hp⟩
        · simp only; rw [if_ne _ _ hde]; simp [retired, hk, hl]
        · simp only; rw [if_ne _ _ hde]; simp [retired, hh, hl]
      · exact ⟨hk, hh, hs, ht⟩
    · exact ⟨hk, hh, hs, ht⟩
  | checkIn d t => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩
  | hCheckIn d t => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩
  | delete d => simp only [step]; split <;> exact ⟨hk, hh, hs, ht⟩

/-- Under the declared rule, a device never declared lost stays active at K and
at H through every attempt, committed or not, and its direct check-in still
moves both bases. -/
theorem declared_keeps_kept (e : Nat) :
    ∀ (es : List Ev) (s : St), (∀ d L, Ev.complete d L ∈ es → e ∉ L) → KInv e s →
      KInv e (run .declaredAtCommit s es) ∧
      ∀ t, (step .declaredAtCommit (run .declaredAtCommit s es) (.checkIn e t)).direct =
        max (run .declaredAtCommit s es).direct t := by
  intro es
  induction es with
  | nil =>
    intro s _ hi
    exact ⟨hi, fun t => by simp [run, step, hi.1]⟩
  | cons ev es ih =>
    intro s hL hi
    have h1 : ∀ d L, ev = .complete d L → e ∉ L := fun d L h => hL d L (by simp [h])
    have h2 : ∀ d L, Ev.complete d L ∈ es → e ∉ L := fun d L h => hL d L (by simp [h])
    exact ih _ h2 (kinv_step e s ev h1 hi)

theorem kinv_init (devs : List Nat) (e : Nat) (he : devs.contains e = true) :
    KInv e (init devs) :=
  ⟨he, he, he, fun d hd => by simp [init] at hd⟩

/-- The rule for every other device retires a device the owner kept and did not
declare lost. -/
theorem all_retires_kept :
    (run .allAtCommit (init [0]) [.complete 1 [], .establish, .activate 5, .commit]).k 0 = false ∧
    (run .allAtCommit (init [0]) [.complete 1 [], .establish, .activate 5, .commit]).h 0 = false ∧
    (run .declaredAtCommit (init [0]) [.complete 1 [], .establish, .activate 5, .commit]).k 0 = true := by
  decide

/-! ## A lost device that was not declared -/

/-- Under the declared rule, a lost device that was not declared keeps its
direct check-in after the commit, which moves both bases; the declared one is
retired. -/
theorem undeclared_keeps_d :
    (run .declaredAtCommit (init [0, 2])
      [.complete 1 [2], .establish, .activate 5, .commit]).k 2 = false ∧
    baseG (run .declaredAtCommit (init [0, 2])
      [.complete 1 [2], .establish, .activate 5, .commit, .checkIn 0 9]) = 9 ∧
    baseL2 (run .declaredAtCommit (init [0, 2])
      [.complete 1 [2], .establish, .activate 5, .commit, .checkIn 0 9]) = 9 := by
  decide

/-- Under the rule for every other device, after the commit the target is the
only device active at K. -/
theorem all_commit_only_target (s : St) (d x : Nat) (hph : s.phase = .activated)
    (ht : s.target = some d) (hk : (step .allAtCommit s .commit).k x = true) : x = d := by
  by_cases hx : x = d
  · exact hx
  · simp [step, ht, hph, retired, hx] at hk

/-- Whoever completes the attempt chooses the declared set: declaring every other
device gives at the commit what the rule for every other device gives. -/
theorem declared_everything_is_all (s : St) (d : Nat) (ht : s.target = some d) :
    (step .declaredAtCommit { s with lost := fun x => x != d } .commit).k =
      (step .allAtCommit s .commit).k ∧
    (step .declaredAtCommit { s with lost := fun x => x != d } .commit).h =
      (step .allAtCommit s .commit).h := by
  simp only [step, ht]
  split <;> simp [retired]

end HeritageFormalSecurity.Level2OtherDevices
