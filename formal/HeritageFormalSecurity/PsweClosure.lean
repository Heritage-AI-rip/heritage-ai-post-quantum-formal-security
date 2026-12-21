import HeritageFormalSecurity.PsweOrder

/-!
# PSWE closure: closing a Level 2 candidate whose Auth outcome stays unknown

Abstract model. Review of a proposed exception to the journal rule of the
password exchange (PSWE), then the approved form, the PSWE closure, with
precisions on the substitute session, on the positive's own sign-in session
and on the end before the mark. Code facts of the deployed code.

The state starts where the journal mark leaves an attempt: Share B released (at or after T_K,
`Level2Machine.release_after_tk`), the candidate prepared under the new
password, the journal mark "Auth change attempted" written, K at the step
that requires the Auth change. K serialises every transition of one owner under one
lock, so the events below form one total order (the list given to `run`). The
end of an attempt before the mark is `Level2Machine`'s expiry and hold.

Four rules:
- `current`: the deployed code. Nothing closes the candidate; the tail after
  the positive (activation and completion) needs the attempt's device session.
- `asWritten`: the proposed text. After the attempt deadline, K closes the
  candidate at the first of: a refusal signed by the attempt's device, a
  distribution due (G checked by K), a new Level 2 intake (L2W checked by K), a
  new operation on the owner's keys. A positive already acquired prevails.
- `corrected`: first precisions: the positive, once acquired,
  completes the candidate in the same K transaction (no further action of the
  attempt's device), and the closure also applies to a candidate on safety hold.
- `decided`: the PSWE closure. What prevails is K's activation, not the positive
  (the record that Auth accepted the new password): after the deadline, the distribution due, the intake and
  the key operation close a candidate not yet activated, open or on hold, with
  or without the positive; the proved negative closes only before the positive.
  The positive is bound to its own sign-in session (`Par.posSid = false`), and
  so is the activation that follows it. With the hold rules and the device-free
  tail: K records the positive and
  its activation in one transaction; from K's activation receipt H completes
  without the attempt's device (event `hTail`), asking K at each step, and stops
  if K has rolled back. A closing event after the positive is then K's rollback;
  in this model it is the same closure. The closure also
  applies to a candidate on safety hold after the deadline.

Two definitions of the positive:
- `amr`: a fresh password sign-in. Auth accepts whatever password it holds, so
  the old password passes when the PUT had no effect.
- `bound`: the same typed password passes the Auth sign-in and the candidate's
  envelope (or verifier), in one proof bound to session, attempt and candidate.

Auth is honest here (a compromised H that controls Auth is out of this model)
and no one outside Heritage's client changes the Auth password
(`PsweOrder.outside_split` is the declared residual).
-/

namespace HeritageFormalSecurity.PsweClosure

open HeritageFormalSecurity.PsweOrder (Pw)

inductive PosDef | amr | bound
  deriving DecidableEq, Repr

/-- What a sign-in with the typed password proves. -/
def posOk : PosDef → Pw → Pw → Bool
  | .amr, auth, typed => typed == auth
  | .bound, auth, typed => typed == auth && typed == .new

inductive Rule | current | asWritten | corrected | decided
  deriving DecidableEq, Repr

/-- The candidate: open (at the step that requires the Auth change or later, not completed),
held (safety hold, a pause after the journal mark), committed (activated and completed), or
closed (never activated). -/
inductive Cand | opened | held | committed | closed
  deriving DecidableEq, Repr

/-- A live candidate blocks distribution and every other key operation
(the worker's live-operation check, H's one-live-operation index, K's head not
active). -/
def live (c : Cand) : Bool := c == .opened || c == .held

structure St where
  /-- The password Auth accepts. -/
  auth : Pw
  /-- The password of the active envelope. -/
  env : Pw
  cand : Cand
  /-- K holds the positive of this attempt. -/
  pos : Bool
  /-- The attempt's device is still available. -/
  dev : Bool
  /-- The client holds a session that Core, Edge and K accept for this
  operation: the historic SID, or a substitute one. -/
  sess : Bool
  /-- KA times of the Share B releases after this attempt's own. -/
  rel : List Nat
  /-- KA time of the first delivery to beneficiaries. -/
  deliv : Option Nat
  deriving DecidableEq, Repr

/-- Parameters, on K's clock: the attempt deadline, T_K, and the time from which
G finds the distribution due, counted from the last presence, the recovery
request included. G at K has no presence term: that presence reaches K only
when H arms the presence fence, so `dueAt` is the bound for an honest H. -/
structure Par where
  dl : Nat
  tk : Nat
  dueAt : Nat
  /-- The positive must come through the operation's own session (historic or
  substitute SID) rather than carry the session of its own sign-in. -/
  posSid : Bool
  deriving Repr

def init : St := ⟨.old, .old, .opened, false, true, true, [], none⟩

inductive Ev
  /-- The client's Auth PUT; `took` says whether Auth applied it. -/
  | authPut (took : Bool)
  /-- The client presents the positive for a sign-in with `typed`. -/
  | signIn (typed : Pw)
  /-- Activation and completion, from the attempt's device session. -/
  | tail
  | hold
  | resume
  | loseDevice
  /-- A restart loses the operation's session (for example a lost response,
  or Auth ending the session). -/
  | restart
  /-- Substitute session: the attempt's device obtains a substitute SID for
  the same operation, within the existing deadline. The historic SID and Share B
  stay as they are. -/
  | substitute (t : Nat)
  /-- Refusal signed by the attempt's device. -/
  | refuse (t : Nat)
  /-- The Worker's distribution call; K checks G. -/
  | due (t : Nat)
  /-- A new Level 2 intake; K checks L2W. -/
  | intake (t : Nat)
  /-- A new operation on the owner's keys, with its existing checks. -/
  | keyOp (t : Nat)
  /-- Device-free tail: H's tail without the attempt's device. From
  K's activation receipt H completes the database switch and the commit; it
  asks K at each step and stops if K has rolled back. -/
  | hTail
  deriving DecidableEq, Repr

/-- K closes only after the deadline, only a candidate the rule covers, and,
except under the PSWE closure (`decided`), only without a positive. -/
def closable (r : Rule) (p : Par) (s : St) (t : Nat) : Bool :=
  r != .current && decide (p.dl ≤ t) && (r == .decided || !s.pos) &&
    (s.cand == .opened || ((r == .corrected || r == .decided) && s.cand == .held))

def close (s : St) : St := { s with cand := .closed }

def step (r : Rule) (d : PosDef) (p : Par) (s : St) : Ev → St
  | .authPut took =>
      if s.dev && s.sess && s.cand == .opened && took then { s with auth := .new } else s
  | .signIn typed =>
      if s.dev && (s.sess || !p.posSid) && s.cand == .opened && !s.pos && posOk d s.auth typed then
        if r == .corrected then { s with pos := true, cand := .committed, env := .new }
        else { s with pos := true }
      else s
  | .tail =>
      if s.dev && (s.sess || (r == .decided && !p.posSid)) && s.cand == .opened && s.pos then
        { s with cand := .committed, env := .new }
      else s
  | .hold => if s.cand == .opened then { s with cand := .held } else s
  | .resume => if s.dev && s.sess && s.cand == .held then { s with cand := .opened } else s
  | .loseDevice => { s with dev := false }
  | .restart => { s with sess := false }
  | .substitute t =>
      if s.dev && live s.cand && decide (t < p.dl) then { s with sess := true } else s
  | .refuse t => if s.dev && !s.pos && closable r p s t then close s else s
  | .due t =>
      let s1 := if closable r p s t && decide (p.dueAt ≤ t) then close s else s
      if !live s1.cand && decide (p.dueAt ≤ t) && s1.deliv == none then
        { s1 with deliv := some t } else s1
  | .intake t =>
      let s1 := if closable r p s t && decide (p.tk ≤ t) then close s else s
      if !live s1.cand && decide (p.tk ≤ t) then { s1 with rel := t :: s1.rel } else s1
  | .keyOp t => if closable r p s t then close s else s
  | .hTail =>
      if r == .decided && s.cand == .opened && s.pos then
        { s with cand := .committed, env := .new }
      else s

def run (r : Rule) (d : PosDef) (p : Par) (s : St) : List Ev → St
  | [] => s
  | e :: es => run r d p (step r d p s e) es

theorem run_inv (r : Rule) (d : PosDef) (p : Par) (I : St → Prop)
    (h : ∀ s e, I s → I (step r d p s e)) : ∀ es s, I s → I (run r d p s es) := by
  intro es
  induction es with
  | nil => intro s hs; exact hs
  | cons e es ih => intro s hs; exact ih _ (h s e hs)

/-! ## 1. No root: every Share B release stays behind L2W -/

/-- Only a new intake releases Share B, and only from T_K: the closure adds no
release and no route. The Level 2 root route stays as `Level2Machine` and the
castle state it (limit 7.4 included). -/
theorem release_after_tk (r : Rule) (d : PosDef) (p : Par) (es : List Ev) :
    ∀ x ∈ (run r d p init es).rel, p.tk ≤ x := by
  refine run_inv r d p (fun s => ∀ x ∈ s.rel, p.tk ≤ x) ?_ es init (by simp [init])
  intro s e hs
  cases e <;> simp only [step, close] <;> (repeat' split) <;> simp_all <;> omega

/-- A closing event that is not an intake releases nothing. -/
theorem closure_no_release (r : Rule) (d : PosDef) (p : Par) (s : St) (t : Nat) :
    (step r d p s (.refuse t)).rel = s.rel ∧ (step r d p s (.keyOp t)).rel = s.rel ∧
      (step r d p s (.due t)).rel = s.rel := by
  simp only [step, close]; refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

/-! ## 2. No extra delivery: G decides, the closure does not -/

/-- With an honest H, which arms the presence of the recovery request at K,
every delivery happens at a time G finds due counting that presence. The base
without any candidate delivers at the first such time; the candidate can only
delay it. -/
theorem deliv_after_due (r : Rule) (d : PosDef) (p : Par) (es : List Ev) (t : Nat)
    (h : (run r d p init es).deliv = some t) : p.dueAt ≤ t := by
  have := run_inv r d p (fun s => ∀ t, s.deliv = some t → p.dueAt ≤ t) (by
    intro s e hs
    cases e <;> simp only [step, close] <;> (repeat' split) <;> simp_all) es init
    (by simp [init])
  exact this t h

/-- Against a compromised H, which does not arm the presence, K's bound is G
alone, at `g ≤ dueAt`: the same bound as without any candidate.
The closure adds nothing to it: every delivery comes at or after `g`. -/
theorem deliv_after_g_compromised (r : Rule) (d : PosDef) (p : Par) (g : Nat) (es : List Ev)
    (t : Nat) (h : (run r d { p with dueAt := g } init es).deliv = some t) : g ≤ t :=
  deliv_after_due r d { p with dueAt := g } es t h

/-- An event H only asserts does not count: before G, before L2W or before the
deadline, K neither closes, nor delivers, nor releases. -/
theorem early_events_inert (r : Rule) (d : PosDef) (p : Par) (s : St) (t : Nat) :
    (t < p.dueAt → step r d p s (.due t) = s) ∧ (t < p.tk → step r d p s (.intake t) = s) ∧
      (t < p.dl → step r d p s (.refuse t) = s ∧ step r d p s (.keyOp t) = s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩ <;>
    simp [step, closable, Nat.not_le.mpr h]

/-- A positive that arrives after the closure activates nothing; a closed
candidate stays closed and the envelope stays as it was. -/
theorem closed_final (r : Rule) (d : PosDef) (p : Par) (s : St) (h : s.cand = .closed) (e : Ev) :
    (step r d p s e).cand = .closed ∧ (step r d p s e).env = s.env := by
  cases e <;> simp [step, closable, live, h] <;> (repeat' split) <;> simp_all

/-! ## 3. Unbounded block -/

/-- The trap: no device, a live candidate, and a rule that cannot close it
(the current code, or the text as written with a positive held or a candidate on
safety hold). Nothing that follows ends the block. -/
def trapped (r : Rule) (s : St) : Prop :=
  s.dev = false ∧ live s.cand = true ∧
    (r = .current ∨ (r = .asWritten ∧ (s.pos = true ∨ s.cand = .held)))

theorem trapped_step (r : Rule) (d : PosDef) (p : Par) (s : St) (e : Ev) (h : trapped r s) :
    trapped r (step r d p s e) := by
  obtain ⟨hd, hl, hr⟩ := h
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  simp only at hd hl hr; subst hd
  cases c <;> simp [live] at hl <;>
    rcases hr with rfl | ⟨rfl, hp⟩ <;> cases e <;>
    simp_all [trapped, step, closable, live] <;> (repeat' split) <;> simp_all

theorem trapped_forever (r : Rule) (d : PosDef) (p : Par) (s : St) (h : trapped r s) (es : List Ev) :
    live (run r d p s es).cand = true :=
  (run_inv r d p (trapped r) (trapped_step r d p) es s h).2.1

/-- The current code: the PUT took, the device is lost, and the owner stays
split (Auth on the new password, envelope on the old one) with the candidate
blocking distribution and recovery, whatever follows. -/
theorem current_unbounded (d : PosDef) (p : Par) (es : List Ev) :
    let s := run .current d p init [.authPut true, .loseDevice]
    s.auth = .new ∧ s.env = .old ∧ live (run .current d p s es).cand = true :=
  ⟨rfl, rfl, trapped_forever _ _ _ _ ⟨rfl, rfl, Or.inl rfl⟩ es⟩

/-- The text as written: a positive acquired, then the device lost before the
activation. The positive prevails, so no closing event applies, and the tail
needs the device. -/
theorem asWritten_unbounded_positive (p : Par) (es : List Ev) :
    live (run .asWritten .bound p
      (run .asWritten .bound p init [.authPut true, .signIn .new, .loseDevice]) es).cand = true :=
  trapped_forever _ _ _ _ ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩ es

/-- The text as written: a candidate put on safety hold (a pause after the journal mark),
then the device lost. Leaving the hold needs the device. -/
theorem asWritten_unbounded_hold (d : PosDef) (p : Par) (es : List Ev) :
    live (run .asWritten d p (run .asWritten d p init [.hold, .loseDevice]) es).cand = true :=
  trapped_forever _ _ _ _ ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩ es

/-- The case the exception was written for: the outcome of the PUT unknown, the
attempt abandoned, no positive. The text as written closes the candidate at the
first distribution due after the deadline, and the delivery follows under G. -/
theorem asWritten_closes_abandoned (d : PosDef) (p : Par) (took : Bool) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s := step .asWritten d p (run .asWritten d p init [.authPut took, .loseDevice]) (.due t)
    s.cand = .closed ∧ s.deliv = some t := by
  cases took <;> simp [run, step, init, closable, close, live, h1, h2]

/-- Why the presence of the recovery request must survive the expiry: if G
counted from an earlier presence (`prev`), the closure would come with a
delivery at `prev`, when the base, which counts the request, delivers nothing. -/
theorem erased_presence_extra_delivery (p : Par) (prev : Nat) (hd : p.dl ≤ prev)
    (hp : prev < p.dueAt) :
    (step .asWritten .bound { p with dueAt := prev }
        (run .asWritten .bound { p with dueAt := prev } init [.loseDevice]) (.due prev)).deliv =
      some prev ∧ ¬ p.dueAt ≤ prev := by
  refine ⟨?_, Nat.not_le.mpr hp⟩
  simp [run, step, init, closable, close, live, hd]

/-- Under the corrected text a live candidate never holds a positive. -/
theorem corrected_live_no_pos (d : PosDef) (p : Par) (es : List Ev) :
    live (run .corrected d p init es).cand = true → (run .corrected d p init es).pos = false := by
  refine run_inv .corrected d p (fun s => live s.cand = true → s.pos = false) ?_ es init
    (by simp [init])
  intro s e hs
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> cases e <;> simp_all [step, closable, close, live] <;> (repeat' split) <;> simp_all

/-- The corrected text bounds the block: once the deadline has passed and G
finds the distribution due, the Worker's call ends it, whatever H, the device
or the outcome of the PUT did before; a delivery follows under G. -/
theorem corrected_due_ends_block (d : PosDef) (p : Par) (es : List Ev) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    live (step .corrected d p (run .corrected d p init es) (.due t)).cand = false ∧
      (step .corrected d p (run .corrected d p init es) (.due t)).deliv ≠ none := by
  have hp := corrected_live_no_pos d p es
  generalize run .corrected d p init es = s at hp
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> simp_all [step, closable, close, live] <;> (repeat' split) <;> simp_all

/-- The same for a new Level 2 intake from T_K: the block ends and the intake
gets its release, so the owner can recover with a new Level 2. -/
theorem corrected_intake_ends_block (d : PosDef) (p : Par) (es : List Ev) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.tk ≤ t) :
    live (step .corrected d p (run .corrected d p init es) (.intake t)).cand = false ∧
      (step .corrected d p (run .corrected d p init es) (.intake t)).rel =
        t :: (run .corrected d p init es).rel := by
  have hp := corrected_live_no_pos d p es
  generalize run .corrected d p init es = s at hp
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> simp_all [step, closable, close, live] <;> (repeat' split) <;> simp_all

/-! ## 4. The positive and the split, in both directions -/

/-- A fresh password sign-in is not a positive: the PUT had no effect, the old
password signs in, and the candidate activates on the old Auth password. The
split in reverse (Auth old, envelope new), under every rule. -/
theorem amr_reverse_split (p : Par) :
    ((run .corrected .amr p init [.authPut false, .signIn .old]).auth = .old ∧
      (run .corrected .amr p init [.authPut false, .signIn .old]).env = .new) ∧
    ((run .asWritten .amr p init [.authPut false, .signIn .old, .tail]).auth = .old ∧
      (run .asWritten .amr p init [.authPut false, .signIn .old, .tail]).env = .new) ∧
    ((run .current .amr p init [.authPut false, .signIn .old, .tail]).auth = .old ∧
      (run .current .amr p init [.authPut false, .signIn .old, .tail]).env = .new) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- With the bound positive, the envelope moves to the new password only when
Auth holds it: no split in reverse, under every rule. -/
theorem bound_no_reverse_split (r : Rule) (p : Par) (es : List Ev) :
    (run r .bound p init es).env = .new → (run r .bound p init es).auth = .new := by
  have := run_inv r .bound p
    (fun s => (s.pos = true → s.auth = .new) ∧ (s.env = .new → s.auth = .new)) (by
      intro s e hs
      rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
      cases e with
      | signIn typed =>
        cases au <;> cases typed <;> simp only [step] <;> (repeat' split) <;> simp_all [posOk]
      | _ => simp only [step, close] <;> (repeat' split) <;> simp_all) es init
    (by simp [init])
  exact this.2

/-- The bound positive is reachable whenever the PUT took: the owner types the
new password on the attempt's device and K completes. -/
theorem bound_complete (p : Par) :
    let s := run .corrected .bound p init [.authPut true, .signIn .new]
    s.cand = .committed ∧ s.auth = .new ∧ s.env = .new :=
  ⟨rfl, rfl, rfl⟩

/-- The forward split (Auth new, envelope old) exists only while the candidate
is live or after it was closed. -/
theorem forward_split_live_or_closed (r : Rule) (d : PosDef) (p : Par) (es : List Ev) :
    (run r d p init es).auth = .new → (run r d p init es).env = .old →
      live (run r d p init es).cand = true ∨ (run r d p init es).cand = .closed := by
  have := run_inv r d p
    (fun s => s.auth = .new → s.env = .old → live s.cand = true ∨ s.cand = .closed) (by
      intro s e hs
      rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
      cases c <;> cases e <;> simp only [step, close] <;> (repeat' split) <;>
        simp_all [live]) es init (by simp [init])
  exact this

/-- After the closure the forward split is the declared residual: recoverable,
since a new intake from T_K gets its release. -/
theorem closed_recoverable (r : Rule) (d : PosDef) (p : Par) (s : St) (t : Nat)
    (h : s.cand = .closed) (ht : p.tk ≤ t) :
    (step r d p s (.intake t)).rel = t :: s.rel := by
  simp [step, closable, live, h, ht]

/-- With the bound positive and the corrected text, after the deadline and G,
the owner is never split in reverse and never blocked: the candidate is either
completed on the new password with Auth on it, or closed. -/
theorem corrected_bound_both_directions (p : Par) (es : List Ev) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s := step .corrected .bound p (run .corrected .bound p init es) (.due t)
    (s.cand = .committed ∧ s.auth = .new ∧ s.env = .new) ∨ s.cand = .closed := by
  intro s
  have hb := corrected_due_ends_block .bound p es t h1 h2
  have hr := bound_no_reverse_split .corrected p (es ++ [.due t])
  have hrun : run .corrected .bound p init (es ++ [.due t]) = s := by
    simp only [s]; clear hb hr; generalize init = s0
    induction es generalizing s0 with
    | nil => rfl
    | cons e es ih => exact ih _
  rw [hrun] at hr
  have hc : s.cand = .committed ∨ s.cand = .closed := by
    revert hb; simp only [s]; generalize step .corrected .bound p _ (.due t) = s1
    intro hb; cases h : s1.cand <;> simp_all [live]
  rcases hc with hc | hc
  · left
    have he : s.env = .new := by
      have := run_inv .corrected .bound p
        (fun s => s.cand = .committed → s.env = .new) (by
          intro s e hs
          rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
          cases c <;> cases e <;> simp only [step, close] <;> (repeat' split) <;>
            simp_all) (es ++ [.due t]) init (by simp [init])
      rw [hrun] at this; exact this hc
    exact ⟨hc, hr he, he⟩
  · exact Or.inr hc

/-! ## 5. Restart and the substitute SID (substitute session)

The case: K recorded the step, the response was lost, and Core still holds the
earlier state; the client's session no longer matches the operation. Proposal:
a substitute SID for the same operation, within the existing deadline, in Core,
Edge and K; the historic SID and Share B stay as they are. -/

/-- A substitute SID changes no password, no candidate state, no positive, no
release and no delivery: it adds no authority. -/
theorem substitute_inert (r : Rule) (d : PosDef) (p : Par) (s : St) (t : Nat) :
    (step r d p s (.substitute t)).auth = s.auth ∧ (step r d p s (.substitute t)).env = s.env ∧
      (step r d p s (.substitute t)).cand = s.cand ∧ (step r d p s (.substitute t)).pos = s.pos ∧
      (step r d p s (.substitute t)).rel = s.rel ∧ (step r d p s (.substitute t)).deliv = s.deliv := by
  simp only [step]; split <;> simp

/-- A substitute comes only from the attempt's device, only for a live
candidate, only before the deadline. -/
theorem substitute_needs (r : Rule) (d : PosDef) (p : Par) (s : St) (t : Nat)
    (h0 : s.sess = false) (h : (step r d p s (.substitute t)).sess = true) :
    s.dev = true ∧ live s.cand = true ∧ t < p.dl := by
  simp only [step] at h; split at h <;> simp_all

/-- Within the deadline the substitute restores the attempt: the PUT took, the
session was lost, the substitute comes, and the bound positive completes. -/
theorem substitute_restores (p : Par) (t : Nat) (ht : t < p.dl) :
    (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).cand =
        .committed ∧
      (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).auth =
        .new ∧
      (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).env =
        .new := by
  simp [run, step, init, posOk, live, ht]

/-- After the deadline, if the positive must come through the operation's
session, a restart turns a real positive into a closure: the PUT took, no
substitute is admitted, the first distribution due closes the candidate, and the
owner is split forward (recoverable with a new Level 2). -/
theorem late_restart_posSid (p : Par) (hp : p.posSid = true) (t t' : Nat) (h1 : p.dl ≤ t)
    (h1' : p.dl ≤ t') (h2 : p.dueAt ≤ t') :
    (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).cand =
        .opened ∧
      (step .corrected .bound p
        (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new])
        (.due t')).cand = .closed ∧
      (step .corrected .bound p
        (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new])
        (.due t')).auth = .new ∧
      (step .corrected .bound p
        (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new])
        (.due t')).env = .old := by
  simp [run, step, init, posOk, live, closable, close, hp, Nat.not_lt.mpr h1, h1', h2]

/-- With the positive carrying the session of its own sign-in, the same late
restart does not matter: the bound positive completes. -/
theorem late_restart_own_session (p : Par) (hp : p.posSid = false) (t : Nat) (h1 : p.dl ≤ t) :
    (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).cand =
        .committed ∧
      (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).auth =
        .new ∧
      (run .corrected .bound p init [.authPut true, .restart, .substitute t, .signIn .new]).env =
        .new := by
  simp [run, step, init, posOk, live, hp, Nat.not_lt.mpr h1]

/-! ## 6. The PSWE closure: the cut is K's activation -/

/-- After the deadline, once G finds the distribution due, the Worker's call
ends any live candidate, with or without the positive, from any state; a
delivery follows under G. -/
theorem decided_due_ends_block (d : PosDef) (p : Par) (s : St) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    live (step .decided d p s (.due t)).cand = false ∧ (step .decided d p s (.due t)).deliv ≠ none := by
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> simp_all [step, closable, close, live] <;> (repeat' split) <;> simp_all

/-- The same for a new Level 2 intake from T_K: the block ends and the intake
gets its release. -/
theorem decided_intake_ends_block (d : PosDef) (p : Par) (s : St) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.tk ≤ t) :
    live (step .decided d p s (.intake t)).cand = false ∧
      (step .decided d p s (.intake t)).rel = t :: s.rel := by
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> simp_all [step, closable, close, live]

/-- The same for a new operation on the owner's keys. -/
theorem decided_keyOp_ends_block (d : PosDef) (p : Par) (s : St) (t : Nat) (h1 : p.dl ≤ t) :
    live (step .decided d p s (.keyOp t)).cand = false := by
  rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
  cases c <;> simp_all [step, closable, close, live]

/-- The proved negative is refused once K holds the positive. -/
theorem decided_negative_before_pos (d : PosDef) (p : Par) (s : St) (t : Nat) (h : s.pos = true) :
    step .decided d p s (.refuse t) = s := by
  simp [step, h]

/-- The gap of the text as written is closed: a positive acquired, then the
device lost before activation. The text as written stays blocked for ever
(`asWritten_unbounded_positive`); the PSWE closure closes at the first distribution
due after the deadline, and the owner is split forward, recoverable with a new
Level 2 (`closed_recoverable`). -/
theorem decided_closes_after_positive (p : Par) (t : Nat) (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s := step .decided .bound p
      (run .decided .bound p init [.authPut true, .signIn .new, .loseDevice]) (.due t)
    s.cand = .closed ∧ s.deliv = some t ∧ s.auth = .new ∧ s.env = .old := by
  simp [run, step, init, posOk, closable, close, live, h1, h2]

/-- With the bound positive under the PSWE closure, after the deadline and G, the
owner is never split in reverse and never blocked: the candidate is completed
with Auth and the envelope on the new password, or closed (the forward split
then being the declared residual). -/
theorem decided_bound_both_directions (p : Par) (es : List Ev) (t : Nat)
    (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s := step .decided .bound p (run .decided .bound p init es) (.due t)
    (s.cand = .committed ∧ s.auth = .new ∧ s.env = .new) ∨ s.cand = .closed := by
  intro s
  have hb := (decided_due_ends_block .bound p (run .decided .bound p init es) t h1 h2).1
  have hr := bound_no_reverse_split .decided p (es ++ [.due t])
  have hrun : run .decided .bound p init (es ++ [.due t]) = s := by
    simp only [s]; clear hb hr; generalize init = s0
    induction es generalizing s0 with
    | nil => rfl
    | cons e es ih => exact ih _
  rw [hrun] at hr
  have hc : s.cand = .committed ∨ s.cand = .closed := by
    revert hb; simp only [s]; generalize step .decided .bound p _ (.due t) = s1
    intro hb; cases h : s1.cand <;> simp_all [live]
  rcases hc with hc | hc
  · left
    have he : s.env = .new := by
      have := run_inv .decided .bound p
        (fun s => s.cand = .committed → s.env = .new) (by
          intro s e hs
          rcases s with ⟨au, en, c, ps, dv, ss, rl, dl⟩
          cases c <;> cases e <;> simp only [step, close] <;> (repeat' split) <;>
            simp_all) (es ++ [.due t]) init (by simp [init])
      rw [hrun] at this; exact this hc
    exact ⟨hc, hr he, he⟩
  · exact Or.inr hc

/-- The positive and the activation on the session of their own sign-in: a
restart after the deadline (no substitute admitted) does not matter; the bound
positive and the activation complete. -/
theorem decided_late_restart (p : Par) (hp : p.posSid = false) (t : Nat) (h1 : p.dl ≤ t) :
    let s := run .decided .bound p init
      [.authPut true, .restart, .substitute t, .signIn .new, .tail]
    s.cand = .committed ∧ s.auth = .new ∧ s.env = .new := by
  simp [run, step, init, posOk, live, hp, Nat.not_lt.mpr h1]

/-! ## 7. Hold rules: the tail without the device, the closure on hold

The hold rules and the device-free tail, on top of the PSWE closure. Every result above for `decided` that
quantifies over all traces now also covers H's device-free tail (`hTail`):
`decided_bound_both_directions`, `deliv_after_due`, `release_after_tk`,
`bound_no_reverse_split`. -/

/-- The gap of `asWritten_unbounded_positive`, closed: a positive, then the
device lost. H completes from K's activation receipt, without the device, and
the owner ends on the new password in Auth and in the envelope. -/
theorem pswe_tail_device_free (p : Par) :
    let s := run .decided .bound p init [.authPut true, .signIn .new, .loseDevice, .hTail]
    s.cand = .committed ∧ s.auth = .new ∧ s.env = .new ∧ s.dev = false := by
  simp [run, step, init, posOk]

/-- The tail honours K's rollback: once a closing event has won, the tail
changes nothing. -/
theorem pswe_tail_stops_after_rollback (d : PosDef) (p : Par) (s : St) (h : s.cand ≠ .opened) :
    step .decided d p s .hTail = s := by
  simp [step, h]

/-- The tail belongs to the hold rules (`decided`): under the other rules it does nothing. -/
theorem hTail_only_decided (r : Rule) (d : PosDef) (p : Par) (s : St) (h : r ≠ .decided) :
    step r d p s .hTail = s := by
  simp [step, h]

/-- The race after a positive with the device lost: the tail first completes
(no split); a closing event first is K's rollback, the forward split,
recoverable with a new Level 2 from T_K (`closed_recoverable`). -/
theorem pswe_tail_rollback_race (p : Par) (t : Nat) (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s0 := run .decided .bound p init [.authPut true, .signIn .new, .loseDevice]
    let a := run .decided .bound p s0 [.hTail, .due t]
    let b := run .decided .bound p s0 [.due t, .hTail]
    (a.cand = .committed ∧ a.auth = .new ∧ a.env = .new ∧ a.deliv = some t) ∧
      (b.cand = .closed ∧ b.auth = .new ∧ b.env = .old ∧ b.deliv = some t) := by
  simp [run, step, init, posOk, closable, close, live, h1, h2]

/-- The gap of `asWritten_unbounded_hold`, closed: a candidate on safety hold,
then the device lost. After the deadline the first distribution due closes it
and the delivery follows under G; so does a new Level 2 from T_K, or an owner key
operation (`decided_intake_ends_block`, `decided_keyOp_ends_block`). -/
theorem decided_hold_closes (d : PosDef) (p : Par) (t : Nat) (h1 : p.dl ≤ t) (h2 : p.dueAt ≤ t) :
    let s := step .decided d p (run .decided d p init [.hold, .loseDevice]) (.due t)
    s.cand = .closed ∧ s.deliv = some t ∧ s.env = .old := by
  simp [run, step, init, closable, close, live, h1, h2]

end HeritageFormalSecurity.PsweClosure
