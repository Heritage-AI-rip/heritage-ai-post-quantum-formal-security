/-!
# P09: replay of older readbacks, callbacks and receipts

Abstract model. Base: the hybrid readbacks and callbacks, part of
Heritage 1.0. The same pattern serves both directions: the
KA's readbacks from the API, and the KA's callbacks and grant outcome receipts
to the API.

- The verifier issues a request with a fresh single-use nonce and a binding
  (owner, claim, route kind, request digest, recipient key digests).
- The signer answers only requests it was sent, signing the nonce, the binding
  and an expiry. The adversary sees every message and may replay any of them,
  or forge one: a forgery is accepted only if the signature falls, that is
  under Q when the signature is classical only. With hybrid callbacks the signature is
  hybrid (ES256 and ML-DSA-87) and does not fall.
- The verifier accepts a message only if the signature holds, the nonce is
  pending, the binding equals the pending request's, and the expiry has not
  passed; it consumes the nonce.

The model abstracts signatures as a flag (`genuine`) and the binding as a
number. Key rotation and pins are outside it.
-/

namespace HeritageFormalSecurity.ReplayFresh

structure Msg where
  nonce : Nat
  bind : Nat
  exp : Nat
  /-- Signed by the legitimate key over exactly these fields. -/
  genuine : Bool
  deriving DecidableEq, Repr

structure St where
  issued : List (Nat × Nat)
  pending : List (Nat × Nat)
  accepted : List Msg
  deriving DecidableEq, Repr

def init : St := ⟨[], [], []⟩

inductive Ev
  | issue (n b : Nat)
  | deliver (m : Msg) (t : Nat)
  deriving DecidableEq, Repr

/-- The signature check: a forgery passes only under Q with a classical-only
signature (`hybrid = false`). -/
def sigOk (q hybrid : Bool) (m : Msg) : Bool := m.genuine || (q && !hybrid)

def accepts (q hybrid : Bool) (s : St) (m : Msg) (t : Nat) : Bool :=
  sigOk q hybrid m && decide ((m.nonce, m.bind) ∈ s.pending) && decide (t < m.exp)

def step (q hybrid : Bool) (s : St) : Ev → St
  | .issue n b =>
      -- a fresh nonce: never issued before
      if n ∈ s.issued.map Prod.fst then s
      else ⟨(n, b) :: s.issued, (n, b) :: s.pending, s.accepted⟩
  | .deliver m t =>
      if accepts q hybrid s m t then
        ⟨s.issued, s.pending.filter (fun p => p.1 != m.nonce), m :: s.accepted⟩
      else s

def run (q hybrid : Bool) (s : St) : List Ev → St
  | [] => s
  | e :: es => run q hybrid (step q hybrid s e) es

def Inv (q hybrid : Bool) (s : St) : Prop :=
  (∀ m ∈ s.accepted, (m.nonce, m.bind) ∈ s.issued) ∧
  (s.accepted.map Msg.nonce).Nodup ∧
  (∀ p ∈ s.pending, p ∈ s.issued ∧ p.1 ∉ s.accepted.map Msg.nonce) ∧
  (∀ m ∈ s.accepted, sigOk q hybrid m = true)

theorem inv_init (q hybrid : Bool) : Inv q hybrid init := by
  simp [Inv, init]

theorem inv_step (q hybrid : Bool) (s : St) (e : Ev) (h : Inv q hybrid s) :
    Inv q hybrid (step q hybrid s e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e with
  | issue n b =>
    simp only [step]; split
    · exact ⟨h1, h2, h3, h4⟩
    · rename_i hn
      refine ⟨fun m hm => List.mem_cons_of_mem _ (h1 m hm), h2, ?_, h4⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨List.mem_cons_self .., ?_⟩
        intro hm
        obtain ⟨m, hm, hmn⟩ := List.mem_map.mp hm
        exact hn (List.mem_map.mpr ⟨_, h1 m hm, by simp [hmn]⟩)
      · exact ⟨List.mem_cons_of_mem _ (h3 p hp).1, (h3 p hp).2⟩
  | deliver m t =>
    simp only [step]; split
    · rename_i ha
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨hs, hp⟩, -⟩ := ha
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (h3 _ hp).1
        · exact h1 x hx
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨(h3 _ hp).2, h2⟩
      · intro p hp'
        obtain ⟨hpm, hne⟩ := List.mem_filter.mp hp'
        refine ⟨(h3 p hpm).1, ?_⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        refine ⟨?_, (h3 p hpm).2⟩
        simpa using hne
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact h4 x hx
    · exact ⟨h1, h2, h3, h4⟩

theorem inv_run (q hybrid : Bool) (es : List Ev) : ∀ s, Inv q hybrid s → Inv q hybrid (run q hybrid s es) := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (inv_step q hybrid s e h)

theorem reach_inv (q hybrid : Bool) (es : List Ev) : Inv q hybrid (run q hybrid init es) :=
  inv_run q hybrid es init (inv_init q hybrid)

/-! ## Results on every trace -/

/-- Each nonce is accepted at most once: a replayed message, or any other
message with a used nonce, is never accepted again. -/
theorem nonce_once (q hybrid : Bool) (es : List Ev) :
    ((run q hybrid init es).accepted.map Msg.nonce).Nodup :=
  (reach_inv q hybrid es).2.1

/-- Every accepted message answers a request the verifier issued, with that
request's binding: an old answer cannot serve another owner, claim or route. -/
theorem accepted_bound (q hybrid : Bool) (es : List Ev) (m : Msg)
    (hm : m ∈ (run q hybrid init es).accepted) : (m.nonce, m.bind) ∈ (run q hybrid init es).issued :=
  (reach_inv q hybrid es).1 m hm

/-- With hybrid signatures, every accepted message is genuine, under Q
too. -/
theorem hybrid_only_genuine (q : Bool) (es : List Ev) (m : Msg)
    (hm : m ∈ (run q true init es).accepted) : m.genuine = true := by
  have := (reach_inv q true es).2.2.2 m hm
  simpa [sigOk] using this

/-- Classically, every accepted message is genuine. -/
theorem classical_only_genuine (hybrid : Bool) (es : List Ev) (m : Msg)
    (hm : m ∈ (run false hybrid init es).accepted) : m.genuine = true := by
  have := (reach_inv false hybrid es).2.2.2 m hm
  simpa [sigOk] using this

/-- A replay after acceptance changes nothing. -/
theorem replay_refused (q hybrid : Bool) (es : List Ev) (m : Msg) (t : Nat)
    (hm : m ∈ (run q hybrid init es).accepted) :
    step q hybrid (run q hybrid init es) (.deliver m t) = run q hybrid init es := by
  have h3 := (reach_inv q hybrid es).2.2.1
  simp only [step]
  split
  · rename_i ha
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact absurd (List.mem_map.mpr ⟨m, hm, rfl⟩) (h3 _ ha.1.2).2
  · rfl

/-! ## Examples -/

/-- An answer for request 7 (binding 1) is accepted once; replayed, and replayed
against a later request 8 for another binding, it is refused; an expired answer
is refused. -/
example :
    let m : Msg := ⟨7, 1, 100, true⟩
    let s := run false true init [.issue 7 1, .deliver m 10, .deliver m 11, .issue 8 2, .deliver m 12,
      .deliver ⟨8, 2, 50, true⟩ 60]
    s.accepted = [m] := by
  decide

end HeritageFormalSecurity.ReplayFresh
