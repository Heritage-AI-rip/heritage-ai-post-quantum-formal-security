/-!
# Publication of a release generation, with withdrawals

Refines the `atPublish` rule of `ReleaseCoverage` towards a buildable form,
over any number of check-ins:

- `pub` is the generation K serves for a release. A check-in opens a successor
  with generation `nxt`, any generation above the previous successor: after an
  unrecorded check-in that K did record and a restore of K's head, the next
  successor skips a generation. H selects `hSel`, which is `pub` or, once H has
  the complete successor, `nxt`.
- `nxt` is the generation of the open attempt, any generation above the
  published one; no step assumes the literal `pub + 1`.
- A check-in (`checkIn t g`) records the presence at once and opens the
  successor `g`. If H has already selected a successor that K has not yet
  published (the publication proof is in flight or lost), the check-in first
  applies H's current selection under K's owner lock (`applySel`). The
  parent at H (`hCommit`), the Share B set at K (`kChild`) and the child
  receipts at H (`hChild`) follow. `abandon c` ends an
  incomplete successor (the closing of an unrecorded check-in, or an
  adoption); with `c = false`, K keeps what it had stored for it (K ahead of
  H).
- H selects the complete successor (`hSelect`); K applies that selection with
  a proof naming the generation (`kPublish g`): under K's owner lock it
  publishes `g`, whatever the gap from `pub`, and retires every lower
  generation in one step.
- Withdrawals are per sealed package: H records the withdrawal and suspends the
  package (`withdrawH k`); K applies the revision under the owner lock
  (`withdrawK k`), possibly much later. A grant is prepared at H
  (`grantPrep k`) and committed at K (`grantCommit k t`).

Results:

- Coverage over every trace: the generation H selects is always served by K
  with its Share B (`covered_always`); ending a successor never touches the
  published one (`abandon_keeps_pub`); K serves only the published generation
  and the one H selects, never a skipped one (`serves_only_selected`).
- Publication is once and only on H's selection: it needs H's selection of
  that very generation, complete at K (`publish_needs_selection`); repeating
  the same proof changes nothing (`publish_idempotent`), and a proof for a
  generation that is not the open successor is inert (`stale_publish_inert`);
  every generation below the published one is gone, the skipped ones included
  (`retired_below_pub`, `skip_example`).
- A check-in while the publication proof is in flight counts the presence at
  once and publishes H's selection first (`checkIn_in_flight`); ending a
  successor that H selects is refused (`selected_not_cleaned`); a lost proof
  followed by a check-in (`lost_proof_example`).
- No early release: the presence only moves forward (`presence_mono`), and a
  grant waits the window after the latest presence (`grant_waits`).
- A still authorized package is released when due, from whichever generation
  H selects, without the owner (`authorized_releases_when_due`).
- Withdrawals: if K's commit of a grant asks H's current authority for the
  package, no package is released while H holds its withdrawal
  (`withdrawn_never_released`), even when K has not yet applied it; and once K
  has applied it, K refuses on its own (`k_revision_refuses`). If K's commit
  relied only on K's revision, a grant prepared before the withdrawal and
  committed while K is unreachable releases the withdrawn package
  (`stale_prep_releases`).

A rotation of the authority generation (`rekey`) keeps only K's published
set; it first applies H's current selection, as a check-in does
(`rekey_keeps_selection`); without that, a rotation between H's selection and
K's publication leaves no set that both select
(`rekey_unguarded_loses_selection`).

Not modelled: the authority generation itself, terminal erasure,
revocation of devices, the beneficiary's session, and the contents of a
package (a package is withdrawn whole, the stricter unit).
-/

namespace HeritageFormalSecurity.ReleasePublication

def upd (f : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = k then b else f j

/-- Every generation below `g` gone, the others as in `f`. -/
def below (f : Nat → Bool) (g : Nat) : Nat → Bool :=
  fun j => if j < g then false else f j

structure S where
  pub : Nat
  nxt : Nat
  hSel : Nat
  att : Bool
  hC : Bool
  kCh : Bool
  hCh : Bool
  kB : Nat → Bool
  presence : Nat
  hSusp : Nat → Bool
  kRev : Nat → Bool
  prep : Nat → Bool
  rel : Nat → Bool
  relW : Nat → Bool

/-- Generation 0 published and complete; last presence `p`. -/
def init (p : Nat) : S :=
  { pub := 0, nxt := 0, hSel := 0, att := false, hC := false, kCh := false,
    hCh := false, kB := fun g => g == 0, presence := p, hSusp := fun _ => false,
    kRev := fun _ => false, prep := fun _ => false, rel := fun _ => false,
    relW := fun _ => false }

inductive Ev
  | checkIn (t g : Nat)
  | hCommit
  | kChild
  | hChild
  | abandon (clean : Bool)
  | hSelect
  | kPublish (g : Nat)
  | withdrawH (k : Nat)
  | withdrawK (k : Nat)
  | grantPrep (k : Nat)
  | grantCommit (k t : Nat)
  | rekey

/-- K serves generation `g` for a release: the published one, or the one H has
selected. -/
def serves (s : S) (g : Nat) : Bool :=
  s.kB g && (g == s.pub || g == s.hSel)

/-- K applies H's current selection under the owner lock: if H selects a
generation other than the published one, K publishes it and retires every
lower generation, as `kPublish` would. A check-in does this first, so a
publication proof that is still in flight is not needed. -/
def applySel (s : S) : S :=
  if s.hSel != s.pub then
    { s with pub := s.hSel, kB := below s.kB s.hSel, att := false, hC := false,
             kCh := false, hCh := false } else s

/-- A rotation of the authority generation at K: K keeps only its published
set and drops every other set, the open attempt included. -/
def dropOld (s : S) : S :=
  { s with kB := fun g => g == s.pub && s.kB g, att := false, hC := false,
           kCh := false, hCh := false }

/-- One step. `asksH`: K's commit of a grant asks H's current authority for the
package. `w`: the window after the latest presence. -/
def step (asksH : Bool) (w : Nat) (s : S) : Ev → S
  | .checkIn t g =>
      let s' := applySel s
      if !s'.att && decide (s'.nxt < g) && decide (s'.presence ≤ t) then
        { s' with att := true, nxt := g, hC := false, kCh := false, hCh := false,
                  presence := t } else s
  | .hCommit => if s.att && !s.hC then { s with hC := true } else s
  | .kChild =>
      if s.att && s.hC then { s with kCh := true, kB := upd s.kB s.nxt true } else s
  | .hChild => if s.att && s.kCh then { s with hCh := true } else s
  | .abandon c =>
      if s.att && s.hSel == s.pub then
        { s with att := false, hC := false, kCh := false, hCh := false,
                 kB := if c then upd s.kB s.nxt false else s.kB } else s
  | .hSelect =>
      if s.att && s.hC && s.hCh && s.kCh then { s with hSel := s.nxt } else s
  | .kPublish g =>
      if g == s.nxt && s.hSel == g && decide (s.pub < g) && s.kB g then
        { s with pub := g, kB := below s.kB g, att := false, hC := false,
                 kCh := false, hCh := false } else s
  | .withdrawH k => { s with hSusp := upd s.hSusp k true }
  | .withdrawK k => if s.hSusp k then { s with kRev := upd s.kRev k true } else s
  | .grantPrep k => if !s.hSusp k then { s with prep := upd s.prep k true } else s
  | .grantCommit k t =>
      if s.prep k && !s.kRev k && (!asksH || !s.hSusp k) && serves s s.hSel
          && decide (s.presence + w ≤ t) then
        { s with rel := upd s.rel k true,
                 relW := if s.hSusp k then upd s.relW k true else s.relW } else s
  | .rekey => dropOld (applySel s)

def run (asksH : Bool) (w : Nat) (s : S) : List Ev → S
  | [] => s
  | e :: es => run asksH w (step asksH w s e) es

/-! ## Coverage -/

def inv (s : S) : Prop :=
  s.kB s.pub = true ∧
  s.pub ≤ s.nxt ∧
  (s.att = true → s.pub < s.nxt) ∧
  (s.hSel = s.pub ∨ (s.hSel = s.nxt ∧ s.kB s.nxt = true ∧ s.att = true)) ∧
  (s.kCh = true → s.kB s.nxt = true) ∧
  (∀ g, g < s.pub → s.kB g = false)

theorem inv_init (p : Nat) : inv (init p) := by
  refine ⟨rfl, Nat.le_refl 0, (fun h => by simp [init] at h), Or.inl rfl,
    (fun h => by simp [init] at h), fun g hg => ?_⟩
  simp [init] at hg

@[simp] theorem dropOld_presence (s : S) : (dropOld s).presence = s.presence := rfl

@[simp] theorem dropOld_relW (s : S) : (dropOld s).relW = s.relW := rfl

@[simp] theorem applySel_presence (s : S) : (applySel s).presence = s.presence := by
  unfold applySel; split <;> rfl

@[simp] theorem applySel_relW (s : S) : (applySel s).relW = s.relW := by
  unfold applySel; split <;> rfl

/-- Applying H's selection keeps the invariant and leaves H selecting the
published generation. -/
theorem applySel_inv (s : S) (h : inv s) :
    inv (applySel s) ∧ (applySel s).hSel = (applySel s).pub := by
  obtain ⟨h1, h0, ha, h2, h3, h4⟩ := h
  unfold applySel; split
  · rename_i hc
    have hne : s.hSel ≠ s.pub := by simpa using hc
    rcases h2 with h2 | ⟨h2, hb, hat⟩
    · exact absurd h2 hne
    · have hlt := ha hat
      refine ⟨⟨?_, by dsimp only; omega, (fun h => by simp at h), Or.inl rfl,
        (fun h => by simp at h), ?_⟩, rfl⟩
      · simp [below, h2, hb]
      · intro g hg; dsimp only at hg ⊢; simp only [below]; split
        · rfl
        · omega
  · rename_i hc
    have hs : s.hSel = s.pub := by simpa using hc
    exact ⟨⟨h1, h0, ha, h2, h3, h4⟩, hs⟩

theorem inv_step (a : Bool) (w : Nat) (s : S) (e : Ev) (h : inv s) : inv (step a w s e) := by
  obtain ⟨h1, h0, ha, h2, h3, h4⟩ := h
  cases e with
  | checkIn t g =>
    obtain ⟨⟨k1, k0, -, -, -, k4⟩, hsp⟩ := applySel_inv s ⟨h1, h0, ha, h2, h3, h4⟩
    simp only [step]; split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨k1, by dsimp only; omega, (fun _ => by dsimp only; omega), Or.inl hsp,
        (fun h => by simp at h), k4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | hCommit =>
    simp only [step]; split
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | kChild =>
    simp only [step]; split
    · rename_i hc
      have hlt : s.pub < s.nxt := ha (by simp_all)
      refine ⟨?_, h0, ha, ?_, ?_, ?_⟩
      · dsimp only; simp only [upd]; split
        · omega
        · exact h1
      · rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h2.1, by simp [upd], h2.2.2⟩
      · intro _; simp [upd]
      · intro g hg; dsimp only at hg ⊢; simp only [upd]; split
        · omega
        · exact h4 g hg
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | hChild =>
    simp only [step]; split
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | abandon c =>
    simp only [step]; split
    · rename_i hc
      have hs : s.hSel = s.pub := by simp_all
      have hlt : s.pub < s.nxt := ha (by simp_all)
      refine ⟨?_, h0, (fun h => by simp at h), Or.inl hs, (fun h => by simp at h), ?_⟩
      · dsimp only; cases c
        · exact h1
        · simp only [ite_true, upd]; split
          · omega
          · exact h1
      · intro g hg; dsimp only at hg ⊢; cases c
        · exact h4 g hg
        · simp only [ite_true, upd]; split
          · omega
          · exact h4 g hg
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | hSelect =>
    simp only [step]; split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨h1, h0, ha, Or.inr ⟨rfl, h3 hc.2, hc.1.1.1⟩, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | kPublish g =>
    simp only [step]; split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hg, hsel⟩, hlt⟩, hb⟩ := hc
      subst hg
      refine ⟨?_, Nat.le_refl _, (fun h => by simp at h), Or.inl hsel,
        (fun h => by simp at h), ?_⟩
      · dsimp only; simp only [below]; split
        · omega
        · exact hb
      · intro g' hg'; dsimp only at hg' ⊢; simp only [below]; split
        · rfl
        · omega
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | withdrawH k => exact ⟨h1, h0, ha, h2, h3, h4⟩
  | withdrawK k =>
    simp only [step]; split
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | grantPrep k =>
    simp only [step]; split
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | grantCommit k t =>
    simp only [step]; split
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
    · exact ⟨h1, h0, ha, h2, h3, h4⟩
  | rekey =>
    obtain ⟨⟨k1, k0, -, -, -, k4⟩, hsp⟩ := applySel_inv s ⟨h1, h0, ha, h2, h3, h4⟩
    simp only [step, dropOld]
    refine ⟨by simp [k1], k0, (fun h => by simp at h), Or.inl hsp, (fun h => by simp at h), ?_⟩
    intro g hg
    have := k4 g hg
    simp [this]

theorem inv_run (a : Bool) (w : Nat) (s : S) (es : List Ev) (h : inv s) :
    inv (run a w s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step a w s e h)

theorem covered_of_inv (s : S) (h : inv s) : serves s s.hSel = true := by
  obtain ⟨h1, -, -, h2, -, -⟩ := h
  rcases h2 with h2 | ⟨h2, hb, -⟩
  · simp [serves, h2, h1]
  · simp [serves, h2, hb]

/-- Over every trace, whatever the client does or stops doing, K serves the
generation H selects. -/
theorem covered_always (a : Bool) (w p : Nat) (es : List Ev) :
    serves (run a w (init p) es) (run a w (init p) es).hSel = true :=
  covered_of_inv _ (inv_run a w (init p) es (inv_init p))

/-- Every generation below the published one is gone, skipped ones included. -/
theorem retired_below_pub (a : Bool) (w p : Nat) (es : List Ev) (g : Nat)
    (hg : g < (run a w (init p) es).pub) : (run a w (init p) es).kB g = false :=
  (inv_run a w (init p) es (inv_init p)).2.2.2.2.2 g hg

/-- K serves only the published generation and the one H selects. -/
theorem serves_only_selected (s : S) (g : Nat) (h : serves s g = true) :
    g = s.pub ∨ g = s.hSel := by
  simp only [serves, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.2

theorem abandon_keeps_pub (a : Bool) (w : Nat) (s : S) (c : Bool) (h : inv s) :
    (step a w s (.abandon c)).pub = s.pub ∧
    (step a w s (.abandon c)).kB s.pub = s.kB s.pub := by
  have := inv_step a w s (.abandon c) h
  simp only [step]; split
  · rename_i hc
    have hlt : s.pub < s.nxt := h.2.2.1 (by simp_all)
    refine ⟨rfl, ?_⟩
    cases c
    · rfl
    · simp only [ite_true, upd]; split
      · omega
      · rfl
  · exact ⟨rfl, rfl⟩

/-- A residual and a restore, then a publication that skips a generation: the
published generation and the skipped one are both retired. -/
theorem skip_example :
    let s := run true 0 (init 0)
      [.checkIn 1 1, .hCommit, .kChild, .abandon false,
       .checkIn 2 2, .hCommit, .kChild, .hChild, .hSelect, .kPublish 2]
    s.pub = 2 ∧ s.kB 0 = false ∧ s.kB 1 = false ∧ s.kB 2 = true := by
  decide

/-! ## A check-in while the publication proof is in flight -/

/-- H has selected the complete successor and K has not yet received the
proof. The next check-in counts the presence at once, publishes H's selection
first, and leaves it served: nothing H selected is cleaned. -/
theorem checkIn_in_flight (a : Bool) (w : Nat) (s : S) (t g : Nat) (h : inv s)
    (hs : s.hSel ≠ s.pub) (hg : s.nxt < g) (ht : s.presence ≤ t) :
    (step a w s (.checkIn t g)).presence = t ∧
    (step a w s (.checkIn t g)).pub = s.hSel ∧
    (step a w s (.checkIn t g)).kB s.hSel = true ∧
    serves (step a w s (.checkIn t g)) (step a w s (.checkIn t g)).hSel = true := by
  have hinv := inv_step a w s (.checkIn t g) h
  obtain ⟨-, -, -, h2, -, -⟩ := h
  rcases h2 with h2 | ⟨h2, hb, -⟩
  · exact absurd h2 hs
  · have hsel : applySel s =
        { s with pub := s.hSel, kB := below s.kB s.hSel, att := false, hC := false,
                 kCh := false, hCh := false } := by
      unfold applySel; simp [hs]
    have hstep : step a w s (.checkIn t g) =
        { applySel s with att := true, nxt := g, hC := false, kCh := false, hCh := false,
                          presence := t } := by
      simp only [step]; rw [hsel]; simp [h2, hg, ht]
    refine ⟨by rw [hstep], by rw [hstep, hsel], ?_, covered_of_inv _ hinv⟩
    rw [hstep, hsel]; simp [below, h2, hb]

/-- While H selects a successor, ending it is refused: K does not clean what H
has selected. -/
theorem selected_not_cleaned (a : Bool) (w : Nat) (s : S) (c : Bool)
    (hs : s.hSel ≠ s.pub) : step a w s (.abandon c) = s := by
  simp [step, hs]

/-- The proof of the selection of 1 is lost and the next check-in comes before
any grant: the presence counts at once, 1 is published and 0 retired, and the
new successor 2 is open. The late proof for 1 is then inert
(`stale_publish_inert`). -/
theorem lost_proof_example :
    let s := run true 0 (init 0)
      [.checkIn 1 1, .hCommit, .kChild, .hChild, .hSelect, .checkIn 2 2]
    s.presence = 2 ∧ s.pub = 1 ∧ s.kB 0 = false ∧ s.kB 1 = true ∧ s.nxt = 2 ∧
      s.att = true := by
  decide

/-! ## A rotation of the authority generation -/

/-- A rotation that first applies H's current selection keeps the generation H
selects served. -/
theorem rekey_keeps_selection (a : Bool) (w : Nat) (s : S) (h : inv s) :
    serves (step a w s .rekey) (step a w s .rekey).hSel = true :=
  covered_of_inv _ (inv_step a w s .rekey h)

/-- A rotation that keeps only K's published set, while H has selected a
complete successor that K has not yet published, leaves H selecting a
generation that K no longer holds. -/
theorem rekey_unguarded_loses_selection :
    let s := run true 0 (init 0) [.checkIn 1 1, .hCommit, .kChild, .hChild, .hSelect]
    s.hSel = 1 ∧ serves s 1 = true ∧ serves (dropOld s) s.hSel = false := by
  decide

/-- The model's rotation also closes H's open attempt: after it, H cannot
select the attempt that K dropped. -/
theorem rekey_closes_attempt (a : Bool) (w : Nat) (s : S) :
    step a w (step a w s .rekey) .hSelect = step a w s .rekey := by
  simp [step, dropOld]

/-- A rotation that drops K's other sets but leaves H's open attempt alive. H
has committed its parent and holds K's child receipt, but has not selected
yet. After the rotation H completes its selection of a generation that K no
longer holds. -/
def dropOldKOnly (s : S) : S :=
  { s with kB := fun g => g == s.pub && s.kB g }

theorem rekey_in_flight_unfenced_loses_selection :
    let s := run true 0 (init 0) [.checkIn 1 1, .hCommit, .kChild, .hChild]
    let r := dropOldKOnly (applySel s)
    s.hSel = s.pub ∧ (step true 0 r .hSelect).hSel = 1 ∧
      serves (step true 0 r .hSelect) 1 = false := by
  decide

/-! ## Publication once, and only on H's selection -/

theorem publish_needs_selection (a : Bool) (w : Nat) (s : S) (g : Nat)
    (h : (step a w s (.kPublish g)).pub ≠ s.pub) :
    s.hSel = g ∧ g = s.nxt ∧ s.pub < g ∧ s.kB g = true := by
  simp only [step] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.2, hc.1.1.1, hc.1.2, hc.2⟩
  · exact absurd rfl h

theorem stale_publish_inert (a : Bool) (w : Nat) (s : S) (g : Nat) (hg : g ≠ s.nxt) :
    step a w s (.kPublish g) = s := by
  simp [step, hg]

theorem publish_idempotent (a : Bool) (w : Nat) (s : S) (g : Nat) :
    step a w (step a w s (.kPublish g)) (.kPublish g) = step a w s (.kPublish g) := by
  by_cases hc : (g == s.nxt && s.hSel == g && decide (s.pub < g) && s.kB g) = true
  · have h1 : step a w s (.kPublish g) =
        { s with pub := g, kB := below s.kB g, att := false, hC := false,
                 kCh := false, hCh := false } := by
      simp only [step]; split <;> simp_all
    rw [h1]
    simp [step]
  · have h1 : step a w s (.kPublish g) = s := by
      simp only [step]; split <;> simp_all
    rw [h1, h1]

/-! ## No early release -/

theorem presence_mono (a : Bool) (w : Nat) (s : S) (e : Ev) :
    s.presence ≤ (step a w s e).presence := by
  cases e <;> simp only [step] <;> (try split) <;> simp_all

theorem grant_waits (a : Bool) (w : Nat) (s : S) (k t : Nat)
    (h0 : s.rel k = false) (h1 : (step a w s (.grantCommit k t)).rel k = true) :
    s.presence + w ≤ t := by
  simp only [step] at h1
  split at h1
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · simp_all

/-! ## Release without the owner -/

theorem authorized_releases_when_due (a : Bool) (w p : Nat) (es : List Ev) (k t : Nat)
    (hp : (run a w (init p) es).prep k = true) (hk : (run a w (init p) es).kRev k = false)
    (hh : (run a w (init p) es).hSusp k = false)
    (ht : (run a w (init p) es).presence + w ≤ t) :
    (step a w (run a w (init p) es) (.grantCommit k t)).rel k = true := by
  have hc := covered_always a w p es
  generalize run a w (init p) es = s at *
  simp [step, hp, hk, hh, hc, ht, upd]

/-! ## Withdrawals -/

theorem withdrawn_never_released (w p : Nat) (es : List Ev) (k : Nat) :
    (run true w (init p) es).relW k = false := by
  suffices ∀ s : S, (∀ j, s.relW j = false) → ∀ j, (run true w s es).relW j = false from
    this _ (fun _ => rfl) k
  induction es with
  | nil => intro s h; exact h
  | cons e es ih =>
    intro s h
    apply ih
    intro j
    cases e <;> simp only [step] <;> (try split) <;> (try simp_all)

theorem k_revision_refuses (a : Bool) (w : Nat) (s : S) (k t : Nat) (h : s.kRev k = true) :
    step a w s (.grantCommit k t) = s := by
  simp [step, h]

/-- K's commit relies only on K's revision: a grant prepared before the
withdrawal and committed while K has not applied it releases the package. -/
theorem stale_prep_releases :
    (run false 0 (init 0) [.grantPrep 7, .withdrawH 7, .grantCommit 7 0]).relW 7 = true := by
  decide

end HeritageFormalSecurity.ReleasePublication
