/-!
# Maturity of the owner Level 2 Share A under the maturity options

Abstract model of the candidate design and of two design options: D1, Share A
rewritten at each heartbeat; D2, a share held by a third party.

Time is a natural number (seconds). `S` is the seal delay of a Share A
written at time `w`: it matures at `w + S`. Under the current design Share A
is written only at onboarding and at each new generation (rekey or recovery).
Under D1 it is also rewritten at each heartbeat, replacing the previous row.
-/

namespace HeritageFormalSecurity.ShareAMaturity

/-- A Share A written at `w` with seal delay `S` is open at time `t`. -/
def mature (S w t : Nat) : Prop := w + S ≤ t

instance (S w t : Nat) : Decidable (mature S w t) := by unfold mature; infer_instance

/-! ## Current design: once mature, a snapshot taken at any later time is mature -/

theorem current_snapshot_mature_at_capture (S g t : Nat) (h : g + S ≤ t) :
    mature S g t := h

/-! ## Item 1: D1, maturity as a function of capture time

A copy taken at `t`, with last write `w ≤ t` and next write `w' > t`, holds
the row written at `w`. If writes are never more than `S` apart, it is not
mature at capture and the thief waits `w + S - t > 0`. -/

theorem rewrite_not_mature_at_capture (S w w' t : Nat)
    (_hwt : w ≤ t) (htw' : t < w') (hgap : w' ≤ w + S) : ¬ mature S w t := by
  unfold mature; omega

theorem rewrite_wait_lower_bound (S w w' t : Nat)
    (htw' : t < w') (hgap : w' ≤ w + S) : w + S - t ≥ (w + S - w') + 1 := by omega

/-! ## Item 2: late heartbeat window

Between two writes `w < w'` some capture time sees a mature row iff the gap
exceeds the seal delay. Hence the condition: the largest gap the system
tolerates before the death flow starts (deadline `G`, grace included) must not
exceed the seal delay. -/

theorem late_window_iff (S w w' : Nat) :
    (∃ t, w ≤ t ∧ t < w' ∧ mature S w t) ↔ w + S < w' := by
  unfold mature
  constructor
  · rintro ⟨t, h1, h2, h3⟩; omega
  · intro h; exact ⟨w + S, by omega, h, Nat.le_refl _⟩

theorem no_late_window_if_deadline_le_seal (S G w w' : Nat)
    (hG : G ≤ S) (hw' : w' ≤ w + G) : ¬ ∃ t, w ≤ t ∧ t < w' ∧ mature S w t := by
  rw [late_window_iff]; omega

/-! ## Item 3: snapshot versus persistent adversary

A generation starts at `g` and is replaced at `g'` (a rekey). Under a fresh
root at each rekey the root changes at `g'`; under the current root-preserving design
it does not. The adversary also holds the KA factor of the generation
(both domains). -/

/-- Snapshot of the Heritage DB at `t` (last write `w`, generation `[g, g')`):
it yields the current root at time `u` iff the row is mature at `u` and, with
fresh roots, no rekey happened before `u`. -/
def snapshotGivesCurrent (freshRoot : Bool) (S w g' u : Nat) : Prop :=
  mature S w u ∧ (freshRoot = true → u < g')

/-- Persistent read access: at `u` the adversary has every row written so
far, including the one written at generation start `g`. -/
def persistentGivesCurrent (S g u : Nat) : Prop := mature S g u

/-- Root-preserving design (current or D1 alone): a snapshot gives the current
root forever after it matures. -/
theorem preserving_snapshot_forever (S w g' u : Nat) (h : w + S ≤ u) :
    snapshotGivesCurrent false S w g' u :=
  ⟨h, fun h' => by cases h'⟩

/-- D1 with a fresh root at each rekey: a rekey inside the maturity delay leaves the thief with
a stale root only. -/
theorem d1B_rekey_before_maturity_defeats_snapshot (S w g' u : Nat)
    (hrekey : g' ≤ w + S) : ¬ snapshotGivesCurrent true S w g' u := by
  rintro ⟨hm, hc⟩; have := hc rfl; unfold mature at hm; omega

/-- Persistent access is unaffected by D1: the current root is reachable as
soon as the current generation is `S` old, whatever the heartbeats do. -/
theorem persistent_independent_of_heartbeats (S g u : Nat) :
    persistentGivesCurrent S g u ↔ g + S ≤ u := Iff.rfl

/-! ## Item 4: liveness of owner Level 2 under D1 and the approval bound INV-D2

INV-D2: `M ≤ T_a + F_seal - 24 h + 60 s`, because R was fetched at or
before `T_req ≤ T_a - 24 h`. Under D1, `M = r + S + 60` where `r` is the last
renewal. The bound holds iff no renewal happens after `T_req`. -/

def day : Nat := 86400

theorem invD2_bound_holds_if_no_renewal_after_request (S r Treq Ta : Nat)
    (hr : r ≤ Treq) (hreq : Treq + day ≤ Ta) :
    r + S + 60 + day ≤ Ta + S + 60 := by
  unfold day at *; omega

/-- Counterexample: a renewal at approval time breaks the bound. -/
example : ¬ (let S := 30 * day; let Ta := 100 * day; let r := Ta;
    r + S + 60 + day ≤ Ta + S + 60) := by decide

/-- Owner who lost the device: no renewal after the last heartbeat `h`, so
Share A opens at `h + S`, a bounded delay after the last heartbeat. -/
theorem rewrite_owner_recovery_opens (S h : Nat) : mature S h (h + S) := Nat.le_refl _

/-! ## Item 5: D2, three shares -/

inductive Domain | heritage | ka | third
  deriving DecidableEq, Repr

/-- A coalition reconstructs the root after maturity iff it holds every share. -/
def reconstructs (d2 : Bool) (c : List Domain) : Bool :=
  c.contains .heritage && c.contains .ka && (!d2 || c.contains .third)

/-- Without D2 the two Heritage-run domains suffice; with D2 they do not. -/
example : reconstructs false [.heritage, .ka] = true := by decide
example : reconstructs true [.heritage, .ka] = false := by decide
example : reconstructs true [.heritage, .ka, .third] = true := by decide

/-- Liveness under D2: Level 2 needs the third party to release its share. -/
theorem d2_level2_needs_third (c : List Domain)
    (h : reconstructs true c = true) : c.contains .third = true := by
  unfold reconstructs at h; simp at h; simpa using h.2

/-! ## Item 7: refinements of the model limits against the candidate design

(a) Seal base. The client seals to `R = L + F*28800` with `L` the latest
round it fetched. Round arithmetic
is exact (3 s per round), so the row opens at an absolute time `o`, fixed by
`L`, not by the server's heartbeat time `h`. A stale `L` or a delay between
fetch and commit makes `o < h + S`. The server checks only `R > 0`.
A server check `h + S ≤ o + δ` bounds every late window by `δ`.
-/

/-- A stored row that opens at `o`, stored on `[h, w')`, is seen mature at
some capture time iff `o < w'`. -/
theorem open_window_iff (o h w' : Nat) (hho : h ≤ o) :
    (∃ t, h ≤ t ∧ t < w' ∧ o ≤ t) ↔ o < w' := by
  constructor
  · rintro ⟨t, _, h2, h3⟩; omega
  · intro hw; exact ⟨o, hho, hw, Nat.le_refl _⟩

/-- Without a server check, a stale `L` gives a window inside the tolerated
gap even with `S = G`: here `S = G = 1000`, the row opens 500 early, and the
next heartbeat arrives on time at `h + 900`. -/
example : let h := 0; let S := 1000; let G := 1000; let o := h + S - 500;
    let w' := h + 900; w' ≤ h + G ∧ G ≤ S ∧ o < w' := by decide

/-- With the server check `h + S ≤ o + δ` and `G ≤ S`, any capture that sees
a mature row lies in the last `δ` before the next heartbeat. -/
theorem server_check_bounds_window (o h w' S G δ t : Nat)
    (hchk : h + S ≤ o + δ) (hG : G ≤ S) (hw' : w' ≤ h + G)
    (ht : o ≤ t) (htw : t < w') : w' - t ≤ δ := by omega

/-- With the server check and `G + δ ≤ S`, no window exists. -/
theorem server_check_closes_window (o h w' S G δ : Nat)
    (hchk : h + S ≤ o + δ) (hG : G + δ ≤ S) (hw' : w' ≤ h + G) :
    ¬ ∃ t, h ≤ t ∧ t < w' ∧ o ≤ t := by
  rintro ⟨t, _, h2, h3⟩; omega

/-! (b) The shorter-interval rule under renewal. A preferences change that shortens the interval to
`F' < F` gives the deadline `max(h + F, h + F')` (owner
with release material) and is allowed iff the barrier `M = o + 60` of the
latest Share A does not exceed it. Under D1
each heartbeat renews the row, so `o = h + S` with `S ≥ F`: every decrease is
refused, and the availability time returned is never reached while the owner
keeps checking in. -/

theorem decrease_refused_under_renewal (h S F F' : Nat)
    (hS : F ≤ S) (hF' : F' < F) : ¬ (h + S + 60 ≤ max (h + F) (h + F')) := by
  rw [Nat.max_def]; split <;> omega

/-- Under the current design the row is not renewed (`o = g + S`, fixed), so a
decrease becomes allowed once the last check-in `h` is late enough. -/
example : let g := 0; let S := 30 * day; let F := 30 * day; let F' := 7 * day;
    let h := 30 * day; g + S + 60 ≤ max (h + F) (h + F') := by decide

/-! ## Item 8: non-simultaneous copies and H backup retention

Under D1 every renewal re-encrypts the same Share A bytes
(`A_g = K_owner xor HKDF(F_g, ...)`, deterministic per generation), so any
retained ciphertext of the generation is as good as the current one. An
adversary whose H copies reach back `B` before capture time `t` holds the row
that was current at `t - B`, written at some `w0 <= t - B`. That row opens at
`w0 + S`. -/

/-- The oldest retained row opens no later than `t + S - B`. -/
theorem retained_row_opens_by (S B t w0 : Nat) (hw0 : w0 + B ≤ t) :
    w0 + S ≤ t + S - B := by omega

/-- If H copies are retained at least `S`, a capture at `t` holds a row that is
already mature: D1 gives no delay at all. -/
theorem rewrite_void_if_retention_ge_seal (S B t w0 : Nat) (hw0 : w0 + B ≤ t)
    (hB : S ≤ B) : mature S w0 t := by
  unfold mature; omega

/-- The best delay D1 can give against retained copies is `S - B`. -/
theorem rewrite_delay_bounded_by_retention (S B t w0 : Nat) (hw0 : w0 + B ≤ t) :
    w0 + S - t ≤ S - B := by omega

end HeritageFormalSecurity.ShareAMaturity
