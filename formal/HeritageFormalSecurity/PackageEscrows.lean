/-!
# Package keys, escrows and edits across owner rekeys (options B and C)

Abstract symbolic model of the candidate design. Keys are opaque
identifiers; an escrow can be opened only with its
wrapping root, a body only with its package key (perfect symmetric crypto).

The adversary holds a set of opened roots and copies of escrows and bodies,
possibly taken at different times. `readable` says whether a body copy can be
decrypted from that knowledge.
-/

namespace HeritageFormalSecurity.PackageEscrows

/-- Escrow of package `pkg`: package key `kpack` wrapped under `root`. -/
structure Escrow where
  pkg : Nat
  root : Nat
  kpack : Nat
  deriving DecidableEq, Repr

/-- Encrypted body of package `pkg` under `kpack`. -/
structure Body where
  pkg : Nat
  kpack : Nat
  deriving DecidableEq, Repr, Inhabited

structure Vault where
  root : Nat
  escrows : List Escrow
  bodies : List Body
  deriving Repr

/-- Package keys obtainable from opened roots and copied escrows. -/
def obtainable (roots : List Nat) (escrows : List Escrow) : List Nat :=
  (escrows.filter (fun e => decide (e.root ∈ roots))).map (·.kpack)

def readable (roots : List Nat) (escrows : List Escrow) (b : Body) : Prop :=
  b.kpack ∈ obtainable roots escrows

instance (roots : List Nat) (escrows : List Escrow) (b : Body) :
    Decidable (readable roots escrows b) := by
  unfold readable; infer_instance

/-- Option B rekey: fresh root, every escrow rewritten under it, K_pack kept,
superseded escrows deleted (the old list is replaced). -/
def rekeyTwoCommit (v : Vault) (newRoot : Nat) : Vault :=
  { v with root := newRoot,
           escrows := v.escrows.map (fun e => { e with root := newRoot }) }

/-- Option C rekey: as B, plus a fresh K_pack and re-encryption of every body.
`fresh pkg` is the new key of package `pkg`. -/
def rekeyC (v : Vault) (newRoot : Nat) (fresh : Nat → Nat) : Vault :=
  { root := newRoot,
    escrows := v.escrows.map (fun e => { e with root := newRoot, kpack := fresh e.pkg }),
    bodies := v.bodies.map (fun b => { b with kpack := fresh b.pkg }) }

/-- Edit with a fresh key (B and C): the body and escrow of `pkg` are replaced. -/
def editFresh (v : Vault) (pkg k : Nat) : Vault :=
  { v with
    escrows := { pkg, root := v.root, kpack := k } :: v.escrows.filter (·.pkg ≠ pkg),
    bodies := { pkg, kpack := k } :: v.bodies.filter (·.pkg ≠ pkg) }

/-! ## Option B: what holds -/

/-- After a B rekey every current escrow is under the new root. -/
theorem rekey_escrow_root (v : Vault) (r : Nat) :
    ∀ e ∈ (rekeyTwoCommit v r).escrows, e.root = r := by
  intro e he
  simp [rekeyTwoCommit] at he
  obtain ⟨a, _, rfl⟩ := he
  rfl

/-- The old root opens no escrow written by a B rekey. -/
theorem rekey_old_root_opens_nothing (v : Vault) (r : Nat) (hFresh : r ≠ v.root) :
    obtainable [v.root] (rekeyTwoCommit v r).escrows = [] := by
  unfold obtainable
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he
  have := rekey_escrow_root v r e he
  simp [this, hFresh]

/-- A body written by an edit after the rekey, with a key that appears in no
escrow the adversary holds, is unreadable whatever roots the adversary has
opened: old-generation material does not reach K_pack written after the rekey. -/
theorem edit_after_rekey_unreadable (roots : List Nat) (copied : List Escrow)
    (pkg k : Nat) (hFreshK : ∀ e ∈ copied, e.kpack ≠ k) :
    ¬ readable roots copied { pkg, kpack := k } := by
  unfold readable obtainable
  simp only [List.mem_map, List.mem_filter, not_exists, not_and]
  intro e he hk
  exact hFreshK e he.1 hk

/-! ## Option B: what does not hold (partial or time-shifted copies) -/

/-- Counterexample for B. Package 7 is never edited. The adversary copied the
escrow table before the rekey (with the old root opened) but not the
body; after the rekey it copies the current body. Under B the current body is
readable; under C it is not. -/
def v0 : Vault := ⟨1, [⟨7, 1, 70⟩], [⟨7, 70⟩]⟩

example : readable [1] v0.escrows ((rekeyTwoCommit v0 2).bodies.head!) := by decide

example : ¬ readable [1] v0.escrows ((rekeyC v0 2 (fun _ => 71)).bodies.head!) := by
  decide

/-- If the adversary's old copy already holds the body, B and C give the same
outcome: the content of that time is exposed either way. -/
example : readable [1] v0.escrows (v0.bodies.head!) := by decide

/-! ## Non-vacuity for B -/

/-- After rekey to root 2 and an edit with key 72, the old root opens nothing
current, and the edited body is not readable from the pre-rekey escrows. -/
example :
    obtainable [1] (editFresh (rekeyTwoCommit v0 2) 7 72).escrows = [] ∧
    ¬ readable [1] v0.escrows ((editFresh (rekeyTwoCommit v0 2) 7 72).bodies.head!) ∧
    readable [2] (editFresh (rekeyTwoCommit v0 2) 7 72).escrows
      ((editFresh (rekeyTwoCommit v0 2) 7 72).bodies.head!) := by decide

end HeritageFormalSecurity.PackageEscrows
