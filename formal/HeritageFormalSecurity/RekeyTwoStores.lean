/-!
# P07 with two commit points: Key Authority and Heritage database (Level 2 during a key rotation)

Abstract model of the owner rekey with two stores.

- KA: a head state (active or rekey pending), its active generation and, under
  the correction, the previous generation it still serves while pending.
- Database: current generation, a candidate, and the generations with a Share A.
- Owner Level 2 is usable iff the database current generation has a Share A
  and the KA serves that generation. At the source the KA serves Level 2 only
  with an active head and only for its active generation.
-/

namespace HeritageFormalSecurity.RekeyTwoStores

structure St where
  kaPending : Bool
  kaActive : Nat
  kaPrev : Nat
  dbCurrent : Nat
  dbCandidate : Option Nat
  shares : List Nat
  deriving DecidableEq, Repr

/-- Source rule: KA serves only the active generation with an active head. -/
def kaServesSrc (s : St) (g : Nat) : Bool := !s.kaPending && g == s.kaActive

/-- Rule for Level 2 during a key rotation: while pending, the KA also serves
the previous generation. -/
def kaServesFix (s : St) (g : Nat) : Bool :=
  g == s.kaActive || (s.kaPending && g == s.kaPrev)

def usableWith (serves : St → Nat → Bool) (s : St) : Bool :=
  s.shares.contains s.dbCurrent && serves s s.dbCurrent

inductive Step
  | kaComplete    -- KA candidate completed: rotation pending at the KA head
  | dbPrepare     -- database candidate row
  | kaActivate    -- KA candidate active, old generation superseded
  | dbActivate    -- database switch
  | register      -- Share A row
  | commit        -- commit: KA head active again
  deriving DecidableEq, Repr

/-- `guarded`: the complete-candidate rule, the database switch needs the candidate's Share A, and
registration targets the candidate. -/
def step (guarded : Bool) (n : Nat) (s : St) : Step → St
  | .kaComplete => { s with kaPending := true }
  | .dbPrepare => { s with dbCandidate := some n }
  | .kaActivate => { s with kaPrev := s.kaActive, kaActive := n }
  | .dbActivate =>
      if guarded && !s.shares.contains n then s
      else { s with dbCurrent := n, dbCandidate := none }
  | .register =>
      if guarded then
        (if s.dbCandidate = some n then { s with shares := n :: s.shares } else s)
      else
        (if s.dbCurrent = n then { s with shares := n :: s.shares } else s)
  | .commit =>
      -- The commit needs the database on the candidate with its Share A.
      if s.dbCurrent = n && s.shares.contains n then { s with kaPending := false } else s

def run (guarded : Bool) (n : Nat) (s : St) : List Step → St
  | [] => s
  | x :: t => run guarded n (step guarded n s x) t

def start : St := ⟨false, 1, 0, 1, none, [1]⟩

def srcOrder : List Step := [.kaComplete, .dbPrepare, .kaActivate, .dbActivate, .register, .commit]
def fixOrder : List Step := [.kaComplete, .dbPrepare, .register, .kaActivate, .dbActivate, .commit]

/-- Source: usable before and after the rekey. -/
example : usableWith kaServesSrc start = true := by decide
example : usableWith kaServesSrc (run false 2 start srcOrder) = true := by decide

/-- Source: EVERY interruption point strictly inside the rekey is unusable. -/
example : ∀ k : Fin 6, 0 < k.val →
    usableWith kaServesSrc (run false 2 start (srcOrder.take k)) = false := by decide

/-- The complete-candidate rule alone (database guard, KA rule unchanged) does
not help. -/
example : ∀ k : Fin 6, 0 < k.val →
    usableWith kaServesSrc (run true 2 start (fixOrder.take k)) = false := by decide

/-- Both rules (complete candidate, Level 2 during a key rotation): every
interruption point is usable. -/
example : ∀ k : Fin 7, usableWith kaServesFix (run true 2 start (fixOrder.take k)) = true := by
  decide

/-- Both rules, also with the source step order. -/
example : ∀ k : Fin 7, usableWith kaServesFix (run true 2 start (srcOrder.take k)) = true := by
  decide

/-- The rotation rule without the complete-candidate rule still has the
database window (switch before Share A). -/
example : usableWith kaServesFix (run false 2 start (srcOrder.take 4)) = false := by decide

end HeritageFormalSecurity.RekeyTwoStores
