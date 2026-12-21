/-!
# PSWE: password changes in Level 2 and on an enrolled device

Abstract model of the password exchange (PSWE). Facts of the deployed design
(source readings and a synthetic run, not account tests).

Two passwords matter. The Auth password is what the sign-in service accepts;
the envelope password is the one that opens the active generation's envelope
(it changes only when K activates the candidate generation). The owner is
"split" when the two differ: sign-in accepts one password and the vault needs
another.

- In the earlier order the Level 2 client changes the Auth password first, then runs the key
  step. An attempt that ends in between (stop link, expiry, safety hold) leaves
  the owner split.
- PSWE order: the client changes the Auth password at the step that requires
  the Auth change, after the
  Share B release and the candidate, before activation. Journal mark: before the Auth
  call the journal records "Auth change attempted"; from then on no end cancels
  the candidate. On resume the client checks the outcome: accepted, it
  activates; refused, it retries inside the deadline, and after it the attempt
  ends with both passwords unchanged.
- No realignment: no client rewraps the stored `K_owner` to a password that only Auth
  accepted. The stored-key realignment (that rewrap) is withdrawn.

The model covers Heritage's client following the order. Another client holding
a recovery session can set the Auth password at any time (declared residual,
`outside_split`).
-/

namespace HeritageFormalSecurity.PsweOrder

/-- Passwords: the owner's previous one, the new one chosen in Level 2, and one
set by someone who controls the owner's email. -/
inductive Pw | old | new | other
  deriving DecidableEq, Repr

structure St where
  auth : Pw
  env : Pw
  /-- Journal record "Auth change attempted". -/
  marked : Bool
  deriving DecidableEq, Repr

def start : St := ⟨.old, .old, false⟩

def split (s : St) : Bool := decide (s.auth ≠ s.env)

/-- Steps of an attempt. `release` and `candidate` change neither password
(the candidate is prepared under the new password but not active). `authCall
took` is the client's Auth call; `took` says whether Auth applied it. K
activates only after the record that Auth accepted the new password, which the client records only once a
sign-in with the new password is accepted: `activate` requires it. -/
inductive Step | release | candidate | mark | authCall (took : Bool) | activate
  deriving DecidableEq, Repr

def step (s : St) : Step → St
  | .release => s
  | .candidate => s
  | .mark => { s with marked := true }
  | .authCall took => if took then { s with auth := .new } else s
  | .activate => if s.auth == .new then { s with env := .new } else s

def runSteps (s : St) : List Step → St
  | [] => s
  | x :: t => runSteps (step s x) t

/-- Today's order: Auth first. -/
def today (took : Bool) : List Step := [.authCall took, .release, .candidate, .activate]

/-- An attempt of today's order interrupted after `k` steps: it ends, nothing
resumes. -/
def endToday (took : Bool) (k : Nat) : St := runSteps start ((today took).take k)

/-- The PSWE order, with the journal mark before the Auth call. -/
def pswe (took : Bool) : List Step := [.release, .candidate, .mark, .authCall took, .activate]

/-- Resume after an interruption. If the journal holds the mark, the client
checks the outcome by signing in with the new password: accepted, it activates;
refused, it repeats the Auth call while it is inside the deadline (`retryTook`
says whether a retry inside the deadline applied); otherwise the attempt ends
with nothing more. -/
def resume (s : St) (retryTook : Bool) : St :=
  if s.marked then
    if s.auth == .new then step s .activate
    else if retryTook then step (step s (.authCall true)) .activate
    else s
  else s

/-- A PSWE attempt interrupted after `k` steps (any end: stop, expiry, safety
hold), then resumed from the journal mark. -/
def endPswe (took retryTook : Bool) (k : Nat) : St :=
  resume (runSteps start ((pswe took).take k)) retryTook

/-! ## Earlier order: an end between the Auth change and activation splits the owner -/

theorem today_split : endToday true 1 = ⟨.new, .old, false⟩ ∧ split (endToday true 1) = true := by
  decide

/-! ## The PSWE order with the journal mark: no interruption point and no Auth outcome leaves a split -/

theorem pswe_no_split (took retryTook : Bool) (k : Nat) : split (endPswe took retryTook k) = false := by
  rcases Nat.lt_or_ge k 6 with hk | hk
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> cases took <;> cases retryTook <;> decide
  · have : (pswe took).take k = pswe took := List.take_of_length_le (by simp [pswe]; omega)
    simp only [endPswe, this]
    cases took <;> cases retryTook <;> decide

/-- Every end before the journal mark, so before the Auth call, leaves
both passwords unchanged and the candidate not activated. -/
theorem pswe_end_before_auth (took retryTook : Bool) (k : Nat) (hk : k ≤ 2) :
    endPswe took retryTook k = start := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> cases took <;> cases retryTook <;> decide

/-- From the journal mark on, the attempt ends either with the candidate
activated under the new password or with both passwords unchanged. -/
theorem pswe_after_auth (took retryTook : Bool) (k : Nat) (hk : 3 ≤ k) :
    (endPswe took retryTook k).env = (endPswe took retryTook k).auth ∧
      ((endPswe took retryTook k).auth = .new ∨ (endPswe took retryTook k).auth = .old) := by
  rcases Nat.lt_or_ge k 5 with h | h
  · have : k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl <;> cases took <;> cases retryTook <;> decide
  · have : (pswe took).take k = pswe took := List.take_of_length_le (by simp [pswe]; omega)
    simp only [endPswe, this]
    cases took <;> cases retryTook <;> decide

/-! ## No realignment: no rewrap from the stored key

On a device that holds `K_owner`, the vault opens when the typed password opens
the envelope. With the withdrawn stored-key realignment, it also opened when Auth accepted the
typed password, by rewrapping the stored key to it. -/

def vaultOpens (s : St) (typed : Pw) (firstR2 : Bool) : Bool :=
  decide (typed = s.env) || (firstR2 && decide (typed = s.auth))

/-- Someone who controls the owner's email sets an Auth password outside
Heritage's order (a recovery session can do so at any time). The owner is split
whatever Heritage's client does: the declared residual. -/
def outside (s : St) : St := { s with auth := .other }

theorem outside_split (s : St) (h : s.env ≠ .other) : split (outside s) = true := by
  have h' : (Pw.other = s.env) = False := propext ⟨fun e => h e.symm, False.elim⟩
  simp [split, outside, h']

/-- No realignment: with that Auth password and an enrolled device, the vault stays closed;
the envelope password still stops them. -/
theorem no_realign_vault_closed (s : St) (h : s.env ≠ .other) : vaultOpens (outside s) .other false = false := by
  have h' : (Pw.other = s.env) = False := propext ⟨fun e => h e.symm, False.elim⟩
  simp [vaultOpens, outside, h']

/-- The withdrawn stored-key realignment would open the vault to them. -/
theorem stored_key_realign_opens (s : St) : vaultOpens (outside s) .other true = true := by
  simp [vaultOpens, outside]

/-- The owner's own password still opens the vault after any PSWE attempt end:
the new one after activation, the old one otherwise. -/
theorem pswe_owner_opens (took retryTook : Bool) (k : Nat) :
    vaultOpens (endPswe took retryTook k) (endPswe took retryTook k).auth false = true := by
  have h := pswe_no_split took retryTook k
  simp [split] at h
  simp [vaultOpens, h]

/-- An already admitted Level 1 rekey starts at the candidate. It needs no
Level 2 share release. The journal and outcome rules are the same, including
the assumption that resume runs before any competing closure. Admission,
session continuity and the availability of the device are external. -/
def endLevel1 (took retryTook : Bool) (k : Nat) : St :=
  let steps : List Step := [.candidate, .mark, .authCall took, .activate]
  resume (runSteps start (steps.take k)) retryTook

/-- Deleting the initial release preserves the entire resumed password state
at every corresponding prefix. This comparison says nothing about other
effects of releasing a share. -/
theorem pswe_level1 (took retryTook : Bool) (k : Nat) :
    let s := endLevel1 took retryTook k
    s = endPswe took retryTook (k + 1) ∧ split s = false ∧
      vaultOpens s s.auth false = true := by
  exact ⟨rfl, pswe_no_split took retryTook (k + 1), pswe_owner_opens took retryTook (k + 1)⟩

end HeritageFormalSecurity.PsweOrder
