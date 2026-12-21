import HeritageFormalSecurity.PresenceRules
import HeritageFormalSecurity.Level2Wait

/-!
# What admits the direct check-in at K

Abstract model. Question: can a compromised H stop K from recording the
owner's direct check-in D, and so let G open while the owner checks in?

Three gates at K for D and its challenge:
- `deviceOnly`, the gate of Heritage 1.0: K accepts D and its challenge on the
  proof of an enrolled, active device of the owner alone, with no sign-in
  credential and no session of H. Every other action at K keeps the sign-in
  credential.
- `hCredential`, the code before it: besides the device proof, K requires a
  sign-in credential issued by an authentication service that H controls. H
  can refuse, revoke or let it expire, so H decides whether K records D.
- `indepCredential`, an alternative not chosen: besides the device proof, K
  requires a credential of the same owner from an issuer that H does not
  control, for these two actions only.

Besides `silent` and `block` of `ReleaseRules`, H has a third strategy,
`deny`: it refuses its own check-ins, as in `block`, and refuses the
credential. With `hCredential`, K then records no D. With the other two
gates H cannot deny what K needs, and `deny` is `block`.

The two gates differ on who else can make K record D (`records`). With
`deviceOnly`, whoever holds the key of an active device of the owner can, also
after the owner's sessions have ended. With a credential gate, that person
needs the credential too. Heritage 1.0 takes the hypothesis that the device
key cannot be exported and is bound to the app, which, outside the app open
in the owner's signed-in session, uses it only after the presence gesture and
the password check on the device; then that person needs the password too
(`deviceRecords`). Inside that session the app also sends D after a vault
change, with no password: the owner's custody, outside the model. The
hypothesis holds on Android and Apple; on Windows the key is bound to the
user, and what runs as that user is the owner's custody, outside the model.

What `deviceOnly` still needs against H is already in the models: H alone cannot enrol
a device at K (`DeviceLifecycle.server_cannot_enroll`) or revoke one there
(`PresenceRules`), and under Q the device proof is hybrid
(`DeviceLifecycle`). The network can still drop D.

The same D is a term of `base_K`, the base of the Level 2 wait
(`Level2Wait`). With `hCredential`, an H that denies the credential also
stops `base_K` while the owner checks in, so the Level 2 wait ends one
interval after the last record that H let through.
-/

namespace HeritageFormalSecurity.CheckInGate

open HeritageFormalSecurity.ReleaseRules

inductive Gate | hCredential | indepCredential | deviceOnly
  deriving DecidableEq, Repr

inductive HMode | silent | block | deny
  deriving DecidableEq, Repr

/-- Whether K records a D that reaches it: the device proof must hold, and
with a credential gate the credential too. -/
def kRecords (gt : Gate) (proof cred : Bool) : Bool :=
  match gt with
  | .hCredential => proof && cred
  | .indepCredential => proof && cred
  | .deviceOnly => proof

theorem device_only_ignores_credential (proof cred : Bool) :
    kRecords .deviceOnly proof cred = proof := rfl

theorem credential_refused_nothing_recorded (proof : Bool) :
    kRecords .hCredential proof false = false := by
  cases proof <;> rfl

/-- The pieces in force when H plays `deny`: with `hCredential`, D is off. -/
def underDeny : Gate → Opts → Opts
  | .hCredential, o => { o with d := false }
  | .indepCredential, o => o
  | .deviceOnly, o => o

/-- A case against H, with the cycles of `ReleaseRules`. -/
def runH (gt : Gate) (o : Opts) (q : Bool) (P W a s : Nat) (w : Owner) : HMode → Out
  | .silent => run o q P W a s w .silent
  | .block => run o q P W a s w .block
  | .deny => run (underDeny gt o) q P W a s w .block

/-- With an independent credential, denying H's credential is only blocking. -/
theorem indep_deny_is_block (o : Opts) (q : Bool) (P W a s : Nat) (w : Owner) :
    runH .indepCredential o q P W a s w .deny = runH .indepCredential o q P W a s w .block := rfl

/-- With an independent credential, the release result of `PresenceRules`
holds against all three strategies, classically and under Q. -/
theorem indep_release_native (q : Bool) (P a s : Nat) (m : HMode) (ha : 1 ≤ a)
    (haP : a ≤ P) (hs : s < P) :
    runH .indepCredential dl q P (PresenceRules.window P) a s .prompted m = .holds ∧
      runH .indepCredential dl q P (PresenceRules.window P) a s .spontaneous m = .holds := by
  cases m with
  | silent => exact PresenceRules.release_native q P a s .silent ha haP hs
  | block => exact PresenceRules.release_native q P a s .block ha haP hs
  | deny => exact PresenceRules.release_native q P a s .block ha haP hs

/-- With `deviceOnly`, denying the credential is only blocking. -/
theorem device_only_deny_is_block (o : Opts) (q : Bool) (P W a s : Nat) (w : Owner) :
    runH .deviceOnly o q P W a s w .deny = runH .deviceOnly o q P W a s w .block := rfl

/-- With `deviceOnly`, the release result of `PresenceRules` holds against all
three strategies, classically and under Q. -/
theorem device_only_release_native (q : Bool) (P a s : Nat) (m : HMode) (ha : 1 ≤ a)
    (haP : a ≤ P) (hs : s < P) :
    runH .deviceOnly dl q P (PresenceRules.window P) a s .prompted m = .holds ∧
      runH .deviceOnly dl q P (PresenceRules.window P) a s .spontaneous m = .holds := by
  cases m with
  | silent => exact PresenceRules.release_native q P a s .silent ha haP hs
  | block => exact PresenceRules.release_native q P a s .block ha haP hs
  | deny => exact PresenceRules.release_native q P a s .block ha haP hs

/-- With `hCredential`, an H that denies the credential obtains the assets at
the end of the window, `P + L_K` after the last record, classically and under
Q, from an owner who checks in unprompted more often than the period or
answers the reminder. The native owner has seen a refused check-in. -/
theorem credential_deny_releases (q : Bool) (P a s : Nat) (hs : s < P) :
    runH .hCredential dl q P (PresenceRules.window P) a s .prompted .deny
        = .falls (PresenceRules.window P) true ∧
      runH .hCredential dl q P (PresenceRules.window P) a s .spontaneous .deny
        = .falls (PresenceRules.window P) true := by
  have h1 : P - a < P + 16 := by omega
  have h2 : s < P + 16 := by omega
  have h3 : max P (P + 16) = P + 16 := Nat.max_eq_right (by omega)
  constructor <;> cases q <;>
    simp [runH, underDeny, run, cycle, dl, native, PresenceRules.window, PresenceRules.lKA,
      h1, h2, h3]

/-- The PWA owner sends no D, so the gate changes nothing for them. -/
theorem pwa_gate_irrelevant (q : Bool) (P W a s : Nat) (m : HMode) :
    runH .hCredential dl q P W a s .pwaOnly m = runH .deviceOnly dl q P W a s .pwaOnly m := by
  cases m <;> cases q <;> simp [runH, underDeny, run, cycle, dl, native]

/-- Non-vacuity with a period of 30 days: the window ends on day 46. -/
theorem gate_example :
    runH .hCredential dl false 30 46 3 20 .prompted .deny = .falls 46 true ∧
      runH .hCredential dl true 30 46 3 20 .spontaneous .deny = .falls 46 true ∧
      runH .hCredential dl true 30 46 3 20 .prompted .block = .holds ∧
      runH .deviceOnly dl true 30 46 3 20 .prompted .deny = .holds := by
  decide

/-! ## The Level 2 wait -/

/-- `base_K` after the owner's latest attempted D at `d`, from a base `b0`
recorded before it: with `hCredential` and `deny`, K records nothing new. -/
def baseAfter (gt : Gate) (m : HMode) (b0 d : Nat) : Nat :=
  match gt, m with
  | .hCredential, .deny => b0
  | _, _ => max b0 d

/-- With an independent credential, whatever H plays, the root stays closed
while the owner's latest D lies within W2, classically and under Q. -/
theorem indep_root_closed (m : HMode) (w2 b0 d mm t : Nat) (q : Bool)
    (ht : t < d + w2) :
    Level2Wait.rootWait w2 (baseAfter .indepCredential m b0 d) mm t q = false := by
  have hd : d ≤ baseAfter .indepCredential m b0 d := by
    cases m <;> simp only [baseAfter] <;> omega
  exact Level2Wait.wait_recent_d_closes w2 _ mm t d q hd ht

/-- With `deviceOnly`, whatever H plays, the root stays closed while the
owner's latest D lies within W2, classically and under Q. -/
theorem device_only_root_closed (m : HMode) (w2 b0 d mm t : Nat) (q : Bool)
    (ht : t < d + w2) :
    Level2Wait.rootWait w2 (baseAfter .deviceOnly m b0 d) mm t q = false := by
  have hd : d ≤ baseAfter .deviceOnly m b0 d := by
    cases m <;> simp only [baseAfter] <;> omega
  exact Level2Wait.wait_recent_d_closes w2 _ mm t d q hd ht

/-- With `hCredential`, an H that denies the credential reaches the root one
interval after the last record it let through, whenever the owner last tried:
under Q at once, classically once the Level 2 Share A is open. -/
theorem credential_deny_root_open (w2 b0 d mm t : Nat) (q : Bool)
    (ht : b0 + w2 ≤ t) (hk : q = true ∨ mm ≤ t) :
    Level2Wait.rootWait w2 (baseAfter .hCredential .deny b0 d) mm t q = true := by
  cases hk with
  | inl hq =>
    subst hq
    exact Level2Wait.wait_reachable_after_q w2 b0 mm t ht
  | inr hm => exact Level2Wait.wait_reachable_after w2 b0 mm t q hm ht

/-! ## Who can make K record D -/

/-- What a party holds: the key of an active device of the owner, a credential
from the service H controls, a credential from the independent issuer. -/
structure Party where
  key : Bool
  hCred : Bool
  iCred : Bool
  deriving DecidableEq, Repr

/-- Whether K records a D sent by the party. -/
def records (gt : Gate) (x : Party) : Bool :=
  match gt with
  | .hCredential => x.key && x.hCred
  | .indepCredential => x.key && x.iCred
  | .deviceOnly => x.key

/-- The owner while a compromised H denies its credential. -/
def ownerDenied : Party := ⟨true, false, true⟩

/-- A compromised H: it can mint credentials of its own service and holds no
device key of the owner (`DeviceLifecycle.server_cannot_enroll`). -/
def serverH : Party := ⟨false, true, false⟩

/-- A person who holds the key of an active device of the owner, without the
password, after the owner's sessions have ended. Under the hypothesis on the
device key, such a key is used only through the app's password check
(`app_bound_needs_password`). -/
def keyHolder : Party := ⟨true, false, false⟩

/-- A person who holds the device and knows the password (limit S of P10). -/
def keyAndPassword : Party := ⟨true, true, true⟩

/-- Under denial by H, only the `hCredential` gate loses the owner's D. -/
theorem owner_denied_records :
    records .hCredential ownerDenied = false ∧ records .indepCredential ownerDenied = true ∧
      records .deviceOnly ownerDenied = true := by
  decide

/-- A compromised H never makes K record D, whatever the gate. -/
theorem server_never_records (gt : Gate) : records gt serverH = false := by
  cases gt <;> rfl

/-- With `deviceOnly`, the key alone is presence for K; with a credential gate
it is not. -/
theorem key_holder_records :
    records .deviceOnly keyHolder = true ∧ records .hCredential keyHolder = false ∧
      records .indepCredential keyHolder = false := by
  decide

/-- Limit S is the same under every gate. -/
theorem key_and_password_records (gt : Gate) : records gt keyAndPassword = true := by
  cases gt <;> rfl

/-- A D that K records, from whoever sent it, keeps the Level 2 wait closed for
one interval after it, for the owner's own recovery too. -/
theorem recorded_d_closes_level2 (w2 b0 d t : Nat) (ht : t < d + w2) :
    Level2Wait.waitOpen w2 (max b0 d) t = false := by
  have h : ¬ (max b0 d + w2 ≤ t) := by omega
  simp [Level2Wait.waitOpen, h]

/-! ## The device key under `deviceOnly`

Heritage 1.0 takes the hypothesis that the signing key of each native device
cannot be exported and is bound to the app: only the app uses it, and, outside
the app open in the owner's signed-in session, only after the presence gesture
and the password check against `v` on the device
(`PresenceRecording.wrong_password_no_d`). Inside that session the app also
sends D after a vault change: the owner's custody, outside the model. With it, holding an active device is
not enough to record D: its holder needs the password too, which is limit S
of P10. Without it, whoever extracts the key, or uses it outside the app,
records D until a revocation at K.
-/

/-- Whether K records a D from a party under `deviceOnly`: the party holds the
key of an active device of the owner, and may know the password. `appBound`
is the hypothesis on the device key. -/
def deviceRecords (appBound key password : Bool) : Bool :=
  key && (password || !appBound)

/-- Under the hypothesis, the key of an active device records D only with the
password: the holder of a lost device needs the password (limit S). -/
theorem app_bound_needs_password (key password : Bool) :
    deviceRecords true key password = (key && password) := by
  cases key <;> cases password <;> rfl

/-- Without the hypothesis, an extracted key records D without the password. -/
theorem extracted_key_records : deviceRecords false true false = true := rfl

/-- Without a key of an active device, nothing is recorded, with or without the
hypothesis and the password: this is H's case (`server_never_records`). -/
theorem no_key_no_d (appBound password : Bool) :
    deviceRecords appBound false password = false := by
  cases appBound <;> cases password <;> rfl

/-- Non-vacuity: interval 30 days, last record on day 0, the owner tries on
day 29, under Q on day 30. -/
theorem root_example :
    Level2Wait.rootWait 30 (baseAfter .hCredential .deny 0 29) 60 30 true = true ∧
      Level2Wait.rootWait 30 (baseAfter .deviceOnly .deny 0 29) 60 30 true = false ∧
      Level2Wait.rootWait 30 (baseAfter .hCredential .block 0 29) 60 30 true = false ∧
      Level2Wait.rootWait 30 (baseAfter .indepCredential .deny 0 29) 60 30 true = false := by
  decide

end HeritageFormalSecurity.CheckInGate
