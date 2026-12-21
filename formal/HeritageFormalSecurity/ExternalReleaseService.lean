/-!
# Z-bound: release rules of the external service W, with O3

Abstract model of a proposed design (not in the candidate design CAND).

W holds the wrapping key of `F_g` and Share B, and the O3 OPRF key. It
releases on three rules:
- lease: a valid signature by a device key in W's own registry;
- Level 2 and grant: W's own waiting window after W's own notice to the owner,
  unless the owner cancels.

Part 1 models the window rule; part 2 the device registry; part 3 the
Minimal Compromise Sets with the operator's credential store, the design
conditions and O3.
-/

namespace HeritageFormalSecurity.ExternalReleaseService

/-! ## 1. Window rule (time in W's clock, any unit) -/

/-- A Level 2 or grant request as W sees it. `cancelAt`: the first cancel W
accepted for it, if any. -/
structure Request where
  received : Nat
  cancelAt : Option Nat
  deriving DecidableEq, Repr

/-- W releases at `received + win` unless a cancel arrived by then. -/
def releases (win : Nat) (q : Request) : Bool :=
  match q.cancelAt with
  | none => true
  | some c => !(decide (c ≤ q.received + win))

def releaseTime (win : Nat) (q : Request) : Nat := q.received + win

/-- An owner who answers W's notice: W's notice reaches the owner `δ` after
receipt, the owner cancels `ρ` later. -/
def answered (δ ρ : Nat) (r : Nat) : Request := ⟨r, some (r + δ + ρ)⟩

/-- Safety: if notice delay plus response time fit in the window, no request
is released, whoever registered it and whenever. -/
theorem answering_owner_blocks (win δ ρ r : Nat) (h : δ + ρ ≤ win) :
    releases win (answered δ ρ r) = false := by
  have hc : r + δ + ρ ≤ r + win := by omega
  simp [releases, answered, hc]

/-- The same for any number of requests the adversary registers. -/
theorem answering_owner_blocks_all (win δ ρ : Nat) (h : δ + ρ ≤ win)
    (rs : List Nat) : ∀ r ∈ rs, releases win (answered δ ρ r) = false :=
  fun r _ => answering_owner_blocks win δ ρ r h

/-- Liveness: a silent owner's request is released, at `received + win`. -/
theorem silent_releases (win r : Nat) : releases win ⟨r, none⟩ = true := rfl

/-- No added delay: if the request reaches W at least `win` before the moment
the existing process would release, W does not delay it. -/
theorem no_added_delay (win r act : Nat) (h : r + win ≤ act) :
    releaseTime win ⟨r, none⟩ ≤ act := h

/-- Grant timing with the CAND ladder (days after the last check-in, interval
`F`): owner escalation at `F + 7`, activation of the release at `F + 16`. Registering the
grant intent at escalation fits any window up to 9 days. -/
theorem grant_window_fits_ladder (F win : Nat) (h : win ≤ 9) :
    releaseTime win ⟨F + 7, none⟩ ≤ F + 16 := by
  simp [releaseTime]; omega

/-- And no window above 9 days fits without delaying the grant. -/
theorem grant_window_bound (F win : Nat) (h : releaseTime win ⟨F + 7, none⟩ ≤ F + 16) :
    win ≤ 9 := by
  simp [releaseTime] at h; omega

/-! ## 2. W's device registry -/

inductive Key
  | owner (n : Nat)
  | adv (n : Nat)
  deriving DecidableEq, Repr

def Key.isOwner : Key → Bool
  | .owner _ => true
  | .adv _ => false

/-- Ways a key enters W's registry: an additive enrolment signed by `signer`;
a Level 2 completion after W's window (`silent`: the owner did not cancel);
onboarding, accepted only for an owner W does not know. -/
inductive Event
  | enrol (signer new : Key)
  | level2 (new : Key) (silent : Bool)
  | onboard (new : Key)
  deriving DecidableEq, Repr

def step (reg : List Key) : Event → List Key
  | .enrol s k => if s ∈ reg then k :: reg else reg
  | .level2 k silent => if silent then k :: reg else reg
  | .onboard k => if reg = [] then [k] else reg

def run (reg : List Key) (es : List Event) : List Key := es.foldl step reg

/-- Events the adversary (all of H and of the provider of K, no owner device key) can
cause while the owner answers W: enrolments it signs with its own keys,
Level 2 requests the owner cancels, onboarding attempts. Owner events:
enrolments of owner keys signed by owner keys. -/
def allowed : Event → Prop
  | .enrol s k => s.isOwner = false ∨ (s.isOwner = true ∧ k.isOwner = true)
  | .level2 _ silent => silent = false
  | .onboard _ => True

def ownerOnly (reg : List Key) : Prop := reg ≠ [] ∧ ∀ k ∈ reg, k.isOwner = true

theorem step_keeps (reg : List Key) (e : Event) (h : ownerOnly reg) (ha : allowed e) :
    ownerOnly (step reg e) := by
  obtain ⟨hne, hall⟩ := h
  cases e with
  | enrol s k =>
    simp only [step]
    split
    · rename_i hs
      have hso := hall s hs
      simp only [allowed] at ha
      rcases ha with ha | ⟨_, hk⟩
      · simp [hso] at ha
      · refine ⟨by simp, ?_⟩
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hk
        · exact hall x hx
    · exact ⟨hne, hall⟩
  | level2 k silent =>
    simp only [allowed] at ha
    simp [step, ha]
    exact ⟨hne, hall⟩
  | onboard k =>
    simp [step, hne]
    exact ⟨hne, hall⟩

/-- While the owner answers W, no adversary key ever enters W's registry, so
no lease is released to the adversary. -/
theorem registry_stays_owner (reg : List Key) (es : List Event)
    (h : ownerOnly reg) (ha : ∀ e ∈ es, allowed e) : ownerOnly (run reg es) := by
  induction es generalizing reg with
  | nil => simpa [run] using h
  | cons e es ih =>
    simp only [run, List.foldl_cons]
    exact ih (step reg e) (step_keeps reg e h (ha e (by simp)))
      (fun e' he' => ha e' (by simp [he']))

/-- A silent owner's Level 2 does add the requester's key: the intended
recovery path, and the limit of the rule. -/
theorem silent_level2_adds (reg : List Key) (k : Key) :
    k ∈ step reg (.level2 k true) := by simp [step]

/-! ## 3. Minimal Compromise Sets with the operator store, conditions, O3 -/

/-- Capabilities (derived sign-in approved: no plaintext password at sign-in).
- `opStore`: the operator's credential store (workstation secrets file, its
  synced recovery copy): SSH to H, the KA database and edge URLs, the account
  token at the provider of K. Gives `hCopy`, `kSql`, `kSecrets`, `kRuntime`.
- `wKey`: W's key material; `wAdmin`: power to change W's code or policy.
- `deviceSig`, `stepUp`: an owner's enrolled device and its step-up (email
  or MFA).
- `ownerSilent`: the owner does not cancel within W's window.
- `ownerLeases`, `ownerRekeys`: the owner performs a lease or a rekey while
  the adversary controls the KA runtime.
- `guessFits`: the password falls within W's online guessing budget. -/
structure Cap where
  hCopy : Bool
  kSql : Bool
  kSecrets : Bool
  kRuntime : Bool
  opStore : Bool
  wKey : Bool
  wAdmin : Bool
  deviceSig : Bool
  stepUp : Bool
  ownerSilent : Bool
  ownerLeases : Bool
  ownerRekeys : Bool
  aMature : Bool
  guess : Bool
  guessFits : Bool
  deriving DecidableEq, Repr

/-- Design parameters of Z-bound.
- `genAtW`: W generates `F_g`; K never sees it at creation.
- `sealToDevice`: W seals each release to the requesting device's key; K
  relays ciphertext only.
- `wAdminApart`: W's admin credential is not in the operator store.
- `oprfAtW`: O3, the password KDF input passes through W's rate-limited OPRF,
  which W serves only to a registered device. -/
structure ZB where
  genAtW : Bool
  sealToDevice : Bool
  wAdminApart : Bool
  oprfAtW : Bool
  deriving DecidableEq, Repr

/-- Capabilities after expanding the operator store. -/
def eff (p : ZB) (c : Cap) : Cap :=
  { c with
    hCopy := c.hCopy || c.opStore
    kSql := c.kSql || c.opStore
    kSecrets := c.kSecrets || c.opStore
    kRuntime := c.kRuntime || c.opStore
    wAdmin := c.wAdmin || (c.opStore && !p.wAdminApart) }

/-- `F_g` in clear at CAND: K access, or the owner's own device path. -/
def factorCand (c : Cap) : Bool :=
  c.kSql || c.kRuntime || (c.deviceSig && c.stepUp)

/-- `F_g` in clear under Z-bound. -/
def factorZB (p : ZB) (c : Cap) : Bool :=
  ((c.kSql || c.kRuntime) && (c.wKey || c.wAdmin)) ||
    (((c.kSql && c.kSecrets) || c.kRuntime) && c.ownerSilent) ||
    (c.deviceSig && c.stepUp) ||
    (c.kRuntime && !p.sealToDevice && c.ownerLeases) ||
    (c.kRuntime && !p.genAtW && c.ownerRekeys)

/-- The password: offline guessing at CAND; under O3 offline only with W's
key or admin, otherwise online through a device within W's budget. -/
def passwordCand (c : Cap) : Bool := c.guess

def passwordZB (p : ZB) (c : Cap) : Bool :=
  (c.guess && (!p.oprfAtW || c.wKey || c.wAdmin)) ||
    (c.guess && c.guessFits && c.deviceSig && c.stepUp)

def rootCand (c : Cap) : Bool :=
  let e := eff ⟨true, true, true, true⟩ c
  e.hCopy && factorCand e && (passwordCand e || e.aMature)

def rootZB (p : ZB) (c : Cap) : Bool :=
  let e := eff p c
  e.hCopy && factorZB p e && (passwordZB p e || e.aMature)

def full : ZB := ⟨true, true, true, true⟩

-- fields: hCopy kSql kSecrets kRuntime opStore wKey wAdmin deviceSig stepUp
--         ownerSilent ownerLeases ownerRekeys aMature guess guessFits

/-- The operator store with a mature share, the owner active (leasing and
rekeying) and answering. -/
def opStoreMature : Cap :=
  ⟨false, false, false, false, true, false, false, false, false,
   false, true, true, true, false, false⟩

/-- CAND: the operator store alone gives the root of every owner whose Share A
is mature (or whose password falls). One party, no provider compromise. -/
theorem cand_operator_store : rootCand opStoreMature = true := by decide

/-- Z-bound with all conditions: the operator store alone gives nothing. -/
theorem zb_operator_store_blocked : rootZB full opStoreMature = false := by decide

/-- If W's admin credential sits in the operator store, Z-bound collapses. -/
theorem zb_needs_w_admin_apart :
    rootZB ⟨true, true, false, true⟩ opStoreMature = true := by decide

/-- If K generates `F_g`, a KA runtime present at a rekey learns it. -/
theorem zb_needs_gen_at_w :
    rootZB ⟨false, true, true, true⟩ opStoreMature = true := by decide

/-- If W's release passes through K in clear, a KA runtime present at a lease
learns `F_g`. -/
theorem zb_needs_seal_to_device :
    rootZB ⟨true, false, true, true⟩ opStoreMature = true := by decide

/-- Main result: with the four conditions, every route to the root uses W's
key or admin power, an owner device with its step-up, or the owner's silence
through W's window. -/
theorem zb_routes (c : Cap) (h : rootZB full c = true) :
    c.wKey = true ∨ c.wAdmin = true ∨ (c.deviceSig = true ∧ c.stepUp = true) ∨
      c.ownerSilent = true := by
  rcases c with ⟨a, b, s, r, o, w, wa, d, su, si, l, rk, m, g, gf⟩
  cases w <;> cases wa <;> cases si <;> cases d <;> cases su <;>
    simp_all [rootZB, eff, factorZB, passwordZB, full]

/-- O3: a thief of an owner device (with its step-up) and of H rows, whose
password does not fit W's online budget and whose share is not mature, gets
nothing under Z-bound; at CAND the same thief guesses offline. -/
def deviceThief : Cap :=
  ⟨true, false, false, false, false, false, false, true, true,
   false, false, false, false, true, false⟩
theorem cand_device_thief_offline : rootCand deviceThief = true := by decide
theorem zb_device_thief_blocked : rootZB full deviceThief = false := by decide
theorem zb_device_thief_within_budget :
    rootZB full { deviceThief with guessFits := true } = true := by decide

/-- O3 budget: if W answers at most `q` OPRF queries per owner per period,
`n` periods allow at most `q * n` guesses. -/
theorem online_budget (q : Nat) (counts : List Nat) (h : ∀ x ∈ counts, x ≤ q) :
    counts.sum ≤ q * counts.length := by
  induction counts with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.mul_succ]; omega

end HeritageFormalSecurity.ExternalReleaseService
