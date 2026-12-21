/-!
# The Level 2 route at the Key Authority against a compromised H

Abstract model. Facts of the deployed design:

- K releases the Level 2 Share B, sealed to a target key named in the request,
  when: the owner's access token verifies (locally, lifetime at most two
  hours); H's live-authority readback matches the request (identity approval
  and time-lock authorization are digests H supplies); the request is signed by
  the target key itself; the owner head is active at the current authority
  generation. K checks no time, no enrolled-device ticket and no owner veto.
- A compromised H holds a valid owner token at any time: K itself forwards the
  owner's bearer token to H in every live readback. H can also, by inference
  and not tested, obtain an owner session at any time. The two-hour token
  lifetime does not limit the route.
- Level 2 Share A = `K_owner` XOR Share B. It is written and time-locked once
  per key generation (onboarding, password change, recovery), about one
  interval ahead; a check-in does not rewrite it. H opens it one interval after
  the last key change, or at once under Q.
- The model with time and the Level 2 wait (L2W) is `Level2Wait`.
- G does not apply to Level 2 (grant scope).

The model asks whether a compromised H reaches the owner root through this
route, and what a time condition at K would change.
-/

namespace HeritageFormalSecurity.Level2Route

/-- What the compromised H holds. -/
structure HHolds where
  token : Bool         -- a valid owner token: K forwards it to H in every readback
  oldShareAOpen : Bool -- this generation's Share A is open (one interval after the last key change)
  deriving DecidableEq, Repr

/-- K's Level 2 release in the deployed design. H supplies the readback and the target key,
so only the token is not its own. -/
def kaReleasesToday (h : HHolds) : Bool := h.token

/-- The owner root: Share B from K and Share A. -/
def rootToday (h : HHolds) (q : Bool) : Bool :=
  kaReleasesToday h && (h.oldShareAOpen || q)

/-- With the token and this generation's Share A open, a compromised H reaches
the owner root classically; under Q it needs only the token. No live check-in
prevents it. -/
theorem h_reaches_root (q : Bool) : rootToday ⟨true, true⟩ q = true := by
  cases q <;> rfl

theorem h_reaches_root_q (old : Bool) : rootToday ⟨true, old⟩ true = true := by
  cases old <;> rfl

/-- Without a valid owner token the route is closed. A compromised H always
holds one (module note), so this does not limit the route. -/
theorem no_token_no_root (old q : Bool) : rootToday ⟨false, old⟩ q = false := rfl

/-- A time condition at K for Level 2, of the kind G is for grants: K refuses
while a direct check-in it recorded lies within the window. -/
def rootWithKGate (h : HHolds) (q liveWithinWindow : Bool) : Bool :=
  rootToday h q && !liveWithinWindow

/-- With such a condition, an owner whose direct check-ins reach K keeps the
root, classically and under Q, whatever H holds. -/
theorem k_gate_blocks_live (h : HHolds) (q : Bool) : rootWithKGate h q true = false := by
  simp [rootWithKGate]

/-- Its cost: an owner who really lost every device waits until no recorded
check-in lies within the window. -/
theorem k_gate_honest_after_window : rootWithKGate ⟨true, true⟩ false false = true := rfl

end HeritageFormalSecurity.Level2Route
