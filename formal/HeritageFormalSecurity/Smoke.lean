/-!
# Toolchain smoke test

This is deliberately independent of the Heritage protocol.
It tests proof elaboration and kernel checking; it establishes no security claim.
-/

namespace HeritageFormalSecurity

theorem smokeAndSwap (p q : Prop) (h : p ∧ q) : q ∧ p :=
  ⟨h.2, h.1⟩

end HeritageFormalSecurity
