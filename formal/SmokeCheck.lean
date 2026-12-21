import HeritageFormalSecurity

-- Inspect the transitive axiom dependencies of the smoke theorem.
#print axioms HeritageFormalSecurity.smokeAndSwap

-- A separate import-level check of the built library.
example (h : True ∧ True) : True ∧ True :=
  HeritageFormalSecurity.smokeAndSwap True True h
