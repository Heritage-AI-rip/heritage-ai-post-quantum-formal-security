# Formal verification methodology and provenance

## Upstream research reference

The methodological reference is Anthropic's [formal-math/lattices](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices), inspected at commit 487d55985d80f85f6b749248c513ec43eae38336 on 2026-12-01. That project uses Lean 4 v4.34.1, Mathlib, separately stated challenges and solutions, Lean Comparator and independent kernel checking. Its lattice results are not a formal specification of Heritage.

The Heritage scaffold is original, not a copy or derivative of Anthropic's lattice code. No upstream source files, scripts or proofs have been imported. The referenced lattice project identifies its license as Apache-2.0; any later reuse must preserve the applicable license and notices, record exact provenance and review compatibility with the intended release.

Heritage initially pins Lean 4 v4.36.0 (stable release, 2026-11-16) and uses the bundled Lean libraries only. It does not need Mathlib or a dependency on Anthropic's repository for the initial toolchain check.

## Verification levels

1. **Toolchain smoke check:** build a minimal Lean theorem and inspect its axiom dependencies. No protocol claim follows.
2. **Model specification:** explicitly identify trusted statements, definitions, adversary powers and assumptions; check reachable examples and negative traces.
3. **Machine-checked proofs:** separately review theorem statements and proof implementations. Disallow incomplete proofs, unapproved axioms and assumptions that merely encode the desired conclusion. Inspect transitive axioms and run reproducible checks.
4. **Independent acceptance:** evaluate a pinned Lean Comparator configuration and independent checker such as nanoda once meaningful protocol theorem statements exist. Review the trusted definitions, theorem equivalence, checker compatibility, resource requirements and sandbox before enabling it.
5. **Implementation correspondence:** establish the evidence linking the abstract specification to pinned production source; scope every claim to what the evidence supports.

The current CI pins official actions, runs Lake with warning failures, invokes leanchecker, prints the smoke theorem's axioms and enforces a project-wide axiom allowlist (`formal/AxiomCheck.lean`: only `propext`, `Classical.choice` and `Quot.sound`; every module under `HeritageFormalSecurity/` must be imported). A separate job runs `lake check --paranoid`, which replays the exported library through Lean's default and paranoid kernels and the bundled external checkers lean4lean, nanoda, con-leche and con-ron. Independently review statement and assumption integrity even when all checks pass.

Lean Comparator was merged into Lean core at v4.35.0 as `lake comparator` and `lake check`; the standalone repository is deprecated (leanprover/comparator at 865edc14, README). Use the bundled `lake comparator` for challenge/solution statement equivalence once reviewed protocol theorem statements exist; until then there is no challenge file to compare against.

## Trusted computing base

Initially: the pinned Lean distribution (including its kernel, bundled libraries and bundled external checkers), Elan and Lake, bubblewrap as the `lake check` sandbox, the checked specification files and proof artifacts, and the CI environment and actions. leanchecker rechecks the compiled environment with Lean's kernel; it is not an independent kernel implementation. lean4lean, nanoda, con-leche and con-ron are independent implementations, but they ship inside the same pinned Lean distribution and therefore share its provenance. Future external dependencies and verification tools must have recorded versions and trust boundaries.
