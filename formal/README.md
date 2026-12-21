# Reproducing the Heritage 1.0 proofs

Appendix B of the accompanying paper indexes 299 results in 39 of the 50 library modules. Sections 3, 5 and 7 describe the assumptions and limits of the model. Section 9 explains what the source review covers.

Install [Elan](https://lean-lang.org/install/). Open a shell at the root of this repository and run the following commands.

```sh
cd formal
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake --version
lake build --wfail
lake env lean SmokeCheck.lean
lake env lean AxiomCheck.lean
lake env leanchecker HeritageFormalSecurity
lake check --paranoid   # Linux with bubblewrap
```

The project uses the libraries bundled with Lean 4.36.0. The smoke check prints a sample theorem's axioms. AxiomCheck checks the library against the allowed set of propext, Classical.choice and Quot.sound. The last command requires a Linux environment with bubblewrap and replays the library through the bundled kernels. See [methodology and provenance](METHODOLOGY.md) for the trust assumptions.
