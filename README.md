# Heritage 1.0

**Machine-Checked Post-Quantum Security of a Split-Custody Inheritance Protocol**

*No Single Compromise Opens the Vault*

Alessio Lidozzi · 21 December 2026

[Read the paper in English](papers/heritage-1.0/pdf/heritage-1.0-en.pdf) · [Zenodo publication and proof archive](https://doi.org/10.5281/zenodo.25481404) · [Lean sources](formal/) · [Reproduce the proofs](formal/README.md)

Heritage separates custody of material needed for personal recovery and digital inheritance. The paper asks what each party can recover on its own and when a beneficiary can receive a key. The Lean models describe the design, including the timing rules and the information available to a quantum adversary.

### Reading the results

Start with the assumptions in Section 3 and the property table in Section 5.1. Section 6 explains how the protections work together. Section 7 describes where they stop applying. Section 8 states the cryptographic assumptions. Section 9 describes the limits of the implementation review.

The proofs apply to the model under the stated assumptions. They do not certify a running service or establish the security of the underlying algorithms. Appendix B maps 299 cited results to 39 of the 50 Lean modules.

### Editions

The English text is authoritative. The PDF in this repository is the English ePrint edition. It carries the AI-use designation on the first page. The Zenodo PDF and this edition share the disclosure in Section 4 and the same technical content.

| Language | Paper | LaTeX source |
| --- | --- | --- |
| English | [PDF](papers/heritage-1.0/pdf/heritage-1.0-en.pdf) | [Source](papers/heritage-1.0/content.tex) |

### Reproduce the results

Install [Elan](https://lean-lang.org/install/) and run the following commands at the repository root. The toolchain file selects Lean 4.36.0.

```sh
cd formal
lake build --wfail
lake env lean SmokeCheck.lean
lake env lean AxiomCheck.lean
lake env leanchecker HeritageFormalSecurity
```

See the [verification guide](formal/README.md) for the Linux kernel replay, the [methodology](formal/METHODOLOGY.md) for the trust assumptions and the [paper build instructions](papers/heritage-1.0/README.md) for the LaTeX dependencies.

### Citation

Alessio Lidozzi. *Heritage 1.0: Machine-Checked Post-Quantum Security of a Split-Custody Inheritance Protocol*. Zenodo, version 1, 21 December 2026. [doi:10.5281/zenodo.25481404](https://doi.org/10.5281/zenodo.25481404).

### Paper license

The paper, its translations and their LaTeX sources and PDFs are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). They are excluded from the Covered Materials below. The license does not grant trademark rights in the Heritage name or logo.

## Licensing and commercial use

Heritage Formal Security follows a source-available dual-licensing model. Alessio Lidozzi, founder of Heritage, personally retains the intellectual property rights in the original research materials to the extent those rights subsist and is their copyright holder and licensor. The original formal specifications, mathematical models, Lean 4 source code, formal proof artifacts and accompanying documentation owned by Alessio Lidozzi and made available under these terms in the approved public release (the Covered Materials) are offered under the [PolyForm Noncommercial License 1.0.0](LICENSE), SPDX identifier `PolyForm-Noncommercial-1.0.0`, or under a separate written commercial license from Alessio Lidozzi.

### Noncommercial research and verification

The public noncommercial license permits use, modification and distribution of the Covered Materials for purposes permitted by its terms, including qualifying independent security research, mathematical verification, academic study and personal experimentation. The license includes specific provisions for certain organizations. See [LICENSE](LICENSE) for the full terms and [NOTICE](NOTICE) for required notices. The license text governs; this summary does not add restrictions or remove permissions granted by it or by applicable law.

### Commercial licensing

Commercial integration, adaptation, distribution or exploitation of the Covered Materials that requires permission and is not permitted by the noncommercial license requires a separate written license from Alessio Lidozzi.

Commercial licensing rights in the Covered Materials are retained personally by Alessio Lidozzi. Commercial licenses may be granted under separate written agreements on negotiated terms, including license fees or royalties. To discuss commercial licensing, contact Alessio Lidozzi through [heritage.rip](https://heritage.rip/). Access to this repository does not constitute a commercial license.

### Scope and retained rights

This licensing model applies to the Covered Materials, including the published formal representation of the Heritage cryptographic architecture. It does not disclose or license the commercial Heritage application, its proprietary implementation, production infrastructure, private research records or unpublished know-how. Third-party components, external dependencies and other separately identified materials retain their own applicable licenses and notices.

All rights not expressly granted by an applicable license or by law are reserved. This notice does not claim exclusive rights over unprotectable mathematical ideas, abstract principles or independently developed implementations, nor does it assert that any patent has been granted. Any applicable patent rights and the patent grant contained in the noncommercial license remain subject to the relevant legal instruments and license terms.

The project is source available, not open source under the Open Source Definition.

## Copyright

Copyright © 2026 Alessio Lidozzi, founder of Heritage. All rights reserved except as expressly granted under the applicable license or by law.
