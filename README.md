<p align="center"><sub>🌐 <a href="papers/heritage-1.0/pdf/heritage-1.0-en.pdf">English</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-it.pdf">Italiano</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-es.pdf">Español</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-fr.pdf">Français</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-de.pdf">Deutsch</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-pt.pdf">Português</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-ru.pdf">Русский</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-zh.pdf">简体中文</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-ja.pdf">日本語</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-ko.pdf">한국어</a> · <a href="papers/heritage-1.0/pdf/heritage-1.0-ar.pdf">العربية</a></sub></p>

<p align="center">
  <img src="assets/heritage-ai-logo-black.png" alt="Heritage AI" width="340">
</p>

<h1 align="center">Heritage AI · Post-Quantum Formal Security</h1>

<p align="center">
  <b>Heritage 1.0: Machine-Checked Post-Quantum Security of a Split-Custody Inheritance Protocol</b><br>
  <i>No Single Compromise Opens the Vault</i>
</p>

<p align="center">
  <a href="papers/heritage-1.0/pdf/heritage-1.0-en.pdf"><img alt="Read the proof: English, PDF" src="https://img.shields.io/badge/Read_the_proof-English_%C2%B7_PDF-C9A961?labelColor=16100C&style=for-the-badge&logo=adobeacrobatreader&logoColor=white"></a>
</p>

<p align="center">
  <sub>Read the paper in your language</sub><br>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-it.pdf"><img alt="Italiano PDF" src="https://img.shields.io/badge/Italiano-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-es.pdf"><img alt="Español PDF" src="https://img.shields.io/badge/Espa%C3%B1ol-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-fr.pdf"><img alt="Français PDF" src="https://img.shields.io/badge/Fran%C3%A7ais-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-de.pdf"><img alt="Deutsch PDF" src="https://img.shields.io/badge/Deutsch-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-pt.pdf"><img alt="Português PDF" src="https://img.shields.io/badge/Portugu%C3%AAs-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <br>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-ru.pdf"><img alt="Русский PDF" src="https://img.shields.io/badge/%D0%A0%D1%83%D1%81%D1%81%D0%BA%D0%B8%D0%B9-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-zh.pdf"><img alt="简体中文 PDF" src="https://img.shields.io/badge/%E7%AE%80%E4%BD%93%E4%B8%AD%E6%96%87-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-ja.pdf"><img alt="日本語 PDF" src="https://img.shields.io/badge/%E6%97%A5%E6%9C%AC%E8%AA%9E-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-ko.pdf"><img alt="한국어 PDF" src="https://img.shields.io/badge/%ED%95%9C%EA%B5%AD%EC%96%B4-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
  <a href="papers/heritage-1.0/pdf/heritage-1.0-ar.pdf"><img alt="العربية PDF" src="https://img.shields.io/badge/%D8%A7%D9%84%D8%B9%D8%B1%D8%A8%D9%8A%D8%A9-PDF-C9A961?labelColor=16100C&style=flat-square"></a>
</p>

<p align="center">
  <a href="https://heritage.rip/"><b>heritage.rip</b></a>
</p>

<p align="center">
  <img alt="Lean 4: machine-checked" src="https://img.shields.io/badge/Lean_4-machine--checked-3A2F27?labelColor=16100C&style=flat-square">
  <img alt="Axioms: propext, Classical.choice, Quot.sound" src="https://img.shields.io/badge/axioms-propext_%C2%B7_choice_%C2%B7_Quot.sound-3A2F27?labelColor=16100C&style=flat-square">
  <img alt="License: PolyForm Noncommercial 1.0.0" src="https://img.shields.io/badge/license-PolyForm_NC_1.0.0-3A2F27?labelColor=16100C&style=flat-square">
  <a href="https://doi.org/10.5281/zenodo.25481404"><img alt="Zenodo DOI 10.5281/zenodo.25481404" src="https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.25481404-3A2F27?labelColor=16100C&style=flat-square"></a>
</p>

<p align="center">
  <a href="#the-thesis">The thesis</a> ·
  <a href="#read-the-paper">Read the paper</a> ·
  <a href="#properties">Properties</a> ·
  <a href="#declared-limits">Limits</a> ·
  <a href="#verify-it-yourself">Verify it yourself</a> ·
  <a href="#licensing-and-commercial-use">Licensing</a>
</p>

---

## The thesis

> [!IMPORTANT]
> **Verified mathematically: no single compromise, not even a quantum one, opens your vault**, provided the Key Authority records your native check-ins within the period in force and you never unlock a modified web app. The assumptions and exceptions below apply.
>
> "Verified" means machine-checked in Lean 4 on models of the Heritage 1.0 design, with ideal primitives.

Under the assumptions in Section 3, each route to the owner root or to a beneficiary key before release is due requires a combination of compromises. Each crossed arrow below names the theorem that rules out the route shown.

```mermaid
flowchart LR
    S["Heritage server<br/>host, database and network<br/>classical or quantum"]
    K["Key Authority alone<br/>its whole side,<br/>without Heritage's data"]
    N["Network<br/>quantum adversary"]
    R["Database copies without the storage key<br/>network and guessed password<br/>all rounds elapsed, quantum adversary"]
    V(["Owner root<br/>and vault content"])
    S -- "✗ baseline_owner_root" --> V
    K -- "✗ q_k_platform_alone" --> V
    N -- "✗ q_outsider" --> V
    R -- "✗ baseline_rest_and_exit" --> V
    classDef actor fill:#F4EEE3,stroke:#8A8178,color:#16100C
    classDef vault fill:#16100C,stroke:#C9A961,stroke-width:2px,color:#F4EEE3
    class S,K,N,R actor
    class V vault
```

The same thesis, precisely. Assume the Key Authority records the owner's native check-ins in time and the owner never unlocks a modified web app. For the owner root, assume that a direct check-in lies within the period in force at the Key Authority and the Heritage server holds neither that root nor a previously released Level 2 Share B for that generation. The table gives the results under these assumptions.

| Compromised actor | Result | Theorem |
| --- | --- | --- |
| Heritage server (host and database), with the network, classical or quantum | No owner root; no beneficiary key before a due release; no release while the owner checks in | `Baseline.baseline_owner_root`, `baseline_castle`, `baseline_release_native` |
| Key Authority alone (its whole side, without Heritage's data) | No target derived, even with a quantum adversary | `QuantumCastle.q_k_platform_alone` |
| Network, with a quantum adversary | No target derived | `QuantumCastle.q_outsider` |
| Copies of both databases without the storage key, the network, a guessed password, all rounds elapsed and a quantum adversary | No target derived | `Baseline.baseline_rest_and_exit` |
| Quantum adversary | Every time-lock opens at once, but the time rule G at the Key Authority still holds every release | `ReleaseGate.q_today_open`, `baseline_release_native` |

### Why a release needs two conditions

A delivery to beneficiaries needs the time-lock to open **and** the time rule G at the Key Authority to allow it. A quantum adversary can open every time-lock at once. It still cannot move the Key Authority's clock, and each direct check-in recorded there advances the time base if it is later.

```mermaid
flowchart LR
    C["Later direct check-in<br/>recorded by the Key Authority"] -- "advances the time base" --> G
    T["Share A open<br/>time-lock condition"] --> A{"both?"}
    G["Time rule G<br/>Key Authority clock"] --> A
    A -- yes --> D(["Time conditions met<br/>other checks still apply"])
    A -- no --> H["Held"]
    classDef key fill:#16100C,stroke:#C9A961,stroke-width:2px,color:#F4EEE3
    classDef step fill:#F4EEE3,stroke:#8A8178,color:#16100C
    class D key
    class C,T,G,H step
```

A compromised Key Authority with a copy of Heritage's database reaches targets once a time-lock passes or the password is guessed, and at once under a quantum adversary (`Baseline.baseline_k_limit`).

## Read the paper

[English PDF](papers/heritage-1.0/pdf/heritage-1.0-en.pdf) · [LaTeX source](papers/heritage-1.0/content.tex) · [Translation sources](papers/heritage-1.0/translations/) · [Zenodo paper and Lean archive](https://doi.org/10.5281/zenodo.25481404)

Alessio Lidozzi · 21 December 2026

The English text is authoritative. Each of the ten reading editions identifies the English source revision and links to the English PDF. The English PDF has the same pages as the [Zenodo original](https://doi.org/10.5281/zenodo.25481404) with [additional document metadata](papers/heritage-1.0/README.md#english-edition). All eleven editions retain the disclosure in Section 4. The separate English edition for IACR ePrint also carries the designation on its first page.

## Properties

The table summarises Section 5.1. **Proved** means machine-checked in the model under the stated assumptions. The proofs do not certify a running service. Appendix B maps 299 cited results to 39 of the 50 Lean modules.

| ID | Property | State |
| --- | --- | --- |
| P01 | Content confidentiality | ✓ Proved (symbolic) |
| P02 | Split-custody separation | ✓ Proved; for the owner root, while a recorded direct check-in lies within the period in force at the Key Authority |
| P03 | Cryptographic time binding | ✓ Proved; under a quantum adversary the time condition is the time rule G at the Key Authority (assumption A4) |
| P04 | Release authorization | ✓ Proved for owners whose direct check-ins the Key Authority records in time (assumptions A4 and A5) |
| P05 | Beneficiary isolation | ✓ Proved with an honest claim binding |
| P06 | Owner recovery | ✓ Proved with the Level 2 wait (L2W) and the password exchange (PSWE); owner root as in P02 |
| P07 | Atomic rekey | ✓ Proved under the rollback rule (RLB) and the hold rules, with a receipt for retry |
| P08 | Renewal and revocation | ✓ Proved |
| P09 | Replay and downgrade resistance | ✓ Proved |
| P10 | Liveness and availability | ✓ Proved, with two limits in its statement: owners who exist before the rule (transitional) and an owner with a single device lost to a person who knows the password; a permanent stop of drand is a declared limit |
| P11 | Post-quantum security of Heritage 1.0 | ✓ Proved for a clean start with zero accounts, with the owner root subject to P02 |
| P12 | Dependence on the algorithms | ✓ Proved (symbolic): the results at rest and the castle result with K uncompromised hold under the residual contracts; that an algorithm meets them is cited or assumed; a quantum computer with a lattice break is a declared limit |

## Declared limits

Section 7 explains when the guarantees stop applying.

- A compromised Key Authority together with Heritage's data.
- Owners relying on the web app (PWA) alone for check-ins. A compromised server can also obtain the root when an owner unlocks a modified PWA, even if they check in from a native app.
- The diversion of a due release after a real absence.
- The owner root one interval after the latest of the Key Authority's recorded base events, a consequence of the shortest wait chosen for owners who lose every device.
- A lost device that remains active can still check in if its holder meets the requirements. Section 7.5 explains this and the other residual cases.
- A permanent stop of drand: a release or Level 2 whose time-lock round falls after the stop stays held in the absence of both a quantum adversary and threshold collusion. For a round published before the stop, the stored beacon suffices if the server responds, the Key Authority is available and the corresponding release or Level 2 gate admits the request.
- A quantum computer together with a break of the lattice assumption (ML-KEM and ML-DSA): an adversary with Heritage's data and recorded traffic reaches the keys without forging anything.

## Verify it yourself

Lean checks the theorems about the Heritage 1.0 design. Section 9 of the paper distinguishes these proofs from checks of the implementation.

```mermaid
flowchart LR
    M["Lean 4 models<br/>formal/"] --> B["lake build --wfail<br/>no warnings"]
    B --> X["Axiom gate<br/>propext · Classical.choice · Quot.sound"]
    X --> P["Kernel replay<br/>leanchecker"]
    P --> L["Match the proofs<br/>to Appendix B"]
    classDef step fill:#F4EEE3,stroke:#8A8178,color:#16100C
    classDef out fill:#16100C,stroke:#C9A961,stroke-width:2px,color:#F4EEE3
    class M,B,X,P step
    class L out
```

```sh
cd formal
elan toolchain install leanprover/lean4:v4.36.0
lake build --wfail
lake env lean SmokeCheck.lean
lake env lean AxiomCheck.lean
lake env leanchecker HeritageFormalSecurity
```


On Linux with bubblewrap, also run `lake check --paranoid` from `formal/`. The [verification guide](formal/README.md) explains the checks. The [methodology](formal/METHODOLOGY.md) records the trust assumptions.

## Repository map

| Folder | Contents |
| --- | --- |
| [`formal/`](formal/) | Lean 4.36.0 models, proofs, smoke test and axiom check |
| [`papers/`](papers/) | English paper and ten translations, [PDFs](papers/heritage-1.0/pdf/), LaTeX sources and [build instructions](papers/heritage-1.0/README.md) |

The commercial Heritage application, production infrastructure and operational configurations are outside this repository.

## Citation

Alessio Lidozzi. *Heritage 1.0: Machine-Checked Post-Quantum Security of a Split-Custody Inheritance Protocol*. Zenodo, version 1, 21 December 2026. [doi:10.5281/zenodo.25481404](https://doi.org/10.5281/zenodo.25481404).

## Paper license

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
