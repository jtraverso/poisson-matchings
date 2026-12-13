# Poisson bounds for marked matchings and the optimal retained mass

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 7, 2026**

[![Release v1.0](https://img.shields.io/badge/Release-v1.0-blue)](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0) [![Lean 4](https://img.shields.io/badge/Lean-4.35.0--rc3-blue)](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization) [![Verification](https://img.shields.io/badge/Verification-PASS-brightgreen)](https://github.com/jtraverso/poisson-matchings/actions/runs/47945449664)

**Preprint on alphaXiv / Preprint en alphaXiv:** [Read the paper / Leer el artículo](https://www.alphaxiv.org/abs/2612.poisson-bounds-marked-matchings-retained-mass)

**DOI (reserved / reservado):** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502). Zenodo deposit activation is separate from the GitHub release.

This paper characterizes when a uniform perfect matching admits a scale-one Poisson comparison on a prescribed set of marked edges. It then determines the optimal expected size of a partial matching under the full Poisson comparison and a common perfect-test mean. The mathematical manuscript and the separate formal companion are available in English and Spanish.

Este artículo caracteriza cuándo un emparejamiento perfecto uniforme admite una comparación de Poisson de escala uno sobre un conjunto de aristas marcadas. Luego determina la masa esperada óptima de un emparejamiento parcial sujeto a la comparación completa y a una media común para las pruebas perfectas. El manuscrito matemático y su complemento formal se ofrecen en inglés y español.

## PDF downloads / Descargar PDF

| Work / Trabajo | English | Español |
|---|---|---|
| **Mathematical manuscript / Manuscrito** | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-en.pdf) · [LaTeX](preprints/POISSON/01_manuscript/poisson-matchings-en.tex) · [Markdown](preprints/POISSON/01_manuscript/poisson-matchings-en.md) | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-es.pdf) · [LaTeX](preprints/POISSON/01_manuscript/poisson-matchings-es.tex) · [Markdown](preprints/POISSON/01_manuscript/poisson-matchings-es.md) |
| **Formal companion / Complemento formal** | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/companion-en.pdf) · [Markdown](preprints/POISSON/05_formalization/companion-en.md) | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/companion-es.pdf) · [Markdown](preprints/POISSON/05_formalization/companion-es.md) |

[Complete bilingual edition (ZIP)](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-preprint-v1.0.zip) · [SHA-256](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-preprint-v1.0.zip.sha256) · [GitHub Release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0).

## Main mathematical results / Resultados principales

| Result | Contribution / Aporte |
|---|---|
| Marked-support criterion / Criterio de soporte marcado | For a uniform perfect matching on $K_{2r}$, the full nonnegative Poisson comparison on $H$ holds exactly when $H$ contains no perfect matching ($r\ge2$). |
| Exact marginals / Marginales exactas | On $K_{2r-1}$, independent thinning realizes arbitrary prescribed marginals in $[0,1/(2r-1)]$ with the Poisson upper comparison. |
| Optimal retained mass / Masa retenida óptima | With common perfect-test means, an optimal partial-matching law deletes at most one edge of a uniform perfect matching. On four vertices $\theta_2=3-\sqrt{3}$. |
| Positive contact / Contacto positivo | For $r\ge3$, the written proof gives a unique positive point of tangency and transcendence of the optimum and contact. $\theta_3\approx2.2645068827512$, $\theta_4\approx3.2562632431107$. |
| Asymptotic order / Orden asintótico | $\theta_r-(r-1)=\Theta(r^{-1/4})$. |
| Heterogeneous means / Medias heterogéneas | On $K_8$, a law on matchings with every edge marginal at most $1/7$ that **also passes every perfect test at both activities $t=21/10$ and $t=25/12$** has expected size strictly below $3.460241$; the exact heterogeneous optimum remains open. |

The manuscript also gives related rank criteria for partitions and transversals, and compares the results with established concentration bounds.

## Formalization and verification / Formalización y verificación

The [frozen Lean project](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization) pins Lean **4.35.0-rc3** and Mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e`. The source package contains 150 files, including 84 Lean modules, rational certificates and the historical audit evidence.

| Verification / Verificación | Evidence / Evidencia |
|---|---|
| Fresh Lean build and axiom audit | [PASS](https://github.com/jtraverso/poisson-matchings/actions/runs/47933993839) |
| Primary statements | 32 audited declarations; only `propext`, `Classical.choice` and `Quot.sound` |
| Exact arithmetic | Eight Certo-Math certificates and five supplementary scripts replayed |
| Distribution and extracted-ZIP verification | [PASS](https://github.com/jtraverso/poisson-matchings/actions/runs/47945449664) |
| Transportable formal source | [Proof ZIP](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-proof.zip) · [SHA-256](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-proof.zip.sha256) |

**Scope / Alcance.** The written proof establishes global positive-contact uniqueness and transcendence for every $r\ge3$; the corresponding specific Lean statements cover $r=3,4$. Historical NanoDa and con-ron comparisons are distinguished from the fresh Lean build. A successful build is not a claim of formal verification of every sentence in the paper, nor evidence of human peer review or registration in Palomar.

## Reproducibility / Reproducibilidad

| Directory / Carpeta | Contents / Contenido |
|---|---|
| [`01_manuscript`](preprints/POISSON/01_manuscript/) | Mathematical article, EN/ES, sources; PDFs in the release |
| [`02_validation`](preprints/POISSON/02_validation/README.md) | Mathematical and editorial validation |
| [`03_reproducibility`](preprints/POISSON/03_reproducibility/README.md) | Reproduction instructions and numerical supplement |
| `04_integrity` | SHA-256 manifest inside the distribution ZIP |
| [`05_formalization`](preprints/POISSON/05_formalization/) | Separate bilingual companion and axiom record |
| [`formalization`](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization) | Frozen Lean project, certificates and verification scripts |
| [`archives`](archives/README.md) | Permanent release archives and checksums |

Extract the proof ZIP, then from its root run the commands below. In the repository the two audit drivers are stored as `formalization/AppendixAudit.lean.txt` and `formalization/Audit.lean.txt` (in the v1.0 ZIP they are `.lean` files).

```sh
lake exe cache get
lake build
lake env lean AppendixAudit.lean.txt
lake env lean Audit.lean.txt
sha256sum -c verification/sources.sha256
```

The repository root also carries `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` (with `srcDir = "formalization"`), so the same Lean project builds from the root and other Lake packages can `require` it without a `subDir`. These root files change no Lean source.

**Provenance of the Lean sources / Procedencia.** The Lean development was imported byte for byte from the private freeze (combinatorics-graph-theory-papers @ a512910) in commit `46de2bb`; the Preprint 1.0 audit and the historical records in `publication/` cover that snapshot. Commit `19c91ce` then added the license header to every compiled `.lean` file, reduced `Challenge.lean` to the 32 statements of Appendix A, renamed the audit drivers to `.lean.txt` and refreshed `formalization/verification/sources.sha256` for that inventory. Commit `02ceb8e` moved the 44 Challenge definitions into the new module `Poisson/Spec.lean`, imported by the Challenge and by the proof modules (23 files changed; no statement changed), so `sources.sha256` no longer matches those 23 files. Palomar verifies the submitted commit, not the freeze.

**Erratum to Preprint 1.0, Section 3.2.** The opening claim of Section 3.2 attributes the bound $m<3.460241$ on $K_8$ to the edge marginal cap $1/7$ alone. That is not enough: a uniform perfect matching of $K_8$ with one designated edge deleted whenever it occurs respects the cap and has expected size $27/7>3.460241$. The bound holds, and is proved in Lean (`eight_capped_mass_residual_tuned`), for laws that also pass every perfect test at both activities $t=21/10$ and $t=25/12$; the released manuscript is not modified.

See the [release audit](publication/AUDIT.md), [provenance](publication/PROVENANCE.md), [release gate](publication/RELEASE_GATE.md) and [reproduction instructions](preprints/POISSON/03_reproducibility/README.md). The immutable v1.0 tag identifies the audited edition; subsequent changes to the repository landing page do not replace the released assets.

## Citation and licenses / Cita y licencias

Traverso Gianini, J. P. (2026). *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0. December 7, 2026. Reserved DOI: 10.5281/zenodo.24954502.

[ORCID](https://orcid.org/0009-0003-6068-4096) · [Citation metadata](CITATION.cff) · [Licenses](LEGAL_NOTICES.md) · [Notices](NOTICE.md).

All contents of this repository, including the manuscripts and companions, are licensed under **Apache-2.0** ([LICENSE](LICENSE)); third-party notices are preserved. The published Zenodo and alphaXiv editions are additionally available under CC BY 4.0.

## Authorship and review / Autoría y revisión

The author directed the research and remains responsible for the arguments, citations, code and presentation. ChatGPT/Codex assisted with the mathematical development, formalization and writing; Claude Opus 5.5 assisted with mathematical and editorial review. No AI system is listed as an author. The documented AI-assisted review and formal checks do not constitute independent human peer review.

El autor dirigió la investigación y mantiene la responsabilidad por los argumentos, las citas, el código y la presentación. ChatGPT/Codex colaboró en el desarrollo matemático, la formalización y la redacción; Claude Opus 5.5 colaboró en la revisión matemática y editorial. Ningún sistema de IA figura como autor. Las revisiones asistidas por IA y la comprobación formal no equivalen a una revisión humana independiente por pares.
