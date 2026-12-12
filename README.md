# Poisson bounds for marked matchings and the optimal retained mass

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 7, 2026**  
**Complete formal companion · December 12, 2026**

[![Formal revision](https://img.shields.io/badge/Formal_revision-2026--12--12-blue)](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212) [![Lean 4](https://img.shields.io/badge/Lean-4.35.0--rc3-blue)](formalization/supplements/poisson-closure-20261212/) [![Verification](https://img.shields.io/badge/Verification-PASS-brightgreen)](publication/preprint-1.0-formal-20261212/02_validation/AUDIT.md)

**Preprint on alphaXiv / Preprint en alphaXiv:** [Read the paper / Leer el artículo](https://www.alphaxiv.org/abs/2612.poisson-bounds-marked-matchings-retained-mass)

**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502).

[Verified publication, fresh CI, and permanent receipts](publication/receipts/v1.0-formal-20261212/README.md).

This paper characterizes when a uniform perfect matching admits a scale-one Poisson comparison on a prescribed set of marked edges. It then determines the optimal expected size of a partial matching under the full Poisson comparison and a common perfect-test mean. The mathematical manuscript and the separate formal companion are available in English and Spanish.

Este artículo caracteriza cuándo un emparejamiento perfecto uniforme admite una comparación de Poisson de escala uno sobre un conjunto de aristas marcadas. Luego determina la masa esperada óptima de un emparejamiento parcial sujeto a la comparación completa y a una media común para las pruebas perfectas. El manuscrito matemático y su complemento formal se ofrecen en inglés y español.

## PDF downloads / Descargar PDF

| Work / Trabajo | English | Español |
|---|---|---|
| **Mathematical manuscript / Manuscrito** | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-en.pdf) · [LaTeX](preprints/POISSON/01_manuscript/poisson-matchings-en.tex) · [Markdown](preprints/POISSON/01_manuscript/poisson-matchings-en.md) | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-es.pdf) · [LaTeX](preprints/POISSON/01_manuscript/poisson-matchings-es.tex) · [Markdown](preprints/POISSON/01_manuscript/poisson-matchings-es.md) |
| **Formal companion / Complemento formal** | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0-formal-20261212/poisson-companion-20261212-en.pdf) · [Markdown](publication/preprint-1.0-formal-20261212/05_formalization/companion-en.md) | [PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0-formal-20261212/poisson-companion-20261212-es.pdf) · [Markdown](publication/preprint-1.0-formal-20261212/05_formalization/companion-es.md) |

[Complete edition with revised formal companion (ZIP)](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0-formal-20261212/poisson-matchings-preprint-1.0-formal-20261212.zip) · [SHA-256](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0-formal-20261212/poisson-matchings-preprint-1.0-formal-20261212.zip.sha256) · [Original v1.0 release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0).

## Main mathematical results / Resultados principales

| Result | Contribution / Aporte |
|---|---|
| Marked-support criterion / Criterio de soporte marcado | For a uniform perfect matching on $K_{2r}$, the full nonnegative Poisson comparison on $H$ holds exactly when $H$ contains no perfect matching ($r\ge2$). |
| Exact marginals / Marginales exactas | On $K_{2r-1}$, independent thinning realizes arbitrary prescribed marginals in $[0,1/(2r-1)]$ with the Poisson upper comparison. |
| Optimal retained mass / Masa retenida óptima | With common perfect-test means, an optimal partial-matching law deletes at most one edge of a uniform perfect matching. On four vertices $\theta_2=3-\sqrt{3}$. |
| Positive contact / Contacto positivo | For $r\ge3$, the manuscript and Lean companion establish a unique positive point of tangency and transcendence of the optimum and contact. $\theta_3\approx2.2645068827512$, $\theta_4\approx3.2562632431107$. |
| Asymptotic order / Orden asintótico | $\theta_r-(r-1)=\Theta(r^{-1/4})$. |
| Heterogeneous means / Medias heterogéneas | On $K_8$ with edge marginal cap $1/7$, the expected size is strictly below $3.460241$; the exact heterogeneous optimum remains open. |

The manuscript also gives related rank criteria for partitions and transversals, and compares the results with established concentration bounds.

## Formalization and verification / Formalización y verificación

The [complete formal supplement](formalization/supplements/poisson-closure-20261212/) pins Lean **4.35.0-rc3** and Mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e`. It supplies the nine numbered manuscript statements and the proved auxiliary claims, including the general contact theorem for every $r\ge3$, the exact numerical cells, the derivative and residual estimates, and the capped-envelope calculation.

The [dated formal release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212) preserves the original manuscript PDFs and supplies a revised bilingual companion, self-contained source, full kernel census, public-import clients, and integrity receipts. Its [claim correspondence and audit](publication/preprint-1.0-formal-20261212/02_validation/AUDIT.md) identify the exact scope.

The public entry point is:

```lean
import PoissonFormalSupplement
```

From the repository root, reproduce the complete strict audit:

```sh
python3 formalization/supplements/poisson-closure-20261212/rebuild.py \
  --output-dir /tmp/poisson-complete-rebuild --jobs 2
```

The wrapper compiles every source in the certified project, enumerates all owned kernel declarations, audits their transitive axioms, and verifies all public proofs through an independent import client. A separate client checks the named manuscript interfaces and their complete types. The accepted axiom set is `propext`, `Classical.choice`, and `Quot.sound`.

El suplemento formal del 12 de diciembre cubre los nueve enunciados numerados y las afirmaciones auxiliares demostradas del manuscrito. Incluye el contacto general para todo $r\ge3$, los intervalos numéricos exactos y las estimaciones derivadas. El paquete permite recompilar las pruebas y repetir la auditoría de axiomas y de acceso público.

The original [v1.0 source and assets](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0) retain the December 7 formalization. Their specific contact statements cover $r=3,4$; the subsequent formal revision supplies the general theorem and the additional claims. Historical receipts describe their original scope.

## Reproducibility / Reproducibilidad

| Directory / Carpeta | Contents / Contenido |
|---|---|
| [`01_manuscript`](preprints/POISSON/01_manuscript/) | Mathematical article, EN/ES, sources; PDFs in the release |
| [`02_validation`](preprints/POISSON/02_validation/README.md) | Mathematical and editorial validation |
| [`03_reproducibility`](preprints/POISSON/03_reproducibility/README.md) | Reproduction instructions and numerical supplement |
| `04_integrity` | SHA-256 manifest inside the distribution ZIP |
| [`05_formalization`](publication/preprint-1.0-formal-20261212/05_formalization/) | Revised bilingual companion |
| [`formalization`](formalization/supplements/poisson-closure-20261212/) | Complete Lean source project, provenance, certificates, and verification scripts |
| [`archives`](archives/README.md) | Permanent release archives and checksums |

For the historical v1.0 proof ZIP, the original reproduction commands remain:

```sh
lake exe cache get
lake build
lake env lean AppendixAudit.lean
lake env lean Audit.lean
sha256sum -c verification/sources.sha256
```

For the historical v1.0 edition, see the [release audit](publication/AUDIT.md), [provenance](publication/PROVENANCE.md), [release gate](publication/RELEASE_GATE.md), and [reproduction instructions](preprints/POISSON/03_reproducibility/README.md). The complete formal companion is frozen by `v1.0-formal-20261212`; the original `v1.0` tag preserves the December 7 edition.

## Citation and licenses / Cita y licencias

Traverso Gianini, J. P. (2026). *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0. December 7, 2026. DOI: 10.5281/zenodo.24954502.

[ORCID](https://orcid.org/0009-0003-6068-4096) · [Citation metadata](CITATION.cff) · [Licenses](LICENSE.md) · [Notices](NOTICE.md).

The manuscripts and companions are licensed under **CC BY 4.0**; original source and packaging materials under **Apache-2.0**, with third-party notices preserved.

## Authorship and review / Autoría y revisión

The author directed the research and remains responsible for the arguments, citations, code and presentation. ChatGPT/Codex assisted with the mathematical development, formalization and writing; Claude Opus 5.5 assisted with mathematical and editorial review. No AI system is listed as an author. The documented AI-assisted review and formal checks do not constitute independent human peer review.

El autor dirigió la investigación y mantiene la responsabilidad por los argumentos, las citas, el código y la presentación. ChatGPT/Codex colaboró en el desarrollo matemático, la formalización y la redacción; Claude Opus 5.5 colaboró en la revisión matemática y editorial. Ningún sistema de IA figura como autor. Las revisiones asistidas por IA y la comprobación formal no equivalen a una revisión humana independiente por pares.

