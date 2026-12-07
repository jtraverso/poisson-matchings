# Poisson bounds for marked matchings and the optimal retained mass

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 7, 2026**

**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502). The DOI has been reserved by the author; Zenodo activation is a separate deposition step. This GitHub repository remains private until the author changes its visibility.

## Bilingual editions

| Document | English | Español |
|---|---|---|
| Manuscript | [PDF](preprints/POISSON/01_manuscript/poisson-matchings-en.pdf) · [MD](preprints/POISSON/01_manuscript/poisson-matchings-en.md) · [TeX](preprints/POISSON/01_manuscript/poisson-matchings-en.tex) | [PDF](preprints/POISSON/01_manuscript/poisson-matchings-es.pdf) · [MD](preprints/POISSON/01_manuscript/poisson-matchings-es.md) · [TeX](preprints/POISSON/01_manuscript/poisson-matchings-es.tex) |
| Formal companion | [PDF](preprints/POISSON/05_formalization/companion-en.pdf) · [MD](preprints/POISSON/05_formalization/companion-en.md) · [TeX](preprints/POISSON/05_formalization/companion-en.tex) | [PDF](preprints/POISSON/05_formalization/companion-es.pdf) · [MD](preprints/POISSON/05_formalization/companion-es.md) · [TeX](preprints/POISSON/05_formalization/companion-es.tex) |

## Mathematical contribution

The marked-support Poisson comparison for a uniform perfect matching holds exactly when the marked graph contains no perfect matching. Among all partial-matching laws with common perfect-test means and the full Poisson comparison, the maximum expected size is attained by a uniform perfect matching with at most one edge removed. If $x_r=\theta_r-(r-1)$, then $x_r=\Theta(r^{-1/4})$. The first positive contacts occur at $K_6$ and $K_8$. With arbitrary perfect-test means and edge marginal cap $1/7$ in $K_8$, the note obtains the strict upper bound $3.460241$; the exact heterogeneous optimum remains open.

## Formal proof and reproducibility

The frozen Lean project is in [formalization/](formalization/). It pins Lean 4.35.0-rc3 and Mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e`. It contains all original source modules, exact rational certificates, recorded axioms, verification scripts, and a reproduction guide. The [CI freeze](.github/workflows/lean-freeze.yml) recompiles the proof and checks it independently of the previously recorded build.

The GitHub release `v1.0` is intended to carry `poisson-matchings-proof.zip` separately and as an entry inside the full edition archive. The paper's statements on global positive-contact uniqueness and transcendence are proven in the written text for all $r\ge3$; these specific Lean statements are available at $r=3,4$.

See [reproduction instructions](preprints/POISSON/03_reproducibility/README.md), [release audit](publication/AUDIT.md), [source provenance](publication/PROVENANCE.md), [citation metadata](CITATION.cff), and [licensing](LICENSE.md).
