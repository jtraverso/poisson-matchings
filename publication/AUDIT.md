# Release audit · Poisson bounds · Preprint 1.0

**Decision: PASS — mathematical freeze and complete private distribution checks.**

Date: December 7, 2026. Reserved DOI: **10.5281/zenodo.24954502**. Repository visibility, release publication and the separate Zenodo deposit are not represented by the historical technical PASS. The final workflow requires an independent extracted-package preflight before publishing.

| Gate | Result | Evidence |
|---|---|---|
| Frozen mathematical source | **PASS** | All **150** imported Git source blobs (947,985 bytes) match the source freeze `a512910d0000c897b6af4855c35fc70b36df6826` byte-for-byte, including 84 Lean proof modules and the pinned Mathlib/Lean files. |
| Fresh formal compilation | **PASS** | [Lean GitHub Actions run #47933993839](https://github.com/jtraverso/poisson-matchings/actions/runs/47933993839) completed successfully. Pinned Lean 4.35.0-rc3, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. |
| Kernel axiom audit | **PASS** | The fresh run compared 32 primary declarations and the original 140-declaration audit against the recorded outputs. Every published declaration depends only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry` in proof modules; the statement-only Challenge template has intentional holes. |
| Independent arithmetic | **PASS** | Fresh K6 and K8 interval tests, sealed combinatorics, capped-mass verifier, and eight Certo-Math certificates replayed in the Lean freeze. |
| Bilingual manuscripts | **PASS** | [Bilingual Actions run #47936405166](https://github.com/jtraverso/poisson-matchings/actions/runs/47936405166) compiled the EN/ES full manuscripts and formal companions twice with XeLaTeX and matched theorem/equation/bibliography identifiers. |
| Full reproducibility package | **PASS** | The earlier run built `poisson-matchings-proof.zip`, verified source SHA-256, tested ZIP integrity and generated its SHA-256 checksum. The subsequent release audit downloaded and verified the extracted archive independently; the final workflow explicitly repeats this test. All five scripts named in Appendix A are present under their documented paths. |
| Extracted ZIP standalone gate | **PASS** | The release verifier operates both inside the checked-out repository and on the extracted distribution. It reads the 129 pinned SHA-256 entries directly from the inner proof archive and executes the capped-mass verifier from that archive. |
| Mathematical scope and attribution | **PASS** | General positive-contact uniqueness/transcendence are proved in the manuscript, while the corresponding Lean statements cover r=3 and r=4; Mathlib Lindemann sources are credited. The Claude Opus 5.5 review is not described as independent. |
| Publication metadata | **PASS** | Both languages list author contact, official repository, reserved DOI, MSC 2020 and the adapted AI responsibility statement. CITATION.cff and license/provenance match the package. |

**Independent-kernel scope:** NanoDa and con-ron results are historical frozen comparisons, not newly executed by this GitHub Actions round. The fresh Lean kernel and rational verifier executions above are new. A private GitHub source repository does not by itself constitute a Zenodo deposit. The DOI is reserved and not yet activated.

**Distribution policy:** the final packaging workflow checks the manifest, all local documentation links and the extracted ZIP before publishing permanent v1.0 assets. See the live [release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0) for publication status. Zenodo activation and repository visibility remain separate actions.
