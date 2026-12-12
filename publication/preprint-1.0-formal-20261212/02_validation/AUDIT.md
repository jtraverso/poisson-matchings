# Internal audit — Poisson Preprint 1.0, complete formal companion

**Decision: PASS for the proved manuscript claims and release preparation.**  
**Formal revision: December 12, 2026 · `v1.0-formal-20261212`.**

The original English and Spanish manuscripts remain Preprint 1.0, dated December
7, 2026. This revision supplies the complete formal companion, the exact source
union required to reproduce it, the public interfaces, and the verification
records. Operational publication receipts are recorded separately after CI and
publication; they do not change these frozen documents.

## 1. Frozen source and mathematical coverage

The immutable source anchor is
[`7ffd3552e3817d5531866b7764c6a5310d344faf`](https://github.com/jtraverso/poisson-matchings/tree/7ffd3552e3817d5531866b7764c6a5310d344faf/formalization/supplements/poisson-closure-20261212).
Its complete project is `formalization/supplements/poisson-closure-20261212`.
The original manuscript and proof provenance is commit
`b36f9d30eed01e28f190079b8a2dd646171d9695`.

The independent [scope review](POISSON-SCOPE-REVIEW.md) and
[claim inventory](POISSON-CLAIM-INVENTORY.json) identify 41 rows:

| Classification | Rows | Meaning |
|---|---:|---|
| `CERT_LEAN` | 37 | Mathematical claims checked against their Lean statements and proofs |
| `INTERNAL_LEAN_STEP` | 1 | The K8 quartic stationary-polynomial and sign argument inside its complete public theorem |
| `BIBLIOGRAPHIC_CONTEXT` | 1 | The comparison attributed to Roos, not an assumption of the local proof |
| `OPEN_RESEARCH` | 2 | The scaled asymptotic limit and the exact capped heterogeneous K8 optimum |

Every numbered proved statement has public endpoints: Lemma 2.1, Theorem 2.2,
Corollaries 2.3 and 2.4, Theorems 3.1 and 3.2, Corollary 3.3, Theorem 4.1, and
Lemma 5.1. The manuscript export client checks 83 distinct names serving the 37
certified rows. There are no pending proved claims in the source manifest.

The completion includes the general unique positive contact and transcendence
of both contact coordinates for every rank at least three; exact printed
precision cells; the Newton identities, Jacobian and residual bounds; the capped
root and margins; finite sign precision for every actual bisection midpoint;
the original wide K6 interval signs and derivative bound; and the remaining
matching, rounding, asymptotic-bound, and coefficient statements. The numerical
decider theorem concerns the mathematical rational decider under its proved
error bounds; it does not claim verification of an arbitrary Python program.

## 2. Strict compilation and public exports

The integrated [rebuild receipt](REBUILD-RECEIPT.json),
[export summary](EXPORT-SUMMARY.json), and
[manuscript export receipt](MANUSCRIPT-EXPORT-RECEIPT.json) record:

| Gate | Verified result |
|---|---:|
| Strictly compiled project source modules | 174 |
| Mathematical modules in the kernel census | 155 |
| Kernel declarations, including private auxiliaries | 3,049 |
| Kernel declarations with proposition types | 2,571 |
| Kernel declarations of class `theorem` | 2,567 |
| Public proofs checked by ordinary import | 1,535 |
| Named public interfaces | 310: 227 theorems and 83 definitions |
| Distinct manuscript interface names checked | 83 |
| Numbered manuscript statements covered | 9 |
| Pending proved claims | 0 |

The public entry point is:

```lean
import PoissonFormalSupplement
```

The exhaustive public-proof client, the named interface client, and the complete
kernel census are separate checks. The transitive axiom union is exactly
`Classical.choice`, `Quot.sound`, and `propext`. Strict compilation, the axiom
census, and the source manifest jointly enforce the absence of proof holes and
unapproved axioms in the certified project.

All 174 project sources were compiled in the new isolated output. The final
local invocation compiled three changed source modules and continued from 171
successful compilations in that same output, verifying source, environment,
dependency, log, and object identities. It reused no external project objects
from Paper IV. The included module receipts preserve the successful origin
compilation of every continued module. The coordinator independently checked
these identities in [COORDINATOR-INTEGRATED-REVIEW.json](COORDINATOR-INTEGRATED-REVIEW.json).

The publication CI recompiles all 174 project sources afresh, with zero
continued project modules and zero external project objects. It compares the
new scope, counts, source and rebuild-script hashes, compiler identity, and all
dependency revisions with this frozen receipt. Publication is gated on this
fresh check after merge to `main`; PR CI independently checks the candidate.

## 3. Source roles and provenance

The standalone archive contains the exact source union, dependency pins,
component receipts, semantic review, full census, generated clients, and source
logs. The original registration template `Challenge.lean` is retained as
historical statement-only provenance outside the certified `lean/` tree; its
historical placeholders are not proofs. Four original `Specification.*`
modules are compiled in isolation because their identifiers duplicate the
solution implementations. The mathematical barrel and census use the proved
implementations.

The source package contains 438 files, including 196 integrated evidence files.
Nine large evidence files use deterministic gzip compression. Their evidence
manifest records SHA-256 and size for both compressed storage and full original
content, so the kernel census and logs remain complete. No full declaration
catalog has been replaced by a selected list.

## 4. Reproducibility

The toolchain is Lean **4.35.0-rc3**, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`, with Mathlib at
`c55e6e786f49471c72fbddbec5415808896aec1e`. All other dependency revisions are
recorded in the manifest and rebuild receipt.

```sh
python3 formalization/supplements/poisson-closure-20261212/rebuild.py \
  --output-dir /tmp/poisson-closure-build --jobs 2
```

For the standalone source ZIP, run `python3 rebuild.py --output-dir ...` from
its extracted root. The default rebuild uses fresh project compilation.

| Frozen item | SHA-256 |
|---|---|
| Source manifest | `1a291047fd499f3e0431da10e99b881d97fe0ed5ee8af4687576ac5f4729d57c` |
| Rebuild script | `48f2ae6d32fef948d51d092b29a8f7ebb97c41464235dd16b1bfb2362ea6ed77` |
| Integrated rebuild receipt | `3bbff653449bd516ef6982c655e52202dd7c3d96bfa0f8b7309292724fd70c64` |
| Manuscript export receipt | `116930205a85ce3b318946098e9a9c301085750a38bc27d62c995e741187bb09` |
| Complete uncompressed kernel census | `b31e01dd89f6c3505d7fb42b4365c899331e795e5c880125266922f02d7ed355` |

## 5. Editorial and distribution checks

The two revised companions each have five pages and preserve all 57 mathematical
expressions in the Markdown-to-TeX conversion. All ten pages were inspected;
the final rasters are identical to the inspected baseline. The PDF links to the
source use the immutable commit above. The editorial manifest, scripts, layout,
render logs, link checks, and page-level visual evidence accompany the files in
`05_formalization/editorial/`.

The original manuscript PDFs are preserved byte for byte:

| Manuscript | SHA-256 |
|---|---|
| English | `55119419e1910581f13ff85ab362b75eba175d67c28eb98f2f882b95478d51d3` |
| Spanish | `bbe72d17215498dd3bbd625e602e7a6df7a1aa2136b9ffba3bb596e1a3547c45` |

The eight release assets consist of the four PDFs, a complete formal-source ZIP,
a full distribution ZIP, its SHA-256 sidecar, and `SHA256SUMS`. Preparation checks
that both ZIPs match the committed source and current documents, every checksum
and member count agrees, and no source anchor is unresolved. The full archive
includes its own complete member manifest. Existing public tags or assets are
never overwritten. The [workflow review](PUBLICATION-WORKFLOW-REVIEW.json)
records the independent review and focused checks of these publication gates.

The DOI printed throughout the edition is
[10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502). Publication
receipts record its activation independently of the frozen mathematical text.
