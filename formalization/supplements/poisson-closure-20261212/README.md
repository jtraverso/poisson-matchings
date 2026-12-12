# Poisson formal supplement — 12 December 2026

This directory is a self-contained Lean source project for the original Poisson formalization and the verified supplements developed on 12 December 2026. The manuscript remains **Preprint 1.0**, at release `v1.0`. This formal revision does not change the manuscript, its DOI, the original release, or the frozen Paper IV files.

The source manifest records every module, its SHA-256, its role, and its origin. The certified project includes the 92 solution, specification, and audit modules from the original Poisson proof archive. Its remaining file, `Challenge.lean`, is preserved unchanged under `provenance/original-v1/`: the original README identifies it as a statement-only registry template with 89 placeholders. It is outside the proof imports and the certified source scope. The project adds only the source closure needed from Paper IV, together with the new certified sources and two audit tools. Overlapping original sources are byte-identical and appear once in the project.

The four original `Specification.*` modules preserve the registry's definitions and are compiled independently. The public module imports their implementations under `Poisson`; the registry copies use those same declaration names. The source manifest identifies this separate specification role explicitly, and the kernel census covers the implementation environment.

## Anchors and scope

| Component | Fixed source | Verified scope |
|---|---|---|
| Original Poisson formalization | `jtraverso/poisson-matchings`, `b36f9d30eed01e28f190079b8a2dd646171d9695` (`v1.0`) | Original 92 solution/specification/audit modules and the 32 endpoints in its appendix audit; the separate registry template is preserved as provenance |
| Imported mathematical closure | `jtraverso/lovasz-theta`, `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1` | Only the necessary graph/common-test source closure, with original bytes and provenance |
| General contact | Five new mathematical modules, with independent activity, uniqueness, and joint receipts | For every `r ≥ 3`, the actual optimal mass has exactly one positive contact. Every such contact is tangent, and both the mass and the activity are transcendental over `ℚ` |
| Printed precision | Five new mathematical modules, with their own receipt | Exact rational enclosures attached to the actual `GraphEvenClique.theta` for `r = 3, 4`, the printed widths, and the printed 24-place rounding for `r = 4` |
| Auxiliary manuscript interfaces | Four new mathematical modules, with their own receipt | Heterogeneous odd rounding, unrestricted-mass optimization, the rescaled upper-bound limit, and the explicit five-cycle example |
| Numerical auxiliaries | Twelve new mathematical modules, with their own receipt | Printed implicit root branch and derivative identities; the actual Jacobian bound and residual estimate; the capped-envelope root and rational margin; and quartic Taylor margins |
| Literal capped-profile interface | One new mathematical module, with its own receipt | Exact identification of the affine envelope expression with the manuscript's quartic profile, and its printed strict margin |

| Finite sign decision | Two new mathematical modules, with their own receipt | Eventual decisive rational sign tests at every midpoint of the actual eight-vertex mass bracket |
| Remaining manuscript interfaces | Three new mathematical modules, with their own receipt | Simultaneous coefficient attainment, the full-retention probability, and the numerical table and explicit quadratic bound |
| Six-vertex interval signs | One new mathematical module, with its own receipt | The three printed stationary-polynomial signs on the full mass interval `[2.264, 2.265]`, and positivity of its mass derivative on the printed rectangle |

The final `MANUSCRIPT-COVERAGE.json` records the independent correspondence review: all nine numbered manuscript statements and 37 claim rows have certified Lean interfaces. One internal proof step is recorded separately, one comparison is attributed bibliographic context, and two research questions remain open. Its 83 distinct interface names all pass the integrated named client; `pending_claims` is empty. Source and export counts describe the implementation scope; the claim-by-claim mapping supplies the semantic coverage. Component receipts retain their individual scope.

## Completed integrated audit

The final aggregate run is **PASS**. It strictly compiled all 174 bundled sources in the isolated integration output, with warnings treated as errors and no external project objects reused. Checked continuation within that same output retained earlier successful compilations after verifying the compiler, dependency pins, source, dependency objects, logs, and all compiled sidecars.

| Gate | Final result |
|---|---:|
| Bundled source modules strictly compiled | 174 |
| Mathematical implementation modules in the kernel census | 155 |
| Kernel declarations, including private auxiliaries | 3,049 |
| Kernel proof-valued declarations | 2,571 |
| Declarations of Lean theorem kind | 2,567 |
| Public proof declarations verified through ordinary import | 1,535 |
| Named public interfaces, including definitions | 310 |
| Distinct interfaces required by the manuscript mapping | 83 |
| Certified claim rows / numbered manuscript statements | 37 / 9 |

The exact results are in [INTEGRATION-STATUS.json](INTEGRATION-STATUS.json), [the aggregate receipt](evidence/integrated/REBUILD-RECEIPT.json), and [the manuscript access receipt](evidence/integrated/MANUSCRIPT-EXPORT-RECEIPT.json). The axiom union is exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

With the pinned Lean toolchain available through `elan` or on `PATH`, run from the repository root:

```sh
python3 formalization/supplements/poisson-closure-20261212/rebuild.py --output-dir /tmp/poisson-closure-build
```

The wrapper detects Lean from this project's `lean-toolchain`, verifies the audited Linux x86-64 compiler, obtains the exact Mathlib dependencies, and builds into the separate output directory. All project sources are already bundled. It does not download the full Paper IV source tree.

The default run freshly compiles every certified project source under `lean/`, with warnings treated as errors. It then enumerates the kernel declarations owned by every mathematical source module, checks their transitive axioms, and records full kernel types. A separate client imports `PoissonFormalSupplement` and verifies access to every public proof declaration found by that census. Another client checks the named original and supplemental interfaces, including their definitions.

The only accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The output records fresh object and log hashes; these are observations of that build and are not required to equal hashes from another machine or output path.

Use `--jobs N` to set local compilation concurrency, `--lean-prefix PATH` to select an installed compiler prefix, or `--prepare-only` to verify and copy the sources without running Lean. `--resume` continues the same isolated output and checks the source, dependency objects, compilation log, and output hashes before reusing an individually passed module. Two optional read-only cache arguments are documented by `--help`; receipts explicitly distinguish external source-A objects, fresh compilation, and checked continuation within the current output. A default fresh-source run uses neither type of project-object reuse.

`--compile-only` creates a strict source-build checkpoint while explicitly leaving the aggregate export audit pending. It is intended for integration work and does not produce a completed aggregate certificate.

## Evidence and public interface

The public entry point is:

```lean
import PoissonFormalSupplement
```

The principal general-contact endpoint is `UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact`. The printed-precision endpoints include `UnifiedPSD.PoissonNumerical.actual_k6_printed_precision` and `UnifiedPSD.PoissonNumerical.actual_k8_printed_precision`. Their exact types and assumptions are written to `NAMED-ENDPOINTS.json` by the rebuild.

`REBUILD-RECEIPT.json` is the aggregate execution result. `MODULE-RECEIPTS.json` records every source compilation. `KERNEL-DECLARATIONS.jsonl` contains the complete scoped kernel census, including private auxiliaries. `EXPORT-SUMMARY.json` distinguishes that census from the independent public-import check and the named manuscript interfaces. These files are produced in the chosen output directory. Their completed integrated snapshot is preserved under `evidence/integrated/`. Large catalogs and logs have a `.gz` suffix; [EVIDENCE-MANIFEST.json](evidence/integrated/EVIDENCE-MANIFEST.json) records both compressed and original SHA-256 values and byte lengths. Decompressing them recovers the exact audit output. The snapshot also includes all 174 successful source logs, the three generated verification clients and their receipts, the recorded compiler/dependency identity, and the narrowly bound historical continuation-provenance receipt.

The complete claim mapping is [MANUSCRIPT-COVERAGE.json](MANUSCRIPT-COVERAGE.json); its independent reviews are preserved in `evidence/semantic-review/`. Paths inside historical reviews describe the original component audit folders. The package's source manifest maps each component to its actual bundled sources and receipt.

The earlier GitHub Actions run archived under `evidence/contact-ci-48979432363/` verified the contact-only supplement. The completed integrated receipt above is a separate local strict run of this full source graph.

The archived component receipts in `evidence/` record the earlier strict runs that certified each new mathematical component. Historical absolute build paths in those receipts are provenance; the public command above is the portable replay.

Two independently developed components originally named their client file `AuxiliaryPublicClient.lean`. In this combined project, the numerical client's file is named `NumericalAuxiliaryPublicClient.lean`; its bytes and SHA-256 are unchanged. The source manifest records that filename alias. Mathematical module names, declaration names, hypotheses, and proofs are unchanged.

Original Lean and Python code uses Apache License 2.0. Third-party source attribution and licenses are preserved in `licenses/` and in the unchanged source headers. Explanatory text follows the repository's CC BY 4.0 license.

## Package-integrity checks

`verify_package.py` checks the complete package manifest and source provenance without compiling Lean. `validate_packaging.py --report /tmp/poisson-package-validation.json` exercises nine focused acceptance, corruption, path-isolation, and continuation-environment checks on disposable copies. Its test fixtures are outside the mathematical build and make no proof claim. The recorded result is `evidence/packaging/INTEGRATION-PACKAGING-VALIDATION.json`.
