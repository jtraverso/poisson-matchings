# Poisson formal supplement — 12 December 2026

This directory is a self-contained Lean source project for the original Poisson formalization and the verified supplements developed on 12 December 2026. The manuscript remains **Preprint 1.0**, at release `v1.0`. This formal revision does not change the manuscript, its DOI, the original release, or the frozen Paper IV files.

The source manifest records every module, its SHA-256, its role, and its origin. The certified project includes the 92 solution, specification, and audit modules from the original Poisson proof archive. Its remaining file, `Challenge.lean`, is preserved unchanged under `provenance/original-v1/`: the original README identifies it as a statement-only registry template with 89 placeholders. It is outside the proof imports and the certified source scope. The project adds only the source closure needed from Paper IV, together with the new certified sources and two audit tools. Overlapping original sources are byte-identical and appear once in the project.

## Anchors and scope

| Component | Fixed source | Verified scope |
|---|---|---|
| Original Poisson formalization | `jtraverso/poisson-matchings`, `b36f9d30eed01e28f190079b8a2dd646171d9695` (`v1.0`) | Original 92 solution/specification/audit modules and the 32 endpoints in its appendix audit; the separate registry template is preserved as provenance |
| Imported mathematical closure | `jtraverso/lovasz-theta`, `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1` | Only the necessary graph/common-test source closure, with original bytes and provenance |
| General contact | Five new mathematical modules, with independent activity, uniqueness, and joint receipts | For every `r ≥ 3`, the actual optimal mass has exactly one positive contact. Every such contact is tangent, and both the mass and the activity are transcendental over `ℚ` |
| Printed precision | Five new mathematical modules, with their own receipt | Exact rational enclosures attached to the actual `GraphEvenClique.theta` for `r = 3, 4`, the printed widths, and the printed 24-place rounding for `r = 4` |
| Auxiliary manuscript interfaces | Four new mathematical modules, with their own receipt | Heterogeneous odd rounding, unrestricted-mass optimization, the rescaled upper-bound limit, and the explicit five-cycle example |

The machine-readable `pending_claims` field in `SOURCE-MANIFEST.json` identifies any auxiliary manuscript assertions that are still outside the integrated certificate. A source count or an export count does not establish semantic coverage of an additional manuscript assertion. Component receipts retain their individual scope.

## Reproduce

With the pinned Lean toolchain available through `elan` or on `PATH`, run from the repository root:

```sh
python3 formalization/supplements/poisson-closure-20261212/rebuild.py --output-dir /tmp/poisson-closure-build
```

The wrapper detects Lean from this project's `lean-toolchain`, verifies the audited Linux x86-64 compiler, obtains the exact Mathlib dependencies, and builds into the separate output directory. All project sources are already bundled. It does not download the full Paper IV source tree.

The default run freshly compiles every bundled source with warnings treated as errors. It then enumerates the kernel declarations owned by every mathematical source module, checks their transitive axioms, and records full kernel types. A separate client imports `PoissonFormalSupplement` and verifies access to every public proof declaration found by that census. Another client checks the named original and supplemental interfaces, including their definitions.

The only accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The output records fresh object and log hashes; these are observations of that build and are not required to equal hashes from another machine or output path.

Use `--jobs N` to set local compilation concurrency, `--lean-prefix PATH` to select an installed compiler prefix, or `--prepare-only` to verify and copy the sources without running Lean. `--resume` continues the same isolated output and checks the source, dependency objects, compilation log, and output hashes before reusing an individually passed module. Two optional read-only cache arguments are documented by `--help`; receipts explicitly distinguish external source-A objects, fresh compilation, and checked continuation within the current output. A default fresh-source run uses neither type of project-object reuse.

## Evidence and public interface

The public entry point is:

```lean
import PoissonFormalSupplement
```

The principal general-contact endpoint is `UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact`. The printed-precision endpoints include `UnifiedPSD.PoissonNumerical.actual_k6_printed_precision` and `UnifiedPSD.PoissonNumerical.actual_k8_printed_precision`. Their exact types and assumptions are written to `NAMED-ENDPOINTS.json` by the rebuild.

`REBUILD-RECEIPT.json` is the aggregate execution result. `MODULE-RECEIPTS.json` records every source compilation. `KERNEL-DECLARATIONS.jsonl` contains the complete scoped kernel census, including private auxiliaries. `EXPORT-SUMMARY.json` distinguishes that census from the independent public-import check and the named manuscript interfaces. These files are produced in the chosen output directory.

The archived component receipts in `evidence/` record the earlier strict runs that certified each new mathematical component. Historical absolute build paths in those receipts are provenance; the public command above is the portable replay.

Original Lean and Python code uses Apache License 2.0. Third-party source attribution and licenses are preserved in `licenses/` and in the unchanged source headers. Explanatory text follows the repository's CC BY 4.0 license.
