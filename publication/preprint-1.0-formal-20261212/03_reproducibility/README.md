# Reproduce the dated formal revision

The manuscript is Preprint 1.0, first published on December 7, 2026. Its English
and Spanish PDF bytes are unchanged. The complete formal companion is revised
on December 12, 2026 and has the separate tag `v1.0-formal-20261212`.

From the root of the extracted distribution, verify all supplied files:

```sh
python3 03_reproducibility/verify_distribution.py
```

Extract `05_formalization/poisson-matchings-formal-complete-20261212.zip` into a
separate directory. From its `poisson-matchings-formal-complete-20261212` root,
run:

```sh
python3 verify_package.py
python3 rebuild.py --output-dir /tmp/poisson-complete-rebuild --jobs 2
```

Use a new, empty output directory. The wrapper checks the pinned Lean compiler,
downloads the exact Mathlib dependencies, compiles every source in the certified
project with warnings treated as errors, audits the complete kernel census, and
checks the public clients. It records source, object, log, dependency, and export
hashes in the output directory. The public entry point is
`import PoissonFormalSupplement`.

The validated environment is Linux x86-64 with Lean 4.35.0-rc3, Mathlib commit
`c55e6e786f49471c72fbddbec5415808896aec1e`, Python 3, and Git. The toolchain and
dependency versions are recorded in the source package. The first dependency
download requires network access. No prebuilt local theorem objects are needed.

The source package's `SOURCE-MANIFEST.json` identifies the original mathematical
files, imported dependencies, new proofs, audit tools, and historical provenance.
The original statement-only challenge template is historical data, outside the
certified project's imports. The kernel audit covers the actual solution proofs.

The finite decimal cells and the independently printed numerical inequalities
are Lean theorems. The optional helper scripts propose rational certificates;
the kernel checks the certificates used by the formal proofs.

## Document sources

The original manuscript sources, both `series_*.tex` style inputs, and the contact
figure are together in `01_manuscript/`. Compile from that directory with XeLaTeX,
running it twice for each language. TeX Live with the usual extra LaTeX packages,
Spanish language support, and Latin Modern fonts supplies the original setup.
The original plotting program is preserved here as `plot_contact.py`.

The revised companions include Markdown, LaTeX, and PDF sources in
`05_formalization/`. Their rendering receipt records the exact generation and
validation steps. Document regeneration can change PDF metadata; the published
PDF hashes identify the frozen release bytes.
