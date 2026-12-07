# Reproducibility · Preprint 1.0

The full mathematical proof sources are in [formalization/](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization). The `poisson-matchings-proof.zip` asset contains that project's files at its root, preserving `Poisson/`, `Specification/`, `certificates/`, `scripts/`, `supplements/`, the pinned `lake-manifest.json` and `lean-toolchain`, and recorded audit outputs.

To reproduce the Lean proof from an extracted `poisson-matchings-proof.zip`:

```sh
lake exe cache get
lake build
lake env lean AppendixAudit.lean > appendix-local.txt
diff -u verification/appendix-axioms.txt appendix-local.txt
lake env lean Audit.lean > all-axioms-local.txt
diff -u verification/axioms.txt all-axioms-local.txt
sha256sum -c verification/sources.sha256
```

The exact-rational and finite enumerations are available at these **real paths inside the proof archive**:

```sh
python3 supplements/k6/verify.py
python3 supplements/common-mean/bisect.py --steps 8
python3 supplements/common-mean/verify.py
python3 scripts/check_sealed.py
python3 supplements/capped/verify.py
python3 certificates/certo/replay.py  # requires Certo-Math 0.40.0
```

To typeset from `preprints/POISSON/01_manuscript/`, place the matching `series_en.tex` or `series_es.tex` from this directory on the TeX input path and compile twice with XeLaTeX. The PDF figure is `contact.pdf`; the Markdown rendering uses `contact.png`. Both copies of these figures have identical Git blob hashes.

The CI workflow builds the exact pinned Lean project, replays the rational checks and packages the proof ZIP. The official release package provides the manuscripts and companions in PDF, Markdown and LaTeX. The DOI is reserved until Zenodo activation.
