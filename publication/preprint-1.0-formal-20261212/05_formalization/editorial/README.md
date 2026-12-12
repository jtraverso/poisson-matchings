# Poisson formal companion, December 12 revision

The manuscript remains Preprint 1.0. This directory contains the updated English
and Spanish formal companions. It does not modify the original manuscript PDFs.

The public mathematical statements, exact numerical cells and quantitative
auxiliary arguments are mapped in both companions. The source link uses one
technical placeholder per language until the final immutable supplement commit
is available. Aggregate declaration counts are kept in the formal audit.

## Final build

1. Run `python3 scripts/finalize_source_links.py FULL_COMMIT_SHA` once, after
   the complete supplement has been frozen. This updates both Markdown sources
   and `release-links.json`.
2. Run `python3 scripts/render_companions.py`. Pandoc and a complete XeLaTeX
   installation, or Tectonic, are required. The build verifies mathematical
   expression preservation and records source, TeX, PDF and log hashes.
3. Run `python3 scripts/render_visual_review.py`. Inspect every rendered page,
   or establish raster identity with the already inspected preview baseline
   when the sole change is an invisible link target.
4. Record the final visual decision in `validation/PDF-VISUAL-QA.json` and
   reconcile the source commit and formal gate in `EDITORIAL-STATUS.json`.

Final artifacts belong in `output/pdf/` and `output/tex/`. The Markdown files,
layout, scripts, configuration and validation records accompany them. Temporary
TeX caches in `tmp/` are not release artifacts. A `--preview` render is explicitly
identified as such and is not a final publication receipt.

The DOI is displayed as a neutral identifier. The release workflow records its
activation state separately; the companion does not assert an operational
publication state.
