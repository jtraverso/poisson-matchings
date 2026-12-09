# Reproducing the formal and arithmetic results

This is the companion to *Poisson bounds for marked matchings and the optimal retained mass*, Preprint 1.0. Unzip the archive into an empty directory and run the commands below from that directory. The Lean sources, arithmetic verifiers, and recorded outputs are included. Installing the pinned Lean toolchain and Mathlib requires access to their public distributions, or a preexisting local installation.

## Lean

With Elan and the Lean toolchain specified in `lean-toolchain`, run

```sh
lake exe cache get
lake build
lake env lean AppendixAudit.lean.txt > appendix-local.txt
diff -u verification/appendix-axioms.txt appendix-local.txt
```

The complete Mathlib revision is `c55e6e786f49471c72fbddbec5415808896aec1e`. The compiler is Lean 4.35.0-rc3. Each line of the appendix audit gives a declaration name and its full dependency list. Running `lake env lean Audit.lean.txt` reproduces `verification/axioms.txt` for 140 declarations, including all 28 public theorems in the eight asymptotic modules. The holes in `Challenge.lean` belong to the statement-only registry template. `Solution.lean` imports the implementations for those targets. See `verification/comparator.txt` for the scope of the recorded independent replays. The supplementary asymptotic modules are audited in the appendix.

The local proof of Hermite–Lindemann can be compared directly with Mathlib pull request 28013 at commit `5c8ad56960976888c5b34594e3854b60b45f7f8c`. The file headers record attribution and how the compatibility lemmas were selected. [Upstream Basic.lean](https://github.com/leanprover-community/mathlib4/blob/5c8ad56960976888c5b34594e3854b60b45f7f8c/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean) · [Upstream AlgebraicPart.lean](https://github.com/leanprover-community/mathlib4/blob/5c8ad56960976888c5b34594e3854b60b45f7f8c/Mathlib/NumberTheory/Transcendental/Lindemann/AlgebraicPart.lean) · [Local basic proof](Poisson/LindemannBasic.lean) · [Local algebraic proof](Poisson/LindemannAlgebraic.lean) · [Compatibility lemmas](Poisson/LindemannCompat.lean)

## Exact arithmetic

The following checks run with the Python standard library.

```sh
python3 supplements/k6/verify.py
python3 supplements/common-mean/bisect.py --steps 8
python3 supplements/common-mean/verify.py
python3 scripts/check_sealed.py
python3 supplements/capped/verify.py
```

The last command enumerates the 105 perfect tests on eight vertices and checks the strict margin for the one-activity proof using fractions. The six-vertex enclosure and the eight-vertex Newton residual certificate have independent scripts. To verify the source inventory from the root of the extracted archive, run `sha256sum -c verification/sources.sha256`.

The independent linear-inequality replay uses Certo-Math 0.40.0. With its `certo` executable on your path, run `python3 certificates/certo/replay.py`. Each certificate gives rational multipliers for the input inequalities. The Lean proofs can be checked separately.

## Extracting the supplement from the PDF

In a PDF reader with an attachments panel, save `poisson-matchings-proof.zip`. With Poppler, `pdfdetach -savefile poisson-matchings-proof.zip poisson-matchings.pdf` extracts the same file. The separate companion ZIP has identical contents.
