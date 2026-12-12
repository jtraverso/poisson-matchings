# Printed numerical precision supplement · 2026-12-12

This directory preserves the checked sources and receipts for the printed six- and eight-vertex Poisson contact enclosures. The endpoints `UnifiedPSD.PoissonNumerical.actual_k6_printed_precision` and `UnifiedPSD.PoissonNumerical.actual_k8_printed_precision` are attached to the actual optimum `GraphEvenClique.theta`.

The recorded strict Lean run passed all five new mathematical modules, seven required original Poisson modules, and an external client for 51 public declarations (23 proofs and 28 definitions). The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The exact endpoint integers, interval widths, rounding claim, source hashes, and compilation records are in [NUMERICAL-LEAN-AUDIT.json](NUMERICAL-LEAN-AUDIT.json).

The six-vertex mass and activity intervals have widths 10^-36 and 10^-30. Both eight-vertex intervals have width 10^-105. The audit also checks the printed 24-place rounding on eight vertices. Rational data proposed by Python are checked independently by Lean. The Newton and Jacobian residual routes have separate scope and are not certified by this numerical-enclosure receipt.

The sources are fixed to Poisson v1.0 commit `b36f9d30eed01e28f190079b8a2dd646171d9695` and Paper IV source A `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1`. `vendor/` preserves the exact original Poisson files used by this run. The original compiler commands and environment paths are retained in the receipts and scripts. The completed [self-contained integration](../poisson-closure-20261212/README.md) provides the portable replay and a separate PASS aggregate receipt.

The [general-contact supplement](../general-contact-20261212/README.md) contains the independent proofs of general uniqueness and activity transcendence. These scoped supplements do not assert formal coverage of every statement in the Poisson manuscript. The manuscript and published release assets remain unchanged.

The repository's [licensing terms](../../../LICENSE.md) apply. Original source attribution, including the adapted Mathlib Lindemann development, is preserved.
