# Poisson bounds for marked matchings and the optimal retained mass: Lean formalization

Lean 4 companion to the preprint *Poisson bounds for marked matchings and the optimal retained mass* by Juan Pablo Traverso Gianini (Preprint 1.0, 7 December 2026, DOI [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)). The manuscript is in [`../preprints/POISSON/01_manuscript`](../preprints/POISSON/01_manuscript/). Its Appendix A lists the declarations below.

## Compared statements

[`comparator.json`](comparator.json) compares exactly the 32 declarations of the Appendix A table. [`Challenge.lean`](Challenge.lean) states them. [`Solution.lean`](Solution.lean) imports their proofs from the 84 modules under [`Poisson/`](Poisson/). Each declaration depends only on `propext`, `Classical.choice` and `Quot.sound` ([`verification/appendix-axioms.txt`](verification/appendix-axioms.txt)). Names are in `PoissonRoute` unless another namespace is shown.

| Manuscript statement | Lean declarations |
|---|---|
| Uniform pairing | `equipartition_pushforward_uniform` |
| Lemma 2.1, maximum at fixed total activity | `PoissonMatching.weighted_clique_bound`, `attain_profile` |
| Theorem 2.2 and Corollary 2.3, even and odd matchings | `perfect_pairing_poisson_iff_no_marked_perfect`, `odd_exact_rounding`, `weighted_positive_test` |
| Corollary 2.4, partition models | `equipartition_floor_iff`, `transversal_poisson_rank_iff`, `three_classes_half_iff` |
| Vertex representation of common test means | `perfect_weight_constant_iff_vertex_potentials` |
| Six-vertex optimum | `six_common_mean_mass_iff`, `six_common_mean_optimum_contact`, `six_threshold_contact_precision` |
| Theorem 3.1, general mass criterion | `general_common_mean_mass_iff`, `general_common_mean_optimum` |
| Theorem 3.2, four vertices and the quadratic bound | `four_layer_optimal_mass`, `layer_mass_lt_quadratic_bound` |
| Corollary 3.3, finite-rank bounds and order r^(-1/4) | `common_mean_gain_bounds`, `common_mean_gain_order` |
| Perfect-test averages | `uniform_test_binomial_moment_partial`, `eight_common_test_mean`, `eight_common_mean_ray` |
| Quartic criterion and optimizer on eight vertices | `eight_uniform_mass_criterion`, `eight_layer_poisson_iff`, `eight_common_mean_optimum_contact` |
| Theorem 4.1 and Section 4.1, contact, transcendence and iteration | `eight_threshold_contact_transcendental`, `eight_common_mean_bisection`, `eight_rational_stationary_separation` |
| Section 3.2, unequal means with cap p_e ≤ 1/7 and every perfect test passed at t = 21/10 and t = 25/12 (m < 3.460241) | `eight_capped_mass_residual_tuned` |
| Lemma 5.1, lower comparison | `perfect_weight_lower_laplace`, `perfect_weight_lower_chernoff`, `perfect_weight_zero_score_bound` |

**Scope.** The manuscript proves uniqueness of the positive contact and transcendence for every r ≥ 3 in prose. Lean certifies those two conclusions at r = 3 and r = 4 only. The exact optimum on eight vertices with unequal test means is open. The precise hypotheses of each statement are summarized in [`formalization.yaml`](formalization.yaml).

The development also proves further auxiliary and historical results, recorded in [`LEDGER.md`](LEDGER.md), [`CHECKPOINT.md`](CHECKPOINT.md), [`LEAN_CLOSURE.md`](LEAN_CLOSURE.md), [`FINAL_REVIEW.md`](FINAL_REVIEW.md) and [`OPTIMIZATION.md`](OPTIMIZATION.md). They are not part of the compared statement set. The [dictionary of definitions](MATHLIB_DEFINITIONS.md) explains the permutation, subset and finite-probability models.

## Reproduction

Lean 4.35.0-rc3 and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` are pinned in `lean-toolchain` and `lake-manifest.json`. Run `lake build`, then `lake env lean AppendixAudit.lean.txt` for the axioms of the 32 compared declarations, and `lake env lean Audit.lean.txt` for the wider historical audit. The two audit drivers are stored with the `.lean.txt` extension so that they are not build targets. `scripts/verify-comparator.sh` compares Challenge and Solution. See [`REPRODUCE.md`](REPRODUCE.md) for the exact rational checks. The files in `verification/` are the records of the Preprint 1.0 audit.

The optional arithmetic replay uses Certo-Math 0.40.0. Run `python3 certificates/certo/replay.py` with the pinned `certo` executable on PATH. Lean proves the bounds independently.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)). The adapted Lindemann–Weierstrass files `Poisson/LindemannBasic.lean`, `Poisson/LindemannAlgebraic.lean` and `Poisson/LindemannCompat.lean` keep their Mathlib copyright notices (Yuyang Zhao and Mathlib contributors, Apache 2.0).
