# Formal companion: Poisson bounds for marked matchings

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 7, 2026**

DOI: [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502). The DOI is reserved until the Zenodo deposit is activated.

## Scope and verification

This companion identifies the mathematical claims with Lean proofs and distinguishes them from statements proved only in the manuscript. In particular, the positive-contact uniqueness and transcendence arguments apply to every $r\ge3$ in the written proof, whereas their Lean versions are certified specifically for $r=3,4$. The pinned formalization does not assume external theorems as new axioms. Every declaration listed below has the axiom set `A = [propext, Classical.choice, Quot.sound]`.

| Mathematical component | Lean declarations | Axioms |
|---|---|---|
| Uniform pairing | `equipartition_pushforward_uniform` | A |
| Maximum at fixed total activity | `PoissonMatching.weighted_clique_bound`, `attain_profile` | A |
| Even and odd matchings | `perfect_pairing_poisson_iff_no_marked_perfect`, `odd_exact_rounding`, `weighted_positive_test` | A |
| Partition models | `equipartition_floor_iff`, `transversal_poisson_rank_iff`, `three_classes_half_iff` | A |
| Vertex representation | `perfect_weight_constant_iff_vertex_potentials` | A |
| Six-vertex optimum | `six_common_mean_mass_iff`, `six_common_mean_optimum_contact`, `six_threshold_contact_precision` | A |
| General mass criterion | `general_common_mean_mass_iff`, `general_common_mean_optimum` | A |
| Four-vertex test and general quadratic bound | `four_layer_optimal_mass`, `layer_mass_lt_quadratic_bound` | A |
| Finite-rank bounds and asymptotic order | `common_mean_gain_bounds`, `common_mean_gain_order` | A |
| Perfect-test averages | `uniform_test_binomial_moment_partial`, `eight_common_test_mean`, `eight_common_mean_ray` | A |
| Quartic criterion and optimizer | `eight_uniform_mass_criterion`, `eight_layer_poisson_iff`, `eight_common_mean_optimum_contact` | A |
| Contact, transcendence, iteration | `eight_threshold_contact_transcendental`, `eight_common_mean_bisection`, `eight_rational_stationary_separation` | A |
| Unequal means with a cap | `eight_capped_mass_residual_tuned` | A |
| Lower comparison | `perfect_weight_lower_laplace`, `perfect_weight_lower_chernoff`, `perfect_weight_zero_score_bound` | A |

## Reproducibility

The pinned Lean project is at [formalization/](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization) and is also distributed as the release asset `poisson-matchings-proof.zip`. From its root run `lake exe cache get`, `lake build`, `lake env lean AppendixAudit.lean`, and `lake env lean Audit.lean`. The original record is at `formalization/verification/appendix-axioms.txt`; a copy is alongside this companion. GitHub Actions runs the build and independent rational checks. Historical NanoDa and con-ron replays are documented separately and are not represented as fresh executions.

## Attribution and related work

The adaptation of Hermite–Lindemann comes from Mathlib PR #28013 at upstream commit `5c8ad5696097`, with compatible lemmas for pinned Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` and Lean `4.35.0-rc3`. The author's Baranyai theorem and Edmonds matching-polytope formalizations are related work, not imports or proof dependencies. Eight Certo-Math 0.40.0 certificates are an independent exact-arithmetic check of selected inequalities.
