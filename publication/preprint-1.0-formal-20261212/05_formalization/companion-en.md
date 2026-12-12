# Formal companion: Poisson bounds for marked matchings and the optimal retained mass

**Juan Pablo Traverso Gianini**  
**Preprint 1.0 · Manuscript dated December 7, 2026**  
**Formal revision · December 12, 2026**

**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)  
**Manuscript:** [Preprint 1.0](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0)  
**Formal release:** [v1.0-formal-20261212](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212)

## The formal revision

This companion records the Lean proofs supporting the nine numbered statements of the manuscript and the supplementary results described below. The December 12 revision extends the general contact theorem to every $r\ge3$, certifies the precise numerical cells printed for six and eight vertices and the quantitative Newton and residual estimates, and exposes direct statements for the additional results and numerical comparisons in the text.

The manuscript remains Preprint 1.0. Its original PDF and Appendix A document the formal package released on December 7. This companion describes the subsequent formal supplement, with its own source manifest, public interface, and reproducible audit.

## The nine numbered statements

Names in the table belong to `PoissonRoute` unless another namespace is displayed. A statement may use several complementary endpoints; the final column specifies their mathematical role.

| Manuscript statement | Public Lean endpoints | Coverage |
|---|---|---|
| Lemma 2.1 | `PoissonMatching.weighted_clique_bound`; `PoissonMatching.weighted_coefficient_simultaneous_attainment` | The weighted coefficient bound and simultaneous attainment on a largest compatible family. Disjoint edges give the matching formulation. |
| Theorem 2.2 | `perfect_pairing_poisson_iff_no_marked_perfect`; `equipartition_pushforward_uniform` | The exact marked-support criterion and the uniform distribution of perfect matchings. |
| Corollary 2.3 | `odd_exact_rounding_exponential`; `odd_exact_rounding` | A normalized explicit matching law with the prescribed, possibly unequal marginals and the stated exponential inequality for every weight in $[0,1]$. |
| Corollary 2.4 | `equipartition_floor_iff`; `transversal_poisson_rank_iff`; `three_classes_half_iff` | The rank criteria for uniform blocks and transversals, including the floor thresholds. |
| Theorem 3.1 | `general_common_mean_mass_iff`; `general_layer_poisson_iff`; `general_layer_parameters`; `general_common_mean_optimum` | The scalar criterion, the adjacent-layer law, its mass and marginals, and the attained global maximum. |
| Theorem 3.2 | `four_layer_optimal_mass`; `layer_mass_lt_quadratic_bound`; `UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact` | The four-vertex value, the strict quadratic obstruction, and existence, uniqueness, tangency, and transcendence of both contact coordinates for every $r\ge3$. |
| Corollary 3.3 | `common_mean_gain_bounds`; `common_mean_gain_order` | The two finite-rank lower bounds, the explicit upper bound, and order $r^{-1/4}$ for the optimal excess. |
| Theorem 4.1 | `eight_common_mean_optimum_contact`; `eight_threshold_contact_transcendental` | The actual eight-vertex optimum, its unique positive tangent contact, the displayed rational rectangle, and both transcendences. |
| Lemma 5.1 | `perfect_weight_lower_laplace`; `perfect_weight_lower_chernoff`; `perfect_weight_zero_score_bound` | The scale-two lower Laplace bound, the lower Chernoff estimate for $0<q\le1$, and the endpoint $q=0$. |

The formal probability model allows an arbitrary finite sample space. Every law on matchings of a fixed finite graph has finite support, so this represents the full optimization problem. The predicate `GeneralAdmitsMass` uses the actual marginals of the competing law and requires common means only on the perfect tests. The uniform marginals in Theorem 3.1 describe the explicit law that attains the optimum.

## General contact and transcendence

The quantity `UnifiedPSD.GraphEvenClique.theta` is the greatest mass supplied by `general_common_mean_optimum`. Its specification includes $r-1<\theta_r<r$ and maximality over all admissible matching laws.

For every $r\ge3$, the joint endpoint proves that exactly one positive $t_r$ satisfies
\[
H_{r,\theta_r}(t_r)
=\exp\!\left(\frac{\theta_r t_r}{2r-1}\right).
\]
It also proves the derivative equality at that contact and the transcendence over $\mathbb Q$ of both $\theta_r$ and $t_r$.

The proof first obtains a positive contact by compactness, using the strict quadratic bound near zero and exponential domination at large activity. The stationary polynomial has at most two positive roots. Rolle's theorem then excludes two distinct positive contacts. Finally, algebraicity of the activity would make the stationary relation a nonzero quadratic in the mass with algebraic coefficients. This contradicts the mass-transcendence theorem derived from Hermite-Lindemann. The public endpoint takes only the rank and the assumption $r\ge3$.

## Exact numerical cells

The supplementary numerical endpoints belong to `UnifiedPSD.PoissonNumerical`. They identify their scalar thresholds with the original `GraphEvenClique.theta`, so their intervals enclose the optimum of the matching problem.

For six vertices, `actual_k6_printed_precision` gives
\[
\begin{aligned}
2.264506882751159879826397660778600671
&<\theta_3\\
&<2.264506882751159879826397660778600672,
\\[2pt]
0.567078289836022917756530768538
&<t_3\\
&<0.567078289836022917756530768539.
\end{aligned}
\]
The widths are exactly $10^{-36}$ and $10^{-30}$.

For eight vertices, `actual_k8_printed_precision` gives the exact open cells
\[
a_4<\theta_4<a_4+10^{-105},
\qquad
b_4<t_4<b_4+10^{-105},
\]
where $a_4$ and $b_4$ are the rational constants `mass_printed_lo4` and `time_lo4` in `NumericalConstants.lean`. Their integer numerators and denominators are recorded in the source and agree with the cells in the original numerical certificate. The theorem `printed_interval_widths` checks all four widths. The theorem `k8_printed_rounding` certifies the corresponding values rounded to 24 decimal places:
\[
\theta_4\approx3.256263243110708124369221,
\qquad
t_4\approx1.581109654157750614150659.
\]
Its error bounds are strictly smaller than $\tfrac12\,10^{-24}$.

These numerical proofs use rational root isolation and upper and lower Taylor bounds for the exponential. The original Python certificates remain available as an independent exact-arithmetic check.

The endpoints in `UnifiedPSD.PoissonManuscriptInterfaces` also verify the exact four-vertex value and strict comparison (`actual_four_vertex_optimum`), identify the manuscript's radical expression for $q_r$ with the original formal bound (`manuscript_quadratic_bound_identity`), and prove $\theta_r<q_r$ for $r\ge3$. The endpoints `six_and_eight_mass_contact_rounding` and `quadratic_bound_table_rounding`, together with `quadratic_bound_two`, certify every entry of Table 1. Each decimal entry has error strictly smaller than $\tfrac12\,10^{-6}$.

## Checks used in the numerical arguments

The endpoints in this section belong to `UnifiedPSD.PoissonNumericalAuxiliary`.

For the Newton computation, `newton_rectangle_partials` verifies $P_m<-90$ and $P_t>9/10$ on the closed rectangle $[3.256,3.257]\times[1.581,1.582]$. The theorem `newton_branch_spec` verifies the explicit smaller-root formula, its positive discriminant and denominator, and its location in the rectangle. The endpoints `massBranch_hasDerivAt` and `contactBranch_hasDerivAt` give both derivative identities printed in Section 4.1, including the endpoints of the activity interval.

The residual argument uses the manuscript's actual function $F$ and matrix $J$. Each entry of $I-J\,DF$ has absolute value at most $1/25$ throughout the closed contact rectangle. The induced maximum norm is therefore at most $2/25$. The endpoint `printed_jacobian_sup_bound` gives the stated strict supremum bound, and `contact_residual_error_bound` proves
\[
\|x-x_0\|_\infty\le\frac{10}{9}\|JF(x_0)\|_\infty.
\]
The theorem `exists_optimal_contact_residual_certificate` supplies the optimal contact to which this estimate applies.

The degree-20 margins in the proof of Theorem 4.1 are certified by `quartic_printed_lower_margin` and `quartic_printed_upper_margin`. The associated bracket endpoints, signs, containment, and width are checked at the exact dyadic intervals obtained after the original 32 bisections.

For the one-activity envelope in Section 3.2, `cap_envelope_unique_root` proves uniqueness of its equality point on $[24/7,25/7]$. The theorem `cap_root_printed_precision` gives
\[
3.46024006152665915<m<3.46024006152665925,
\]
and the rounding to $3.4602400615266592$. The endpoint `cap_profile_printed_margin` proves the strict margin greater than $4\cdot10^{-7}$ at $m_0=3.460241$, directly with $H_{4,m_0}(25/12)$ and the exact envelope expression. These statements concern the fixed-activity test used to obtain the cap bound.

## Further public results

The supplement also exposes several statements that occur in the prose of the manuscript.

| Mathematical statement | Public Lean endpoint |
|---|---|
| Common perfect-test means are equivalent to a vertex-potential representation | `perfect_weight_constant_iff_vertex_potentials` |
| Averaging perfect tests against any partial matching gives the binomial hit moments | `uniform_test_binomial_moment_partial` |
| The optimal adjacent-layer law retains all $r$ edges with probability $\theta_r-(r-1)$ | `general_layer_retained_all_probability` |
| Independent thinning of a uniform perfect matching has maximum mass $r-1$ | `independent_thinning_sharp_mass` |
| With the common-mean condition and marginal cap removed, the maximum mass is $r$ | `unrestricted_mass_isGreatest` |
| The explicit upper bound, multiplied by $r^{1/4}$, tends to $8/3$ | `rescaled_common_mean_upper_tendsto` |
| The $K_5$ example has covariance $2/75$, transform $1+2t/5+t^2/15$, and nonreal zeros | `k5_positive_covariance_nonreal_hit_example` |
| On $K_8$, a marginal cap of $1/7$ implies mass strictly below $3.460241$ | `eight_capped_mass_residual_tuned` |
| The three-full-deficit and one-residual-deficit test has the stated exact generating expression | `eight_perfect_residual_laplace`; `eight_three_caps_laplace_bound` |
| The nested bisection bounds enclose the optimum, have the stated gap, and converge to it | `eight_common_mean_bisection` |
| A rational mass and positive algebraic stationary point have a nonzero contact gap | `eight_rational_stationary_separation` |
| The lower-tail comparison implies the displayed Gaussian estimate | `perfect_weight_lower_gaussian` |

The unrestricted maximum is proved for arbitrary finite matching laws and attained by a deterministic perfect matching. The $K_5$ endpoint includes the actual uniform odd-graph law, both one-edge marginals, the joint probability, the exact transform, an explicit complex zero, and the assertion that every complex zero has nonzero imaginary part.

The bisection theorem verifies a recursively defined mathematical sequence, including enclosure, the exact interval width, and both limits. The definition uses classical choice of branch. In `UnifiedPSD.PoissonSignPrecision`, `eight_midpoint_finite_sign_decision` closes the finite-precision argument for every actual rational midpoint. It derives the unique stationary root and a finite precision $N$ such that, for every $n\ge N$, any rational enclosures with error at most $2^{-n}$ determine the correct branch. The rational decision is defined in Lean, and rational centers satisfying these error bounds are proved to exist.

Lemma 5.1 is proved by the direct switching argument. The comparison for all real parameters attributed to Roos supplies the bibliographic context in Section 5. The lower-tail estimate transfers to the unthinned odd matching by assigning weight zero to the added vertex's edges.

## Source, public interface, and reproduction

The complete revised source is in the [December 12 formal supplement](https://github.com/jtraverso/poisson-matchings/tree/7ffd3552e3817d5531866b7764c6a5310d344faf/formalization/supplements/poisson-closure-20261212). Its manifest records source hashes and distinguishes the original Poisson modules, the necessary mathematical closure reused from Paper IV, and the new proofs.

The public import is:

```lean
import PoissonFormalSupplement
```

With Lean `4.35.0-rc3` available through `elan` or on `PATH`, run from the repository root:

```sh
python3 \
  formalization/supplements/poisson-closure-20261212/rebuild.py \
  --output-dir /tmp/poisson-closure-build
```

The wrapper checks the compiler, obtains the pinned Mathlib dependencies, and compiles the Lean project’s mathematical sources with warnings treated as errors. It enumerates kernel declarations in the mathematical modules and checks their transitive axioms. An independent client imports the public interface and checks access to the public proofs; another checks the named manuscript endpoints and their types. The accepted axiom set is `{propext, Classical.choice, Quot.sound}`.

The output directory contains `REBUILD-RECEIPT.json`, `MODULE-RECEIPTS.json`, `KERNEL-DECLARATIONS.jsonl`, `NAMED-ENDPOINTS.json`, and `EXPORT-SUMMARY.json`. The records distinguish compilation, kernel audit, and public access, and retain source, object, and log hashes. The component receipts in `evidence/` preserve the earlier strict checks.

The [original v1.0 formalization](https://github.com/jtraverso/poisson-matchings/tree/b36f9d30eed01e28f190079b8a2dd646171d9695/formalization) and its release archive retain their original contents. The new supplement includes the necessary source closure from [Paper IV's frozen source](https://github.com/jtraverso/lovasz-theta/tree/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/lean); these modules carry their provenance in the manifest.

## Attribution

Mathlib is pinned to commit `c55e6e786f49471c72fbddbec5415808896aec1e`. The local Hermite-Lindemann adaptation uses `Complex.transcendental_exp` and preserves attribution to [Mathlib PR #28013, upstream commit `5c8ad56960976888c5b34594e3854b60b45f7f8c`](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c). The author's Baranyai and Edmonds matching-polytope formalizations are related work. The original Certo-Math certificates provide additional exact checks of selected inequalities, with their own recorded scope.
