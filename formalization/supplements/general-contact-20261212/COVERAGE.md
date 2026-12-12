# Statement and normalization coverage

## Target

The target is the general-contact part of Theorem 3.2 in the [Poisson Preprint 1.0 manuscript](https://github.com/jtraverso/poisson-matchings/blob/b36f9d30eed01e28f190079b8a2dd646171d9695/preprints/POISSON/01_manuscript/poisson-matchings-en.md). For every integer `r ≥ 3`, the actual optimal scalar profile has one and only one positive contact with its exponential benchmark. The contact is stationary, and both its mass and activity are transcendental over the rationals.

The combined kernel type is recorded in [activity/JOINT-ENDPOINT.json](activity/JOINT-ENDPOINT.json). Its first conjunct is `∃! t, 0 < t ∧ contact t`. Its second conjunct quantifies over every positive contact and supplies `HasDerivAt`, `Transcendental ℚ θ`, and `Transcendental ℚ t`.

## Normalization dictionary

| Manuscript | Lean representation |
| --- | --- |
| Integer rank `r`, complete graph on `2r` vertices | Natural parameter `s` or `r`; pair blocks `Block r 2` |
| Actual mass `m = E[card M]` | Mass in `PoissonRoute.GeneralAdmitsMass r m` |
| Arbitrary matching law with common perfect-test means | The unrestricted finite sample space, matching samples, actual marginal benchmark, and common-test clause of `GeneralAdmitsMass` |
| `B = 2r−1` | Real denominator `2 * r - 1` |
| Activity `t` on each edge of a perfect test | Argument `t` of `PoissonRoute.generalLayerRay r m t` |
| Optimal mass `θ_r` | `UnifiedPSD.GraphEvenClique.theta r hr` |
| Deletion parameter `d = r−m` | Argument `((r : ℝ) - m)` of `PoissonRoute.layerProfile` |

The manuscript's polynomial is

\[
H_{r,m}(t)=\sum_{j=0}^r
\frac{d\binom{r-1}{j}+(1-d)\binom rj}{D_j}\,t^j,
\qquad D_j=\prod_{i=0}^{j-1}(2r-1-2i).
\]

The numerator equals `choose(r,j) * (1 − j*d/r)`, the numerator used by `generalLayerRay`. For `0 ≤ j ≤ r`, its product of `blockProfile 2 r i` equals `D_j`. The compiled endpoint `generalLayerRay_eq_layerProfile` identifies this retained-mass polynomial with the factorial-moment profile used by the uniqueness proof. The activity is unchanged; there is no total-activity rescaling.

`GraphEvenClique.theta_spec` places the selected mass in `(r−1,r)` and identifies it as the greatest admissible mass. `general_common_mean_mass_iff` supplies scalar feasibility. These facts discharge the mass interval and feasibility hypotheses of the general uniqueness theorem.

## Clause-to-endpoint map

| Clause | Checked endpoint | Source |
| --- | --- | --- |
| Actual optimal common-test mass | `PoissonRoute.general_common_mean_optimum`; `UnifiedPSD.GraphEvenClique.theta_spec` | Source A |
| Scalar criterion at that mass | `PoissonRoute.general_common_mean_mass_iff` | Source A |
| Positive stationary contact exists for every rank at least three | `UnifiedPSD.GeneralMassContact.exists_stationary_contact` | Source A |
| Optimal mass is transcendental | `UnifiedPSD.GeneralMassContact.theta_transcendental` | Source A |
| Positive stationary contact activity is transcendental | `UnifiedPSD.GeneralActivityContact.activity_transcendental_of_contact` | This supplement |
| Both coordinates are transcendental | `UnifiedPSD.GeneralActivityContact.contact_coordinates_transcendental` | This supplement |
| Positive contact at the actual optimum is unique | `UnifiedPSD.GeneralContactUniqueness.theta_positive_contact_unique` | This supplement |
| Existence and uniqueness at the actual optimum | `UnifiedPSD.GeneralContactUniqueness.existsUniqueTheta` | This supplement |
| Unique positive contact, tangency, both coordinates transcendental, for every rank at least three | `UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact` | This supplement |

The activity theorem proves the stronger conditional statement for any rank at least two, positive mass, and positive activity satisfying the value and derivative equations. The combined optimum theorem assumes only the natural rank and `3 ≤ r`.

## Adjacent clauses and records

Source A also contains `PoissonRoute.four_layer_optimal_mass`, the exact four-vertex scalar criterion with strict inequality at positive activity, and `PoissonRoute.general_pass_lt_quadratic_bound`, the general strict quadratic mass cap. Their endpoints are part of the foundation's public export. The present extension introduces the two previously missing general contact arguments and their combined interface.

The numerical contact enclosures, finite-rank calculations, asymptotic bounds, and other manuscript theorems are outside this supplement's declared verification scope. The supplement makes no change to their statements or existing certification records.

The 41 new public source declarations are exhaustively listed in `SUPPLEMENT.json`. The activity and uniqueness source inventories contain 12 and 28 declarations respectively; the combined endpoint adds one. The fresh public rebuild checks all 41 names through one import of `PoissonGeneralContactClosure` and records complete kernel types and axiom sets.
