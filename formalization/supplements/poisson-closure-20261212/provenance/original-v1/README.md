# Sharp Poisson bounds for marked matchings and set partitions

[Preprint 1.0, December 7, 2026 (PDF)](manuscript/poisson-matchings.pdf) · [Review in Markdown](manuscript/poisson-matchings.md) · [LaTeX source and build instructions](manuscript/README.md)

The [proof reproduction guide](REPRODUCE.md) accompanies the PDF and standalone source archive. The manuscript proves that the optimal full-retention probability on $K_{2r}$ is of order $r^{-1/4}$.

On eight vertices the [common-mean maximum](Poisson/NoteTheorems.lean) holds for all finite laws with their own edge marginals, even without an individual marginal cap. Its explicit optimizer has marginal θ/28 on each edge. The [transcendence proof](Poisson/ContactTranscendence.lean) establishes that the mass and its unique positive contact activity are both transcendental. The [rational bisection](Poisson/NoteBisection.lean) converges to that mass with interval width 10⁻¹²·2⁻ⁿ after n steps.


Private formalization candidate. The original [mathematical ledger](LEDGER.md) fixes the claims and the [verification checkpoint](CHECKPOINT.md) records their status. The [Lean closure](LEAN_CLOSURE.md) gives the certified intervals. On eight vertices, the optimum with capped, possibly unequal marginals belongs to [3.256263243110, 3.460241). When all perfect tests have equal mean, the optimum belongs to [3.256263243110, 3.256263243111). Each decimal endpoint is an exact rational. The [earlier review](FINAL_REVIEW.md) records the preceding constants. The [previous optimization ledger](OPTIMIZATION.md) gives the exact minimax profile, improved hypotheses, and certified upper and lower bounds for retained mass on eight vertices.

For a weighted uniform perfect matching, the package verifies a lower Chernoff tail at the scale of the mean via a two-edge switch. Zero weights at a distinguished vertex specialize it to the dummy law. The sharp common-mean threshold on eight vertices has a unique positive contact with the exponential. [Lower tail](Poisson/PairSwitch.lean) · [Endpoint and Gaussian bound](Poisson/LowerEndpoint.lean) · [Unique contact](Poisson/Contact.lean)

A marked family H has rank s equal to the maximum cardinality of a disjoint subfamily. For a uniformly sampled family M, the positive transform is the expectation of the product of 1+a over the selected marked objects. Each activity a is an arbitrary nonnegative real. Poisson domination with edge marginal p means that this expectation is at most exp(p times the total activity), for every such assignment.

| Compared declaration in PoissonRoute | Mathematical meaning |
|---|---|
| equipartition_pushforward_uniform | The random permutation construction assigns reciprocal partition-count probability to each unordered partition. |
| equipartition_floor_iff | On qm vertices partitioned uniformly into m unordered q-blocks, all positive transforms satisfy the Poisson bound exactly when the rank is at most floor(B₀/(B₀−B₁)), where Bᵢ counts possible partners of a distinguished vertex after i disjoint blocks have been prescribed. Both q and m are at least two. |
| transversal_poisson_rank_iff | For one anchor part and d parts independently permuted, the exact condition is (s−1)n^d ≤ s(n−1)^d. The law is a product of uniform permutations. |
| three_classes_half_iff | With three vertex parts of equal size n≥2, the precise threshold is floor(n/2). |
| odd_exact_rounding | Deleting a dummy vertex in a uniform perfect matching and retaining marked edges independently realizes each prescribed cap z≤1/(2m−1). The same law is nonnegative, normalized, reaches total mass Σz and obeys the positive Poisson bound. |
| uniformEight_attains | The uniform perfect matching on eight vertices reaches all marginal caps 1/7 and has expected size four. |
| k8_optimal_obstruction | Every law on partial matchings of eight vertices reaching size four under those caps has a fixed perfect matching whose positive transform violates Poisson domination. |
| cyclicRoundPerm_fiber_card | Conjugating a fixed round yields 2^R R! permutations per almost-perfect matching of order 2R+1. |
| perfect_pairing_poisson_iff_no_marked_perfect | In even order at least four the bound holds on a marked support exactly when it contains no perfect matching. |
| k8_partial_iff_matching | The eight-vertex carrier contains all simple partial matchings. |
| k8_average_factorial_excess | With exact uniform marginals, averaging the second factorial moment minus its Poisson benchmark over the 105 perfect test matchings gives 4/245. |
| transform_equality_iff_balanced | Equality in the finite-law envelope is equivalent to a complete multipartite positive support with equal part masses, under the stated nondegeneracy conditions. |
| joint_exponential_test and weighted_positive_test | The positive activity inequality gives the joint exponential bound and its scalar form for arbitrary weights in the unit interval. |
| pairwiseIncident_iff_starOrTriangle | Pairwise intersecting families of simple edges are precisely empty families, stars and the three edges of a triangle. |

The finite counting and extremal arguments are implemented inside the package. The mathematical context and prior results are credited in the ledger and formalization.yaml. The [dictionary of definitions](MATHLIB_DEFINITIONS.md) explains the permutation, subset and finite-probability models.

Lean and Mathlib are pinned in lean-toolchain and lake-manifest.json. To reproduce the checks locally, run `lake build`, `lake env lean Audit.lean`, and `scripts/verify-comparator.sh` with the pinned toolchain on PATH. The script compares the independently elaborated Challenge and Solution, then checks the solution with the bundled Lean, NanoDa and con-ron kernels. Challenge.lean contains the statement placeholders expected by the registry. Mathematical authorship and the use of AI assistance are recorded in formalization.yaml.

The optional arithmetic replay uses Certo-Math 0.40.0. Run `python3 certificates/certo/replay.py` with the pinned `certo` executable on PATH. It regenerates eight certificates covering the profile secant, the three-class threshold, the maximum-mass obstruction, the quantitative deficit margin, the edgewise chord bound, both branches of the two-secant bound on eight vertices and the residual margin at activity 25/12, and checks each against the stored certificate. The full probabilistic statements are checked by Lean.
