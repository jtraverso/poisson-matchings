# Representation of the finite models

`Finset` enumerates distinct objects. All probabilities are finite sums of real weights. The project does not require hidden independence or asymptotic convergence hypotheses.

- `Equiv.Perm α` is the group of permutations of a finite type. In the block model a sample is one uniform permutation of `Fin m × Fin q`. The first coordinate determines the block of the sampled partition.
- `Multiset.replicate R 2` as the value of `Equiv.Perm.cycleType` describes exactly R transpositions, with other vertices fixed. For a carrier of size 2R+1, such permutations represent the almost-perfect matchings. `ConjAct` implements relabeling by conjugation. The cardinal of the centralizer is evaluated by `Equiv.Perm.nat_card_centralizer`.
- `Finset.powerset` is the set of all retained subsets of an observed matching. The explicit product `retentionWeight` supplies their conditional probabilities.
- `Nat.descFactorial` gives the number of ordered injections. `Nat.choose` and `Finset.powersetCard` count prescribed blocks and subfamilies of a given size. `Nat.card` and `Fintype.card` are ordinary finite cardinalities on these carriers.
- `Real.exp` is Mathlib's exponential function. Comparing the finite activity transform with its exponential bound quantifies over all real nonnegative activities, rather than a finite list of weights.

The Mathlib source is pinned to `c55e6e786f49471c72fbddbec5415808896aec1e` in `lake-manifest.json`. The section on Bell numbers in Mathlib expressly leaves the interpretation as an actual partition count as a TODO. The block model here uses restricted permutations and fiber counts instead of assuming that interpretation.
