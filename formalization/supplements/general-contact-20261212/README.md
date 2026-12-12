# General Poisson contact supplement · 2026-12-12

This supplement verifies the general positive-contact clauses of Theorem 3.2 of **Poisson bounds for marked matchings and the optimal retained mass**, for every integer rank `r ≥ 3`. At the actual optimal common-test mass, the scalar comparison has exactly one positive contact. The curves are tangent there, and both the optimal mass and the contact activity are transcendental over the rationals.

The public endpoint is:

```lean
import PoissonGeneralContactClosure
#check UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact
```

Its type asserts uniqueness among **all positive contacts**, followed by tangency and transcendence of both coordinates at every positive contact. The mass is `UnifiedPSD.GraphEvenClique.theta`, whose checked specification identifies the greatest admissible mass over arbitrary finite matching laws with their own marginal benchmark and common perfect-test means.

## Immutable foundation

The supplement uses the following public source snapshot of Paper IV:

- Repository: [`jtraverso/lovasz-theta`](https://github.com/jtraverso/lovasz-theta).
- Source commit: [`6b69e4838e5e7d8d45680404d9a174fc4eefe6a1`](https://github.com/jtraverso/lovasz-theta/tree/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source).
- Source prefix: `preprints/PSD-QUADRATIC-IV/05_formalization/source/`.
- Lean: `4.35.0-rc3`, compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
- Mathlib: `c55e6e786f49471c72fbddbec5415808896aec1e`.

[SUPPLEMENT.json](SUPPLEMENT.json) pins the 68 required local source modules, supporting notices, dependency manifest, compiler, and every new Lean source. Reproduction acquires only the required source files from the fixed commit, verifies their SHA-256 values, and builds in a separate output directory. It can also read an existing extraction or verified build of that snapshot. The Paper IV snapshot and the Poisson 1.0 manuscripts, PDFs, and release assets remain unchanged.

## Proof structure

Five mathematical source modules form the supplement. The first is a reusable algebraic lemma; the remaining four establish and combine the contact results.

| Module | Content |
| --- | --- |
| [QuadraticAlgebraicity](activity/QuadraticAlgebraicity.lean) | A root of a quadratic with algebraic coefficients and nonzero leading coefficient is algebraic. |
| [PoissonGeneralActivity](activity/PoissonGeneralActivity.lean) | General transcendence of contact activity; specialization and existence at the actual optimal mass. |
| [GeneralContactUniqueness](uniqueness/GeneralContactUniqueness.lean) | Coefficient signs, Descartes' rule, Rolle's theorem, and uniqueness of positive contact for a feasible top-layer profile. |
| [PoissonGeneralUniqueness](uniqueness/PoissonGeneralUniqueness.lean) | Uniqueness and existence of the positive contact of the actual optimum for every rank at least three. |
| [PoissonGeneralContactClosure](activity/PoissonGeneralContactClosure.lean) | The combined public theorem: unique positive contact, tangency, and transcendence of both coordinates. |

For activity transcendence, write the profile as `H(m,t) = A(t) + m B(t)`. The proof establishes `B(t) > 0` for positive activity. If `t` were algebraic, the profile values and derivatives at masses zero and one would be algebraic. Eliminating the exponential from the value and derivative equations gives a quadratic relation in the mass with nonzero leading coefficient. The quadratic lemma would make the mass algebraic, contradicting the existing general mass-transcendence theorem. The result applies to every positive stationary contact at rank at least two; it does not require an upper bound on the mass.

The uniqueness proof controls the signs of the derivative polynomial. Descartes' rule bounds its positive roots by two. Rolle's theorem supplies a root between zero and the first positive contact, while each positive contact supplies a stationary root. A second positive contact would exceed the root bound. The adapters obtain the required feasibility and mass bounds from the specification of the actual optimum.

## Verification records and scope

The checked source inventory contains **41 public declarations: 37 proofs and 4 definitions**. These are source-declaration counts, including supporting lemmas. Three external clients check the activity, uniqueness, and combined interfaces. The public rebuild additionally generates a client that imports the combined module and checks all 41 declarations together, recording their complete kernel types and transitive axioms.

The archived strict compilations and public clients passed with `-DwarningAsError=true`. The permitted and observed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The development contains no `sorry`, admitted theorem, or added axiom.

- [Activity closure receipt](activity/ACTIVITY-CLOSURE-RECEIPT.json).
- [Uniqueness closure receipt](uniqueness/GENERAL-UNIQUENESS-AUDIT.json).
- [Combined closure receipt](activity/GENERAL-CONTACT-CLOSURE-RECEIPT.json).
- [Complete kernel type of the combined endpoint](activity/JOINT-ENDPOINT.json).
- [Statement and normalization coverage](COVERAGE.md).
- [Reproduction instructions](REPRODUCE.md).

The scope of this supplement is the general contact part of Theorem 3.2. The four-vertex scalar calculation and quadratic mass cap have existing endpoints in source A. Numerical enclosures and the remaining results of the Poisson manuscript have their own verification records.

## Attribution and distribution

Mathematical author: Juan Pablo Traverso Gianini. ChatGPT/Codex assisted with the Lean extension, verification tooling, and this supplement. The author remains responsible for the mathematical statements and presentation. The repository's [licensing terms](../../../LICENSE.md) apply; original Lean and Python code is under Apache License 2.0. Source A's Poisson and Mathlib attributions are preserved by the pinned-source acquisition.

This directory is a scoped formal supplement prepared on a review branch. Version tags, the published v1.0 assets, and DOI metadata are managed separately by the author.

## Completed unified replay

The [self-contained Poisson integration](../poisson-closure-20261212/README.md) bundles the complete required source closure and this component, with a separate PASS aggregate build, exhaustive export audit, and ordinary-import clients. Its README gives the portable reproduction command. The original component receipt above retains its narrower scope.
