# Supplemental manuscript endpoints

These modules expose four elementary claims of *Poisson bounds for marked
matchings and the optimal retained mass* as public Lean theorems. The original
Poisson tag is `b36f9d30eed01e28f190079b8a2dd646171d9695`. Shared Poisson
modules were checked byte for byte against that tag. The compiler and
Mathlib are the pinned versions recorded in the final audit.

| Manuscript claim | Public endpoint | File |
|---|---|---|
| Corollary 2.3 with heterogeneous prescribed marginals | `PoissonRoute.odd_exact_rounding_exponential` | `OddHeterogeneous.lean` |
| Maximum mass without common means or a marginal cap | `PoissonRoute.unrestricted_mass_isGreatest` | `UnrestrictedMass.lean` |
| Limit of the rescaled explicit upper bound | `PoissonRoute.rescaled_common_mean_upper_tendsto` | `RescaledUpperLimit.lean` |
| The K5 covariance and nonreal-root example | `PoissonRoute.k5_positive_covariance_nonreal_hit_example` | `K5Example.lean` |

## Mathematical scope

The heterogeneous rounding endpoint retains the explicit law, nonnegative
weights, normalization, exact marginal identities and expected cardinality.
It proves the exponential inequality for every edge weight in `[0,1]`
and every nonnegative exponential parameter, with heterogeneous mean
`sum z_e v_e`, by the original product comparison and the convex chord bound.

`UnrestrictedAdmitsMass` is the original finite-law formulation with the
common-perfect-test-mean condition removed. The comparison uses the actual
marginals of each competing law. A deterministic perfect matching attains
rank, and the matching cardinality bound proves global optimality. The
statement covers every natural rank, including the manuscript's `r >= 2`.

The limit endpoint is a `Filter.Tendsto` statement along natural ranks. The
fourth root is written as `sqrt (sqrt r)`. Its limit is exactly `8/3`.
The unknown limit of the rescaled optimal excess is a separate question.

The K5 endpoint uses a uniform pairing on six labeled vertices with one
dummy vertex removed. The observed set contains every edge avoiding that
vertex. For two concrete disjoint observed edges it proves both marginals,
joint probability, covariance `2/75`, the exact hit polynomial, discriminant
`-8/75`, positivity on the real line, an explicit complex zero, and that
every complex zero has nonzero imaginary part. It also proves the Poisson
comparison on the complete observed odd graph.

## Exports and audit

`PoissonAuxiliary.lean` is the aggregate public import. Its external client
`AuxiliaryPublicClient.lean` checks every named source declaration and runs
the transitive axiom audit. `PUBLIC-DECLARATIONS.json` lists 17 declarations:
13 theorems and 4 definitions, including all helpers.

Compilation treats warnings as errors. `finalize_audit.py` compares current
source, objects and logs with the successful receipts, and checks that the
client's names, declaration kinds, defining modules and transitive axioms
match the export list. Its result is `AUXILIARY-LEAN-AUDIT.json`. Historical
failed attempts remain in `logs/`; only successful current-source receipts
enter the final gate.

## Reproduction

The local driver uses the restored pinned compiler and immutable base
objects. Its search path can also see the numerical supplement's copy of
the Poisson namespace; the direct Poisson imports here are unchanged
original modules. It writes only this folder's build and log directories.

```text
python compile.py OddHeterogeneous
python compile.py UnrestrictedMass
python compile.py RescaledUpperLimit
python compile.py K5Example
python compile.py PoissonAuxiliary
python compile.py AuxiliaryPublicClient
python finalize_audit.py
```

For the standalone Poisson project, place the four source modules and
`PoissonAuxiliary` on the pinned project's module search path. The mathematical
imports are `Poisson.Odd`, `Poisson.UniformPartition` and Mathlib. The audit
client additionally uses `PaperIVEndpointAuditTools`, which contributes no
mathematical theorem or axiom. Each source module uses Lean's public module
interface and exposes its named declarations explicitly.

## Completed unified replay

The [self-contained Poisson integration](../poisson-closure-20261212/README.md) bundles the complete required source closure and this component, with a separate PASS aggregate build, exhaustive export audit, and ordinary-import clients. Its README gives the portable reproduction command. The original component receipt above retains its narrower scope.
