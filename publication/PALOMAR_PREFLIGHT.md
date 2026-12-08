# Poisson I — Palomar preflight

Candidate branch only; no changes to v1.0 or the public manuscript. The current official repository is private, so actual registry intake remains blocked until the owner makes it public. Palomar also requires submitter authentication (browser GitHub sign-in or documented tag-and-gist protocol).

- The four local statement modules are inlined verbatim into the Challenge; its imports are Mathlib-only. Static size: 975 lines, below the 1,000-line cap. 
- Comparator retains the historical 89 targets and adds four Appendix declarations: precision at K6, general optimum, finite-rank gain bounds, and asymptotic order. All four were previously covered by the Appendix axiom audit; the expanded 93-target Comparator must be replayed from this candidate.
- Four other Appendix auxiliary declarations are not selected by the 93-target Comparator: weighted_clique_bound, attain_profile, uniform_test_binomial_moment_partial, eight_layer_poisson_iff. Their historical Appendix audit is retained, not claimed as fresh Comparator evidence.
- Solution proof modules unchanged. Three updated source manifest entries are regenerated. Historical comparison logs concern the original contract and are not fresh evidence for this candidate.
- Root LICENSE mirrors the original Apache-2.0 formalization license; LICENSE.md separately records CC BY 4.0 for the manuscripts.
- Submission: repository jtraverso/poisson-matchings; project directory formalization; config formalization/comparator.json; metadata formalization/formalization.yaml; commit must be the full reviewed SHA and repository public.
- Do not claim registration until Palomar actually verifies, reviews and publishes an entry.

## First standalone comparison and repair

Run [47952838231](https://github.com/jtraverso/poisson-matchings/actions/runs/47952838231) passed the static gate, build (including the independent Challenge) and Appendix axiom comparison. Comparator rejected `PoissonRoute.sixStationary` at structural constant comparison. This is not a proof failure, but it is a registration gate failure. The source bodies were textually identical. The working hypothesis is elaboration of numeral/typeclass proof terms in different module contexts; the precise term-level difference has not yet been confirmed. The next candidate uses explicit Nat-to-Real casts and natural exponents in this definition on both sides, leaves the mathematical expression and all theorem types unchanged, and adds side-by-side pretty-print diagnostics for the inlined definitions. The frozen v1.0 tag is not changed. All 93 targets remain selected. Status: new replay required.
