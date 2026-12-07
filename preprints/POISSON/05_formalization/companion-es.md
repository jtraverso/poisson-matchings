# Complemento formal: cotas de Poisson para emparejamientos marcados

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 7, 2026**

DOI: [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502). El DOI permanece reservado hasta activar el depósito en Zenodo.

## Alcance y verificación

Este complemento identifica los resultados con demostración en Lean y los distingue de los que solo cuentan con demostración escrita. En particular, la unicidad y trascendencia del contacto positivo se prueban en el texto para todo $r\ge3$, mientras que esas dos conclusiones están certificadas en Lean específicamente para $r=3,4$. La formalización fijada no introduce teoremas externos como axiomas. Cada declaración enumerada utiliza `A = [propext, Classical.choice, Quot.sound]`.

| Componente matemático | Declaraciones Lean | Axiomas |
|---|---|---|
| Emparejamiento uniforme | `equipartition_pushforward_uniform` | A |
| Máximo con actividad total fija | `PoissonMatching.weighted_clique_bound`, `attain_profile` | A |
| Emparejamientos pares e impares | `perfect_pairing_poisson_iff_no_marked_perfect`, `odd_exact_rounding`, `weighted_positive_test` | A |
| Modelos de particiones | `equipartition_floor_iff`, `transversal_poisson_rank_iff`, `three_classes_half_iff` | A |
| Representación mediante potenciales de vértices | `perfect_weight_constant_iff_vertex_potentials` | A |
| Óptimo en seis vértices | `six_common_mean_mass_iff`, `six_common_mean_optimum_contact`, `six_threshold_contact_precision` | A |
| Criterio de masa general | `general_common_mean_mass_iff`, `general_common_mean_optimum` | A |
| Caso de cuatro vértices y cota cuadrática general | `four_layer_optimal_mass`, `layer_mass_lt_quadratic_bound` | A |
| Cotas finitas y orden asintótico | `common_mean_gain_bounds`, `common_mean_gain_order` | A |
| Promedios de pruebas perfectas | `uniform_test_binomial_moment_partial`, `eight_common_test_mean`, `eight_common_mean_ray` | A |
| Criterio cuártico y optimizador | `eight_uniform_mass_criterion`, `eight_layer_poisson_iff`, `eight_common_mean_optimum_contact` | A |
| Contacto, trascendencia e iteración | `eight_threshold_contact_transcendental`, `eight_common_mean_bisection`, `eight_rational_stationary_separation` | A |
| Medias desiguales con cota marginal | `eight_capped_mass_residual_tuned` | A |
| Comparación de cola inferior | `perfect_weight_lower_laplace`, `perfect_weight_lower_chernoff`, `perfect_weight_zero_score_bound` | A |

## Reproducción

El proyecto Lean con versiones fijadas está en [formalization/](https://github.com/jtraverso/poisson-matchings/tree/v1.0/formalization) y también se distribuye como archivo adicional `poisson-matchings-proof.zip`. Desde su raíz se ejecutan `lake exe cache get`, `lake build`, `lake env lean AppendixAudit.lean` y `lake env lean Audit.lean`. El registro original está en `formalization/verification/appendix-axioms.txt` y se incluye una copia junto a este complemento. GitHub Actions ejecuta la compilación y las comprobaciones racionales independientes. Los replays históricos de NanoDa y con-ron están documentados por separado y no se presentan como ejecuciones nuevas.

## Atribución y trabajos relacionados

La adaptación de Hermite–Lindemann procede del PR #28013 de Mathlib, commit upstream `5c8ad5696097`, con lemas de compatibilidad para Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` y Lean `4.35.0-rc3`. Las formalizaciones del autor sobre Baranyai y el politopo de emparejamientos de Edmonds son trabajos relacionados, no importaciones ni dependencias de prueba. Ocho certificados de Certo-Math 0.40.0 constituyen una comprobación aritmética exacta adicional.
