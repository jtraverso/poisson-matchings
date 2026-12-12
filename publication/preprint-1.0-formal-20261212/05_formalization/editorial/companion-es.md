# Companion formal: cotas de Poisson para emparejamientos marcados y masa retenida óptima

**Juan Pablo Traverso Gianini**  
**Preprint 1.0 · Manuscrito del 7 de diciembre de 2026**  
**Revisión formal · 12 de diciembre de 2026**

**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)  
**Manuscrito:** [Preprint 1.0](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0)  
**Liberación formal:** [v1.0-formal-20261212](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212)

## La revisión formal

Este companion identifica las pruebas en Lean que respaldan los nueve enunciados numerados del manuscrito y los resultados adicionales descritos más abajo. La revisión del 12 de diciembre extiende el teorema general de contacto a todo $r\ge3$, certifica las celdas numéricas precisas impresas para seis y ocho vértices y las estimaciones cuantitativas de Newton y del residual, y expone enunciados directos para los resultados adicionales y las comparaciones numéricas del texto.

El manuscrito conserva la versión Preprint 1.0. Su PDF original y el Apéndice A describen el paquete formal del 7 de diciembre. Este companion documenta el suplemento formal posterior, con su propio manifiesto de fuentes, interfaz pública y auditoría reproducible.

## Los nueve enunciados numerados

Los nombres de la tabla pertenecen a `PoissonRoute` salvo cuando se indica otro espacio de nombres. Un enunciado puede utilizar varios endpoints complementarios; la última columna precisa la función matemática de cada grupo.

| Enunciado del manuscrito | Endpoints públicos de Lean | Alcance |
|---|---|---|
| Lema 2.1 | `PoissonMatching.weighted_clique_bound`; `PoissonMatching.weighted_coefficient_simultaneous_attainment` | La cota para los coeficientes ponderados y su igualdad simultánea sobre una familia compatible máxima. Las aristas disjuntas dan la formulación para emparejamientos. |
| Teorema 2.2 | `perfect_pairing_poisson_iff_no_marked_perfect`; `equipartition_pushforward_uniform` | El criterio exacto para el soporte marcado y la distribución uniforme de los emparejamientos perfectos. |
| Corolario 2.3 | `odd_exact_rounding_exponential`; `odd_exact_rounding` | Una ley explícita normalizada con los marginales prescritos, que pueden ser distintos, y la desigualdad exponencial para toda función de pesos en $[0,1]$. |
| Corolario 2.4 | `equipartition_floor_iff`; `transversal_poisson_rank_iff`; `three_classes_half_iff` | Los criterios de rango para bloques uniformes y transversales, incluidos los umbrales con parte entera. |
| Teorema 3.1 | `general_common_mean_mass_iff`; `general_layer_poisson_iff`; `general_layer_parameters`; `general_common_mean_optimum` | El criterio escalar, la ley de capas adyacentes, su masa y sus marginales, y el máximo global alcanzado. |
| Teorema 3.2 | `four_layer_optimal_mass`; `layer_mass_lt_quadratic_bound`; `UnifiedPSD.PoissonGeneralContactClosure.unique_tangent_transcendental_contact` | El valor en cuatro vértices, la obstrucción cuadrática estricta y la existencia, unicidad, tangencia y trascendencia de ambas coordenadas del contacto para todo $r\ge3$. |
| Corolario 3.3 | `common_mean_gain_bounds`; `common_mean_gain_order` | Las dos cotas inferiores de rango finito, la cota superior explícita y el orden $r^{-1/4}$ del exceso óptimo. |
| Teorema 4.1 | `eight_common_mean_optimum_contact`; `eight_threshold_contact_transcendental` | El óptimo real en ocho vértices, su único contacto positivo tangente, el rectángulo racional impreso y ambas trascendencias. |
| Lema 5.1 | `perfect_weight_lower_laplace`; `perfect_weight_lower_chernoff`; `perfect_weight_zero_score_bound` | La cota de Laplace inferior con escala dos, la estimación de Chernoff inferior para $0<q\le1$ y el extremo $q=0$. |

El modelo probabilístico formal permite un espacio muestral finito arbitrario. Toda ley sobre los emparejamientos de un grafo finito tiene soporte finito, de modo que el modelo representa el problema completo de optimización. El predicado `GeneralAdmitsMass` utiliza los marginales reales de la ley competidora y exige medias comunes únicamente en los tests perfectos. Los marginales uniformes del Teorema 3.1 corresponden a la ley explícita que alcanza el óptimo.

## Contacto general y trascendencia

La cantidad `UnifiedPSD.GraphEvenClique.theta` es la mayor masa proporcionada por `general_common_mean_optimum`. Su especificación incluye $r-1<\theta_r<r$ y la maximalidad sobre todas las leyes admisibles de emparejamientos.

Para cada $r\ge3$, el endpoint conjunto demuestra que existe exactamente un $t_r>0$ tal que
\[
H_{r,\theta_r}(t_r)
=\exp\!\left(\frac{\theta_r t_r}{2r-1}\right).
\]
También demuestra la igualdad de derivadas en ese contacto y la trascendencia sobre $\mathbb Q$ tanto de $\theta_r$ como de $t_r$.

La prueba obtiene primero un contacto positivo por compactitud, usando la cota cuadrática estricta cerca de cero y el predominio del exponencial para actividades grandes. El polinomio estacionario tiene a lo sumo dos raíces positivas. El teorema de Rolle excluye entonces dos contactos positivos distintos. Por último, la algebraicidad de la actividad convertiría la relación estacionaria en una cuadrática no nula en la masa, con coeficientes algebraicos. Esto contradice el teorema de trascendencia de la masa obtenido mediante Hermite-Lindemann. El endpoint público recibe únicamente el rango y la hipótesis $r\ge3$.

## Celdas numéricas exactas

Los endpoints numéricos del suplemento pertenecen a `UnifiedPSD.PoissonNumerical`. Identifican sus umbrales escalares con el `GraphEvenClique.theta` original, por lo que sus intervalos encierran el óptimo del problema de emparejamientos.

Para seis vértices, `actual_k6_printed_precision` demuestra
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
Las anchuras son exactamente $10^{-36}$ y $10^{-30}$.

Para ocho vértices, `actual_k8_printed_precision` demuestra las celdas abiertas exactas
\[
a_4<\theta_4<a_4+10^{-105},
\qquad
b_4<t_4<b_4+10^{-105},
\]
donde $a_4$ y $b_4$ son las constantes racionales `mass_printed_lo4` y `time_lo4` de `NumericalConstants.lean`. Sus numeradores y denominadores enteros están registrados en la fuente y coinciden con las celdas del certificado numérico original. El teorema `printed_interval_widths` verifica las cuatro anchuras. El teorema `k8_printed_rounding` certifica los valores correspondientes redondeados a 24 decimales:
\[
\theta_4\approx3.256263243110708124369221,
\qquad
t_4\approx1.581109654157750614150659.
\]
Sus cotas de error son estrictamente menores que $\tfrac12\,10^{-24}$.

Estas pruebas numéricas utilizan aislamiento racional de raíces y cotas superiores e inferiores de Taylor para el exponencial. Los certificados originales de Python se conservan como comprobación independiente mediante aritmética exacta.

Los endpoints de `UnifiedPSD.PoissonManuscriptInterfaces` también verifican el valor exacto en cuatro vértices y la comparación estricta (`actual_four_vertex_optimum`), identifican la expresión radical de $q_r$ del manuscrito con la cota formal original (`manuscript_quadratic_bound_identity`) y demuestran $\theta_r<q_r$ para $r\ge3$. Los endpoints `six_and_eight_mass_contact_rounding` y `quadratic_bound_table_rounding`, junto con `quadratic_bound_two`, certifican todas las entradas de la Tabla 1. Cada entrada decimal tiene error estrictamente menor que $\tfrac12\,10^{-6}$.

## Comprobaciones de los argumentos numéricos

Los endpoints de esta sección pertenecen a `UnifiedPSD.PoissonNumericalAuxiliary`.

Para el cálculo de Newton, `newton_rectangle_partials` verifica $P_m<-90$ y $P_t>9/10$ en el rectángulo cerrado $[3.256,3.257]\times[1.581,1.582]$. El teorema `newton_branch_spec` verifica la fórmula explícita de la raíz menor, la positividad de su discriminante y de su denominador, y su ubicación en el rectángulo. Los endpoints `massBranch_hasDerivAt` y `contactBranch_hasDerivAt` dan ambas identidades de derivadas impresas en la Sección 4.1, incluidos los extremos del intervalo de actividades.

El argumento del residual utiliza la función $F$ y la matriz $J$ del manuscrito. Cada entrada de $I-J\,DF$ tiene valor absoluto a lo sumo $1/25$ en todo el rectángulo cerrado del contacto. La norma máximo inducida es, por tanto, a lo sumo $2/25$. El endpoint `printed_jacobian_sup_bound` da la cota estricta del supremo indicada, y `contact_residual_error_bound` demuestra
\[
\|x-x_0\|_\infty\le\frac{10}{9}\|JF(x_0)\|_\infty.
\]
El teorema `exists_optimal_contact_residual_certificate` proporciona el contacto óptimo al que se aplica esta estimación.

Los márgenes de grado 20 de la prueba del Teorema 4.1 están certificados por `quartic_printed_lower_margin` y `quartic_printed_upper_margin`. Los extremos de los intervalos, sus signos, su contención y su anchura se comprueban en los intervalos diádicos exactos obtenidos tras las 32 bisecciones originales.

Para la envolvente de una actividad de la Sección 3.2, `cap_envelope_unique_root` demuestra la unicidad de su punto de igualdad en $[24/7,25/7]$. El teorema `cap_root_printed_precision` da
\[
3.46024006152665915<m<3.46024006152665925,
\]
y el redondeo a $3.4602400615266592$. El endpoint `cap_profile_printed_margin` demuestra el margen estricto mayor que $4\cdot10^{-7}$ en $m_0=3.460241$, directamente con $H_{4,m_0}(25/12)$ y la expresión exacta de la envolvente. Estos enunciados corresponden al test de actividad fija utilizado para obtener la cota con marginales acotados.

## Otros resultados públicos

El suplemento también expone varios enunciados que aparecen en la prosa del manuscrito.

| Enunciado matemático | Endpoint público de Lean |
|---|---|
| Las medias comunes de los tests perfectos equivalen a una representación por potenciales de vértice | `perfect_weight_constant_iff_vertex_potentials` |
| El promedio sobre tests perfectos de cualquier emparejamiento parcial da los momentos binomiales de hits | `uniform_test_binomial_moment_partial` |
| La ley óptima de capas adyacentes retiene las $r$ aristas con probabilidad $\theta_r-(r-1)$ | `general_layer_retained_all_probability` |
| El thinning independiente de un emparejamiento perfecto uniforme tiene masa máxima $r-1$ | `independent_thinning_sharp_mass` |
| Al retirar la condición de medias comunes y la cota de marginales, la masa máxima es $r$ | `unrestricted_mass_isGreatest` |
| La cota superior explícita, multiplicada por $r^{1/4}$, tiende a $8/3$ | `rescaled_common_mean_upper_tendsto` |
| El ejemplo de $K_5$ tiene covarianza $2/75$, transformada $1+2t/5+t^2/15$ y ceros no reales | `k5_positive_covariance_nonreal_hit_example` |
| En $K_8$, una cota de $1/7$ para los marginales implica masa estrictamente menor que $3.460241$ | `eight_capped_mass_residual_tuned` |
| El test con tres déficits completos y uno residual tiene la expresión generadora exacta indicada | `eight_perfect_residual_laplace`; `eight_three_caps_laplace_bound` |
| Los intervalos de bisección anidados encierran el óptimo, tienen la brecha indicada y convergen a él | `eight_common_mean_bisection` |
| Una masa racional y un punto estacionario positivo algebraico tienen una brecha de contacto no nula | `eight_rational_stationary_separation` |
| La comparación de cola inferior implica la estimación gaussiana impresa | `perfect_weight_lower_gaussian` |

El máximo sin restricciones de medias se demuestra para leyes finitas arbitrarias de emparejamientos y se alcanza mediante un emparejamiento perfecto determinista. El endpoint de $K_5$ incluye la ley uniforme del grafo impar, ambos marginales de una arista, la probabilidad conjunta, la transformada exacta, un cero complejo explícito y la afirmación de que todo cero complejo tiene parte imaginaria no nula.

El teorema de bisección verifica una sucesión matemática definida recursivamente, incluidos el encierro, la anchura exacta del intervalo y ambos límites. La definición utiliza elección clásica de rama. En `UnifiedPSD.PoissonSignPrecision`, `eight_midpoint_finite_sign_decision` cierra el argumento de precisión finita para cada punto medio racional de la sucesión original. Deduce la raíz estacionaria única y una precisión finita $N$ tal que, para todo $n\ge N$, cualesquiera encierros racionales con error a lo sumo $2^{-n}$ determinan la rama correcta. La decisión racional está definida en Lean y se demuestra la existencia de centros racionales que satisfacen esas cotas de error.

El Lema 5.1 se demuestra mediante el intercambio directo de aristas. La comparación para todo parámetro real atribuida a Roos aporta el contexto bibliográfico de la Sección 5. La estimación de cola inferior se transfiere al emparejamiento impar sin thinning asignando peso cero a las aristas del vértice añadido.

## Fuente, interfaz pública y reproducción

La fuente revisada completa está en el [suplemento formal del 12 de diciembre](https://github.com/jtraverso/poisson-matchings/tree/7ffd3552e3817d5531866b7764c6a5310d344faf/formalization/supplements/poisson-closure-20261212). Su manifiesto registra los hashes de las fuentes y distingue los módulos originales de Poisson, el cierre matemático necesario reutilizado de Paper IV y las pruebas nuevas.

La importación pública es:

```lean
import PoissonFormalSupplement
```

Con Lean `4.35.0-rc3` disponible mediante `elan` o en `PATH`, ejecute desde la raíz del repositorio:

```sh
python3 \
  formalization/supplements/poisson-closure-20261212/rebuild.py \
  --output-dir /tmp/poisson-closure-build
```

El programa comprueba el compilador, obtiene las dependencias fijadas de Mathlib y compila las fuentes matemáticas del proyecto Lean tratando las advertencias como errores. Enumera las declaraciones del kernel en los módulos matemáticos y comprueba sus axiomas transitivos. Un cliente independiente importa la interfaz pública y verifica el acceso a las pruebas públicas; otro comprueba los endpoints del manuscrito y sus tipos. El conjunto de axiomas admitido es `{propext, Classical.choice, Quot.sound}`.

El directorio de salida contiene `REBUILD-RECEIPT.json`, `MODULE-RECEIPTS.json`, `KERNEL-DECLARATIONS.jsonl`, `NAMED-ENDPOINTS.json` y `EXPORT-SUMMARY.json`. Los registros distinguen compilación, auditoría del kernel y acceso público, y conservan hashes de fuentes, objetos y logs. Los recibos de componentes en `evidence/` preservan las comprobaciones estrictas anteriores.

La [formalización original de v1.0](https://github.com/jtraverso/poisson-matchings/tree/b36f9d30eed01e28f190079b8a2dd646171d9695/formalization) y su archivo de liberación conservan sus contenidos originales. El suplemento nuevo incluye el cierre de fuentes necesario del [freeze de Paper IV](https://github.com/jtraverso/lovasz-theta/tree/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/lean); el manifiesto registra la procedencia de esos módulos.

## Atribución

Mathlib está fijado al commit `c55e6e786f49471c72fbddbec5415808896aec1e`. La adaptación local de Hermite-Lindemann utiliza `Complex.transcendental_exp` y conserva la atribución a [Mathlib PR #28013, commit de origen `5c8ad56960976888c5b34594e3854b60b45f7f8c`](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c). Las formalizaciones del autor del teorema de Baranyai y del politopo de emparejamientos de Edmonds son trabajos relacionados. Los certificados originales de Certo-Math aportan comprobaciones exactas adicionales de desigualdades seleccionadas, con su propio alcance registrado.
