# Trazabilidad de las demostraciones

## Preprint 1.0 · 7 de diciembre de 2026

Para el óptimo de media común, el Corolario 3.3 demuestra que la probabilidad de conservar el emparejamiento perfecto completo es de orden $r^{-1/4}$. La cota inferior explícita vale desde $r=2$ y la superior desde $r=5$. La existencia de una constante límite para $r^{1/4}x_r$ permanece abierta. [Prueba del orden en Lean](Poisson/AsymptoticOrder.lean) · [Demostración y cálculo de constantes](manuscript/poisson-matchings.md#cor-asym)

El argumento de §3.2 para $K_8$ con medias desiguales reduce a una actividad la obstrucción en masa 3.460241 usando la comparación completa. La enumeración de 105 tests y el margen estricto se verifican con aritmética racional. Cada declaración de la tabla del Apéndice A está acompañada de su auditoría de axiomas. El PDF incluye el paquete de reproducción como archivo adjunto. [Verificador del tope](supplements/capped/verify.py) · [Auditoría por declaración](verification/appendix-axioms.txt) · [Instrucciones](REPRODUCE.md)

## Tercer borrador de revisión · 7 de diciembre de 2026

**CERT en Lean, $K_6$.** Para toda ley de emparejamientos con media común en los 15 tests perfectos y comparación de Poisson para cualquier actividad no negativa, `six_common_mean_optimum_contact` demuestra que la masa máxima se alcanza. La ley explícita elimina, con probabilidad $3-\theta_3$, una arista uniforme de un perfecto uniforme. El teorema da un único contacto positivo, la ecuación estacionaria y trascendencia de ambas coordenadas. La auditoría del núcleo devuelve `[propext, Classical.choice, Quot.sound]`. [Teorema](Poisson/SixOptimum.lean) · [Criterio y ley](Poisson/SixCriterion.lean) · [Certificado escalar](Poisson/SixContact.lean)

**Certificación aritmética independiente.** El verificador examina los 76 emparejamientos parciales de seis vértices. Acota $\theta_3$ en un intervalo racional de anchura $10^{-36}$ y la actividad en uno de anchura $10^{-30}$, con margen mayor que $10^{-40}$ en ambos extremos del test exponencial. Las cajas obtenidas directamente en Lean tienen anchuras $10^{-32}$ y $63\cdot10^{-32}$. [Intervalos y reproducción](supplements/k6/README.md)

**CERT en Lean, criterio para todo orden par.** Para cada $r\ge2$, la viabilidad de una masa del intervalo $[r-1,r]$ con medias comunes equivale al test escalar en toda la semirrecta. La ley explícita realiza sus marginales, y el extremo factible es interior. [Criterio](Poisson/GeneralMassEquivalence.lean) · [Umbral](Poisson/GeneralMassThreshold.lean)

**Resultado general en la demostración escrita.** Para $r\ge3$, la saturación del coeficiente cuadrático viola la cota al orden cúbico. La sucesión de signos de la derivada identifica un único contacto positivo en la masa óptima. La masa y su actividad son trascendentes. El exceso $x_r=\theta_r-(r-1)$ tiende a cero. El manuscrito distingue la cobertura de Lean de las pruebas de unicidad, trascendencia y comportamiento asintótico para todos los órdenes. [Manuscrito en Markdown](manuscript/poisson-matchings.md) · [Obstrucción cuadrática en Lean](Poisson/GeneralContactAlgebra.lean)

## Registro del segundo borrador

**Verificación local · 7 de diciembre de 2026.** Compilaron 63 módulos de pruebas, Challenge y Solution. Comparator cotejó 78 enunciados y los aceptaron Lean, NanoDa y con-ron. El auditor revisó los axiomas por declaración. Las pruebas de la solución están completas. Challenge contiene los 78 huecos intencionales de la especificación.

[Compilación](verification/build.txt) · [Cotejo y núcleos](verification/comparator.txt) · [Axiomas de cada teorema](verification/axioms.txt) · [Replay Certo-Math](verification/certo.txt) · [Controles finitos](verification/finite-checks.txt) · [Huellas de fuentes verificadas](verification/sources.sha256)

El [ledger](LEDGER.md) quedó fijado en `3246909726413f0b5fc69a60c081a5892bd098bb`, antes de escribir las pruebas. En [comparator.json](comparator.json) están los nombres de los enunciados principales que se cotejan contra [Challenge.lean](Challenge.lean). Los nombres de la tabla son buscables en los archivos enlazados.

| Hito | Declaraciones y significado |
|---|---|
| L1 | [Transport](Poisson/Transport.lean), `uniform_relabel_probability`, `cyclicRound_edge_iff` y `zmod_round_fiber_card`. El reetiquetado uniforme de una ronda de orden impar da la misma multiplicidad a cada casi perfecto. |
| L2 | [Envelope](Poisson/Envelope.lean), `transform_expansion` y `transform_by_rank`. La expansión cuenta las inclusiones conjuntas de todos los subconjuntos marcados. |
| L3 | [Envelope](Poisson/Envelope.lean), `weighted_clique_bound` y `transform_le_envelope`. [LawCriterion](Poisson/LawCriterion.lean), `attain_profile`. Una misma subfamilia disjunta máxima con actividades iguales alcanza la envolvente. |
| L4 | [Equipartition](Poisson/Equipartition.lean) cuenta las probabilidades de inclusión. [UniformPartition](Poisson/UniformPartition.lean), `equipartition_pushforward_uniform`, identifica la ley en particiones sin etiquetas. [Rank](Poisson/Rank.lean), `equipartition_floor_iff`, da el umbral en términos del rango intrínseco. |
| L5 | [Transversal](Poisson/Transversal.lean) construye el modelo con permutaciones uniformes independientes. [Rank](Poisson/Rank.lean), `transversal_poisson_rank_iff` y `three_classes_half_iff`, da el umbral general y su especialización a tres clases. |
| L6 | [Threshold](Poisson/Threshold.lean), `profile_factorial_iff`, controla todos los coeficientes. [Analytic](Poisson/Analytic.lean), `positive_test_of_second_excess`, produce la actividad positiva que refuta la cota. [LawCriterion](Poisson/LawCriterion.lean), `finite_law_poisson_iff`, ensambla ambas direcciones. |
| L7 | [Odd](Poisson/Odd.lean), `odd_exact_rounding`. Una misma ley finita es no negativa, suma uno, realiza los marginales prescritos, alcanza su suma como masa esperada y satisface la cota exponencial de actividades positivas. [ExponentialTests](Poisson/ExponentialTests.lean) da las formas conjunta y ponderada para la función generadora de momentos. |
| L8 | [K8Coverage](Poisson/K8Coverage.lean), `partial_extends_to_pairings` y `pairings_matching_on`, demuestra por inducción la extensión y la validez para listas crecientes de cualquier tamaño par. `k8_partial_iff_matching` la especializa a ocho vértices. [UniformEight](Poisson/UniformEight.lean), `uniformEight_attains`, exhibe una ley óptima. [EightMoments](Poisson/EightMoments.lean), `k8_average_factorial_excess`, calcula la brecha media exacta. [OptimalEight](Poisson/OptimalEight.lean), `k8_optimal_obstruction`, cuantifica sobre toda ley óptima y produce un test fijo que la contradice. |
| L9 | [Rank](Poisson/Rank.lean), `perfect_pairing_poisson_iff_no_marked_perfect`, da el criterio para cliques pares. [Equality](Poisson/Equality.lean), `transform_equality_iff_balanced`, caracteriza la igualdad sobre el soporte de actividad positiva y `pairwiseIncident_iff_starOrTriangle` clasifica las partes que consisten en aristas simples. |

## Cierre de la formalización

El [ledger de cierre](LEAN_CLOSURE.md) fija el alcance de la versión para revisión. Incluye el contacto positivo único en el umbral de media común, la cota estricta de masa 3.460241, la obstrucción exterior para marginales heterogéneos y la cola inferior en cualquier tamaño con constante explícita.

El [suplemento de media común](supplements/common-mean/README.md) determina el máximo como raíz trascendente, con 105 decimales certificados por aritmética racional. Su fórmula iterativa parte de $791/500$ y alcanza error inferior a $10^{-155}$ tras seis pasos de Newton en aritmética exacta. La prueba escrita y el verificador parten del contacto formalizado en `a34057a`.

## Revisión del commit anterior

El [ledger final](FINAL_REVIEW.md) reúne las cotas para marginales arbitrarios y para tests perfectos de media común, el minimax para funciones de impacto generales y el precio exacto de exigir retención independiente. Parte del commit f3bb38ad3421acf8d6a1c0fded87e679307f76f5. Los controles numéricos adicionales se reproducen con [check_final_round.py](scripts/check_final_round.py).

## Ronda de optimización anterior

El [ledger de optimización](OPTIMIZATION.md) desarrolla el minimax exacto del perfil en ocho vértices, su generalización factorial, los umbrales enteros y los cambios de hipótesis. Incluye la construcción que alcanza masa 521/160 y el certificado que fuerza masa menor que 701/200. Los 15 enunciados de la primera ronda siguen incluidos.

## Qué verifica cada control

La compilación local se reproduce con `lake build` sobre las versiones fijadas. La orden `lake env lean Audit.lean.txt` imprime los axiomas de los enunciados. El script [verify-comparator.sh](scripts/verify-comparator.sh) coteja Challenge y Solution y activa los núcleos distribuidos con Lean, NanoDa y con-ron. Al registrar un resultado se debe identificar la instantánea de las fuentes, los comandos, sus códigos de salida y el modo de aislamiento. Los huecos de Challenge son deliberados y reproducen el formato del registro. Las demostraciones están en Poisson/.

Los controles racionales en [verificar_umbrales.py](scripts/verificar_umbrales.py) revisan 8.396 combinaciones de parámetros y enumeran 22.550 particiones de tamaños pequeños. [check_exchange_table.py](scripts/check_exchange_table.py) comprueba los 2.940 intercambios y reconstruye de dos formas los 764 emparejamientos parciales de ocho vértices. [verificar_optimizacion.py](scripts/verificar_optimizacion.py) vuelve a contar los 105 histogramas completos, la ley reducida de 525 resultados y sus 764 inclusiones disjuntas, los 42 coeficientes del residual de Taylor y 5.022 casos de umbrales. Los tres controles usan Python estándar.

Certo-Math 0.40.0 regeneró 8 certificados con aritmética racional. Para repetir el cálculo, configurar el ejecutable certo en PATH y ejecutar el script de replay.

El comparador local utiliza el [adaptador de aislamiento](scripts/offline-comparator-bwrap). Challenge y Solution se compilaron por separado y se exportaron con leanexport de la misma toolchain y la lista de objetivos de Comparator. El replay de con-ron usó un trabajador en modo verificado. El registro conserva ambas huellas SHA-256. El workflow de la rama se activa manualmente.

[NoteTheorems](Poisson/NoteTheorems.lean) reúne en un solo enunciado la cota para todas las leyes finitas de media común, la ley que la alcanza y el contacto único; este resultado no postula la existencia de un umbral. [NoteBisection](Poisson/NoteBisection.lean) prueba que los dos extremos racionales convergen al umbral y que su separación es exactamente $10^{-12}2^{-n}$. [ContactTranscendence](Poisson/ContactTranscendence.lean) formaliza la trascendencia de la masa y del parámetro de contacto.

El estatuto de publicación de este paquete es el de un candidato privado. La inclusión en Palomar y la revisión editorial de una nota requieren sus propios actos de envío.
