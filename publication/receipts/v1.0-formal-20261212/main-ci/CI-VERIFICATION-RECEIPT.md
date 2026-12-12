# Verificación de CI — main

**Resultado: PASS.** El [run 48990423770](https://github.com/jtraverso/poisson-matchings/actions/runs/48990423770) terminó correctamente. El job strict-rebuild compiló las **174 fuentes desde cero**, con **cero objetos externos reutilizados y cero reutilizaciones de una ejecución anterior**. Se verificaron los 177 recibos y logs estrictos: las 174 fuentes y los tres verificadores generados.

| Comprobación | Resultado |
|---|---:|
| Fuentes compiladas de nuevo | 174 |
| Módulos matemáticos del censo | 155 |
| Declaraciones del kernel | 3.049 |
| Pruebas del kernel | 2.571 |
| Declaraciones theorem | 2.567 |
| Pruebas públicas accesibles por importación ordinaria | 1.535 |
| Interfaces nombradas | 310 |
| Interfaces de la matriz del manuscrito | 83 |
| Filas certificadas / enunciados numerados | 37 / 9 |

Axiomas transitivos: propext, Classical.choice, Quot.sound. No quedan afirmaciones pendientes en el cierre. El recuento del censo completo descargado y la comparación del ámbito con el freeze dieron PASS.

- Commit candidato: 42025ff7c704440556e82a973fd85de2af0e09cb.
- Checkout comprobado por Actions: 42025ff7c704440556e82a973fd85de2af0e09cb.
- Ancla fuente inmutable: 7ffd3552e3817d5531866b7764c6a5310d344faf.
- Log completo: strict-rebuild-job-150683433509.log.
- Recibos nuevos seleccionados: fresh/.
- Artifact: 16624007966, 2,541,091 bytes, SHA-256 51f53c96b56a6ba36f39b99544280d27441515f05bbc1addcad3b55e410e125c.
- Archivo completo separado: /workspace/scratch/47a7184177c0/paper-iv-freeze-20261212/poisson-ci-artifacts/main-48990423770/artifacts.zip.

El recibo JSON detalla los hashes de los archivos de evidencia. Este seguimiento fue de solo lectura: no reejecutó jobs, modificó código ni efectuó operaciones de publicación.

## Publicación e integración histórica

El job publish 150687023760 terminó correctamente y registró PUBLISHED_VERIFIED para [v1.0-formal-20261212](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212), con ocho assets. Su log completo y PUBLISHER-CI-RECEIPT.json están conservados.

El workflow histórico Lean proof freeze (48990423752) también terminó correctamente. Su recibo separado identifica los 89 warnings esperados de la plantilla histórica Challenge.lean; esa plantilla está fuera del nuevo cierre estricto de 174 fuentes.

El ZIP íntegro del artifact fresh está incluido aquí como fresh-main-artifacts-48990423770.zip, de 2.541.091 bytes, con SHA-256 51f53c96b56a6ba36f39b99544280d27441515f05bbc1addcad3b55e410e125c. Conserva los 365 archivos de evidencia original de Actions, incluido el censo completo.
