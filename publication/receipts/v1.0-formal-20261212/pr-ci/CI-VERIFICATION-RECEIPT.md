# Verificación de CI — PR #1

**Resultado: PASS.** El [run 48989049206](https://github.com/jtraverso/poisson-matchings/actions/runs/48989049206) terminó correctamente. El job strict-rebuild compiló las **174 fuentes desde cero**, con **cero objetos externos reutilizados y cero reutilizaciones de una ejecución anterior**. Se verificaron los 177 recibos y logs estrictos: las 174 fuentes y los tres verificadores generados.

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

- Commit candidato: b4e2f6ccd8b033594c48a80902ffdc596a0f5fcf.
- Checkout comprobado por Actions: fb700c4f86e5543ba5ee4889c7e072e507ba4275.
- Ancla fuente inmutable: 7ffd3552e3817d5531866b7764c6a5310d344faf.
- Log completo: strict-rebuild-job-150679096016.log.
- Recibos nuevos seleccionados: fresh/.
- Artifact: 16624020652, 2,541,059 bytes, SHA-256 75f9edce0cb38ad1e38f4c103a79200a0b374e45529af237fb04b1bfb1dac6ac.
- Archivo completo separado: /workspace/scratch/47a7184177c0/paper-iv-freeze-20261212/poisson-ci-artifacts/pr-48989049206/artifacts.zip.

El recibo JSON detalla los hashes de los archivos de evidencia. Este seguimiento fue de solo lectura: no reejecutó jobs, modificó código ni efectuó operaciones de publicación.
