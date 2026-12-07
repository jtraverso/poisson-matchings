# Última ronda de optimización matemática

7 de diciembre de 2026. Punto de partida: `f3bb38ad3421acf8d6a1c0fded87e679307f76f5`. El [ledger anterior](OPTIMIZATION.md) conserva sus enunciados y constantes originales. El [registro de verificación](CHECKPOINT.md) identifica las versiones y los controles de esta ronda.

## Masa máxima bajo comparación de Poisson en K₈

Se elige un emparejamiento parcial aleatorio $M$, con marginales $p_e=\Pr(e\in M)\le1/7$. Su masa es $\mu=\sum_e p_e=\mathbb E|M|$. La condición sobre la ley usa sus propios marginales y exige, simultáneamente para todo $a_e\ge0$,

$$
\mathbb E\prod_{e\in M}(1+a_e)\le\exp\!\left(\sum_e p_e a_e\right).
$$

En lo que sigue, $F$ recorre los 105 emparejamientos perfectos de $K_8$, $X_F=|F\cap M|$ y la media de cada prueba es $\mathbb E X_F=\sum_{e\in F}p_e$. En cada clase de la tabla el máximo existe. Las leyes sobre los emparejamientos parciales forman un símplex finito, y cada actividad fija impone una desigualdad cerrada en ese símplex.

| Clase de leyes | Masa alcanzada | Cota superior del máximo | Anchura |
|---|---:|---:|---:|
| Marginales arbitrarios bajo el tope | $10788/3313$ | $<346741/100000$ | $69952933/331300000\simeq 0.21114679$ |
| Los 105 perfectos tienen la misma media | $10788/3313$ | $<26125/8023$ | $1/26580199\simeq 3.7622\cdot10^{-8}$ |
| Marginales uniformes | $10788/3313$ | $<26125/8023$ | $1/26580199$ |
| Retención independiente por arista de un perfecto uniforme | $3$ | $3$ | $0$ |

En la primera fila, las cotas anteriores eran $521/160$ y $701/200$. La anchura disminuye un 15.12 %. La cota superior general nueva fuerza una pérdida de masa superior a $53259/100000$ respecto de cuatro.

### Construcción y criterio escalar

Se sortea un perfecto uniforme. Con probabilidad $849/3313$ se conservan sus cuatro aristas. En el caso restante se borra una de sus cuatro aristas elegida uniformemente. Las 28 probabilidades de inclusión son $\mu/28$. Para la misma construcción parametrizada por $3\le\mu\le4$, se conserva el perfecto con probabilidad $\mu-3$. La factibilidad con marginales uniformes equivale a la siguiente desigualdad para todo $u\ge0$,

$$
1+\frac{\mu u}{7}+\frac{(3\mu-6)u^2}{35}+\frac{(3\mu-8)u^3}{105}
 +\frac{(\mu-3)u^4}{105}\le e^{\mu u/7}.
$$

La necesidad vale también para una ley arbitraria cuyas pruebas perfectas tengan una media común. El promedio en $F$ de los momentos binomiales de $X_F$ tiene una cota inferior afín en el tamaño de $M$, con igualdad en las capas de tamaños tres y cuatro. La mezcla explícita realiza esas dos capas y la reducción al perfil uniforme extiende la desigualdad escalar a todas las actividades por arista. Por ello las dos clases intermedias de la tabla tienen el mismo máximo. Para la construcción numérica basta el polinomio de Taylor de orden diez y un certificado de positividad en dos regiones. Para la obstrucción basta la actividad racional $u=15811/10000$. El valor exacto del máximo queda caracterizado por el criterio escalar. El intervalo racional cuantifica la precisión alcanzada. [Pruebas y constantes](Poisson/FinalConstruction.lean)

### Marginales heterogéneos y actividades negativas

Si $F$ es un perfecto uniforme y $x_e\ge0$ tiene masa $z=\sum_e x_e$, la envolvente exacta es

$$
\max_{x\ge0,\;\sum x=z}\mathbb E_F\prod_{e\in F}(1-x_e)
=P_4(z)=1-\frac z7+\frac{3z^2}{280}-\frac{z^3}{1680}+\frac{z^4}{26880}.
$$

Hay igualdad al poner $z/4$ en las cuatro aristas de un perfecto fijo y cero en el resto. La identidad vale para todo $z\ge0$, incluso cuando algunos factores cambian de signo. Las aristas incidentes se pueden comprimir porque jamás aparecen juntas. Sobre cuatro coordenadas disjuntas, el máximo del polinomio simétrico se alcanza al igualarlas. En particular, para $w_e,\lambda\ge0$, la transformada de Laplace de $\sum_{e\in F}w_e$ se acota sustituyendo $z=\sum_e(1-e^{-\lambda w_e})$. Esta sustitución da la igualdad para pesos constantes en un perfecto fijo y cero fuera de él. [Envolvente y caso de igualdad](Poisson/FinalNegative.lean)

A la actividad dos se usan las 105 desigualdades $\mathbb E 3^{X_F}\le e^{2\mathbb E X_F}$. Escribiendo $D=4-\mu$, una cuerda sobre cada déficit $1/7-p_e$ y la envolvente anterior dan

$$
\frac{23}{7}-\frac{106}{105}D\le \frac{78393}{25000}\,
P_4\!\left(\frac{34793}{20000}D\right).
$$

En $0\le D\le 74/139$, las secantes de los términos cuadrático y cuártico y la tangente del término cúbico dan una contradicción con margen racional positivo. El argumento previo que retiene sólo los términos positivos de orden superior también quedó certificado y da $\mu<434/125$. [Reducción a los déficits](Poisson/FinalUpper.lean) · [Cierre exacto](Poisson/FinalNegative.lean) · [Control racional](scripts/check_final_round.py)

Para cualquier actividad $u\ge0$ se obtiene además un criterio necesario sin redondear los coeficientes. Sea $H_k(u)=\sum_{j=0}^k\binom kj u^j/\prod_{i=0}^{j-1}(7-2i)$, el perfil de una fila con $k$ aristas. Entonces
$$
H_4(u)-(H_4(u)-H_3(u))D\le e^{4u/7}P_4\!\big(7(1-e^{-u/7})D\big).
$$

La mejor cota certificada de esta ronda usa $u=21/10$. Para cada perfecto se compara $\mathbb E(31/10)^{X_F}$ con $\exp((21/10)\mathbb E X_F)$. Con $b=1814272/10^6$ y $C=3320117/10^6$, la misma reducción da

$$
\frac{174701}{50000}-\frac{56391}{50000}D\le C P_4(bD).
$$

En $0\le D\le 53259/100000$, la mayoración afín del lado derecho queda estrictamente por debajo del izquierdo en ambos extremos. En el extremo más ajustado el margen excede $5.85\cdot10^{-7}$. Así se pasa de $\mu<482/139$ en la sola actividad dos a $\mu<346741/100000=3.46741$ en la sola actividad $21/10$. Cada resultado es aplicable cuando sólo se tiene disponible su prueba a esa actividad. [Optimización de la actividad](Poisson/ActivityOptimization.lean)

### Qué queda por optimizar

Las 28 actividades arbitrarias se reducen exactamente a 105 soportes perfectos, cada uno con hasta cuatro actividades independientes. Para verlo, se descartan las aristas de marginal cero y se fija $\sum p_ea_e$. Tras el cambio $y_e=p_ea_e$, trasladar masa de actividad entre aristas incidentes es un movimiento afín para la transformada. Alguno de sus extremos mantiene o aumenta el valor. Se itera hasta quedar sobre un emparejamiento y se completa a perfecto con ceros. La reducción sirve incluso para una función de referencia arbitraria y probabilidades de inclusión heterogéneas. Queda abierta la posibilidad de mejorar la construcción usando perfectos con medias diferentes. [Reducción por incompatibilidad](Poisson/SparseTests.lean)

En $K_{2m}$, $m\ge2$, los perfectos tienen igual peso para un vector $p$ exactamente cuando $p_{uv}=b_u+b_v$ para potenciales reales. Si todos los pesos perfectos difieren de un valor $c$ en a lo sumo $\varepsilon$, existe una representación aditiva aproximada con error por arista de a lo sumo $(2m-3)\varepsilon/(2m-2)$. Para ocho vértices el factor es $5/6$. El módulo también calcula el segundo momento exacto, incluidos pesos con signo. [Caracterización y estabilidad](Poisson/PerfectMeans.lean)

## Retención independiente, minimax y composición

* **Precio de exigir retención independiente.** En $K_{2m}$, $m\ge2$, se parte de un perfecto uniforme y se retiene cada arista con su probabilidad propia. La comparación de Poisson para todas las actividades positivas vale exactamente cuando el soporte de retención no contiene ningún perfecto. Luego la masa máxima de este procedimiento es $m-1$, alcanzada al borrar todas las aristas incidentes a un vértice. En $K_8$, coordinar el borrado gana $849/3313$ aristas en esperanza sobre el mejor esquema independiente. La prueba incluye un ejemplo de mezcla de leyes admisibles que falla al evaluar la exponencial con los marginales de la mezcla. [Caracterización y separación](Poisson/ThinningSupport.lean)
* **Minimax para cualquier puntuación.** En particiones de $qm$ puntos en $m$ bloques de tamaño $q>0$, la ley uniforme minimiza el máximo sobre particiones perfectas $F$ de $\mathbb E\varphi(|M\cap F|)$ para cualquier función real $\varphi$. La elección uniforme alcanza el mismo valor frente a cada $F$. Se incluyen probabilidades de cola, probabilidades puntuales y el polinomio generador completo. El argumento requiere que la ley competidora esté soportada en particiones completas. [Enunciados y fórmula](Poisson/FinalMinimax.lean)
* **Paso entre pivotes.** En un horizonte finito se pueden componer las cotas exponenciales y las de momentos factoriales bajo dependencia adaptativa. En cada transición de probabilidad positiva, el presupuesto local más el presupuesto futuro ha de caber en el disponible antes del paso. El resultado factorial sólo exige los órdenes hasta el que se quiere acotar. Controlar el presupuesto únicamente en esperanza permite contraejemplos. Si una moneda justa decide si tres incrementos futuros valen todos cero o todos uno, el total $Y$ tiene $\mathbb E(Y)_2=3>(\mathbb E Y)^2=9/4$. Para aplicar el lema a Tuza-split falta verificar las hipótesis de transición en el proceso concreto. [Transformada](Poisson/Adaptive.lean) · [Momentos factoriales](Poisson/FactorialComposition.lean)

## Comprobación y simplificación de pruebas

La prueba del resultado del vértice auxiliar ahora aplica directamente el criterio de rango y el lema de evitación de un vértice. Esto elimina el tratamiento separado del soporte vacío y un cálculo de perfil duplicado. Para las nuevas constantes se dan los puntos racionales, las desigualdades de signo y los márgenes que cierran cada argumento. En el paso cúbico la desigualdad de tangencia se deduce de $(z-z_0)^2(z+2z_0)\ge0$. En las pruebas de minimax basta la normalización y el soporte en particiones, y la reducción a soportes compatibles sólo pide positividad de $p_e$ sobre el conjunto marcado. [Prueba del vértice auxiliar](Poisson/Odd.lean) · [Aritmética exacta](Poisson/CertoArithmetic.lean) · [Verificación independiente](verification/comparator.txt)

La compilación global conserva 31 avisos del linter en módulos anteriores. Los diez módulos incorporados en esta ronda compilan sin avisos propios.

La ronda entrega la ruta matemática y las pruebas formales. El manuscrito y la atribución bibliográfica de prioridad de estos nuevos resultados quedan para la revisión posterior.
