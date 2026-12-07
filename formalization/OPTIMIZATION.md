# Optimización de constantes e hipótesis

Ronda del 7 de diciembre de 2026 sobre la [ruta matemática original](LEDGER.md). En las comparaciones exponenciales, la actividad es el incremento $u$ en el factor $1+u$. Para un emparejamiento perfecto fijo $F$, escribimos $X_F=|M\cap F|$. La esperanza sobre la ley que se evalúa y el promedio auxiliar sobre los 105 posibles tests $F$ son operaciones distintas.

## Masa alcanzable en el grafo completo de ocho vértices

Sobre las 28 aristas de $K_8$, sea $M$ un emparejamiento parcial aleatorio con marginales $p_e\le 1/7$ y masa $\mu=\mathbb E|M|$. Se busca maximizar la masa exigiendo para cada vector de actividades $a_e\ge0$ que

$$
\mathbb E\prod_{e\in M}(1+a_e)\;\le\;\exp\!\left(\sum_e p_e a_e\right).
$$

* **Construcción.** Se alcanza la masa $521/160=3.25625$. Se elige un perfecto uniforme. Con probabilidad $41/160$ se conserva, y en el caso restante se borra la arista incidente a un vértice elegido uniformemente. Cada marginal vale $521/4480$, por debajo de $1/7$. Para $r$ aristas disjuntas, con $0\le r\le4$, la probabilidad de inclusión es $\alpha_r=(1-(r/4)(119/160))/\prod_{i=0}^{r-1}(7-2i)$. Para una actividad común $u\ge0$ en un perfecto basta verificar que $\sum_{r=0}^4\binom4r\alpha_ru^r\le\exp(521u/1120)$. La prueba compara con el polinomio de Taylor de grado ocho del lado derecho. Después de extraer el factor $u^2$, el polinomio residual es no negativo en cinco intervalos entre 0 y 2 y en toda la semirrecta restante. La reducción a un perfecto con actividad común extiende esta comparación a todas las actividades por arista. [Construcción y prueba](Poisson/MassConstruction.lean)
* **Obstrucción.** Toda ley que pase, a la sola actividad $u=3/2$, los 105 tests $\mathbb E(5/2)^{X_F}\le\exp((3/2)\mathbb E X_F)$ tiene $\mu<701/200=3.505$. Se permiten marginales distintos y cada test utiliza su media efectiva. La pérdida respecto a la masa cuatro supera $99/200$. Para el problema con todas las actividades queda una distancia de $199/800=0.24875$ entre la construcción y la cota superior. [Teorema](Poisson/VarianceMass.lean)
* **Otra actividad.** La sola actividad $u=5/2$ da $\mu<289/80=3.6125$. Se usa $\mu-24/7\le\mathbb E X_F\le4/7$, una secante de la exponencial y el promedio exacto del test en una fila de tamaño fijo. Este resultado se aplica cuando la comparación sólo está disponible para ese valor de $u$. [Prueba por secante](Poisson/MassSecant.lean)

**Cálculo de la cota superior.** Se escribe $d_e=1/7-p_e$, $D=\sum_e d_e=4-\mu$ y $D_F=\sum_{e\in F}d_e=4/7-\mathbb E X_F$. Para un perfecto uniforme $F$, las probabilidades de inclusión de una arista y de dos aristas disjuntas son $1/7$ y $1/35$. La contribución de un par incidente es cero. Desarrollar el cuadrado y usar $d_e^2\le d_e/7$ da

$$
\mathbb E_F D_F=D/7,\qquad \mathbb E_F D_F^2\le(D^2+4D/7)/35.
$$

Para una fila de tamaño $k\in\{0,1,2,3,4\}$, el promedio de $(5/2)^{X_F}$ es al menos $17/80+309k/560$, con igualdad para $k=3,4$. Se promedia esta recta sobre la ley. En el otro sentido se usa $e^{-t}\le1-t+t^2/2$ con $t=3D_F/2$ y $e^{6/7}\le28289/12005$. La comparación necesaria queda

$$
\frac{271}{112}-\frac{309D}{560}\;\le\;
\frac{28289}{12005}\left(1-\frac{3D}{14}
 +\frac9{280}\left(D^2+\frac{4D}{7}\right)\right).
$$

Si $0\le D\le99/200$, entonces $D^2\le(99/200)D$. El lado izquierdo supera al derecho por al menos $38945493/941192000000>0$. Certo-Math y Lean verifican la combinación lineal racional para este paso. El margen se alcanza en el extremo del intervalo para ese cálculo auxiliar. El óptimo de masa entre todas las leyes sigue sin determinarse. [Momentos](Poisson/DeficitMoment.lean) · [Identificación con los marginales de la ley](Poisson/VarianceBridge.lean) · [Certificado](certificates/certo/certs/eight_deficit_margin.json)

## Minimax de los tests de intersección

Con masa máxima en $K_8$, para cada $t\in\mathbb R$ el mínimo sobre las leyes de masa cuatro del máximo sobre $F$ de $\mathbb E[t^{X_F}]$ vale

$$
\frac{60+32t+12t^2+t^4}{105}.
$$

La prueba recupera el polinomio a partir de los dos primeros momentos, la coincidencia completa y el hecho de que compartir tres aristas fuerza la cuarta. Comprueba 105 sumas de máscaras de extremos y 28 descodificaciones. La enumeración independiente de los 11.025 pares queda en Python. El histograma de intersección con un perfecto fijo en tamaños $0,1,2,3,4$ es $(60,32,12,0,1)$. Promediar sobre el test obliga a algún test a alcanzar o superar el valor indicado, y la ley uniforme lo iguala frente a todos. El minimax vale incluso sin imponer topes marginales. Con los topes $1/7$ y masa cuatro, cada test tiene media $4/7$. Por tanto $u=1$ proporciona un test con valor al menos $188/105>e^{4/7}$. El perfecto test puede depender de la ley. [Minimax exacto](Poisson/FixedEight.lean)

En $K_{2m}$, $m\ge2$, al comparar con el cuadrado de la media común $m/(2m-1)$, el exceso minimax del **segundo momento factorial** vale

$$
\frac{m}{(2m-1)^2(2m-3)}.
$$

La media común corresponde a marginales $1/(2m-1)$. En la versión algebraica se resta el mismo número de referencia a todos los tests, lo que permite prescindir de imponer esos marginales. Las leyes consideradas tienen masa máxima. La ley uniforme da igualdad para todos los perfectos. Para $m=4$ se recupera $4/245$. El doble conteo también cubre momentos binomiales de cualquier orden y particiones uniformes en bloques de cualquier tamaño positivo. [Momentos y constantes exactas](Poisson/SharpObstruction.lean)

## Umbrales enteros y reducción de hipótesis

| Modelo | Criterio sobre el rango marcado $s$ |
|---|---|
| Partición uniforme de $3m$ puntos en ternas, $m\ge2$ | $s\le\lfloor m/2\rfloor$. Antes de redondear, la razón exacta es $m/2+1/(9(m-1))$. |
| Cuatro clases transversales de tamaño $n\ge2$ | $s\le\lfloor(n+1)/3\rfloor$. |
| Una clase de anclaje y $d\ge1$ clases permutadas, de tamaño $n\ge1$ | $ds\le n$ basta y $ds\le n+d-1$ es necesario. Para $d\mid n$ se obtiene exactamente $s\le n/d$. |

El rango es el tamaño máximo de una subfamilia disjunta del soporte marcado. Para la ley de filas del modelo de equipartición el criterio general multiplicativo $(s-1)B_0\le sB_1$ vale para cualesquiera $q,m\in\mathbb N$, incluido el rango cero. En $q=0$ esto se refiere al modelo de filas definido en Lean. La identificación con la partición usual en bloques de tamaño positivo conserva su hipótesis $q>0$. La interfaz anterior se mantiene mediante un corolario con los mismos nombres de argumento. [Criterio sin restricciones numéricas](Poisson/Equipartition.lean) [Umbrales](Poisson/RankOptimization.lean)

Para comparar con cualquier función de la actividad total basta ensayar una sola subfamilia disjunta máxima con actividad constante. Se requiere que las inclusiones de conjuntos compatibles dependan sólo de su tamaño, que las incompatibles tengan masa cero y que las masas de inclusión pertinentes sean no negativas. La función de referencia puede ser arbitraria. Para el criterio de Poisson del perfil $B$ basta exigir positividad para $i<s$ y las desigualdades acumuladas $B_0-B_i\le i(B_0-B_1)$ para $2\le i<s$. Bajo estas hipótesis, el criterio exacto es $s\le1$ o $(s-1)B_0\le sB_1$. [Reducción y criterio](Poisson/HypothesisOptimization.lean)

El perfil $B=(8,6,6,2)$ da un ejemplo realizable. Sobre cuatro objetos compatibles, cada subconjunto concreto de cardinal $j$ recibe masa $(353,41,9,1,1)_j/576$. Las probabilidades de inclusión son $(1,1/8,1/48,1/288,1/576)$. La última caída vale 4 y la primera 2, mientras que todas las desigualdades acumuladas se cumplen y la desigualdad crítica de orden dos es igualdad. [Control racional independiente](scripts/verificar_optimizacion.py)

En la implementación se comparte el doble conteo de incidencias, se reutiliza la identidad de Mathlib para el coeficiente binomial de orden dos y se usa la combinación lineal explícita cuando los coeficientes son conocidos. La finitud del dominio de una inyección en un conjunto finito se deduce en la prueba de conteo de restricciones uniformes. Se retiraron instancias locales de decidibilidad o finitud en cinco lemas de igualdad y transporte, dos deducciones privadas de la identidad binomial y una tercera deducción dentro de la prueba del equilibrio de clases. En esa prueba, una combinación lineal explícita reemplaza la búsqueda polinómica. En la cota de masa queda una llamada acotada a la consecuencia cuadrática de $0\le D\le99/200$; el margen lineal que usa luego procede del certificado de Certo-Math. Los resultados públicos y sus controles están en el [registro de verificación](CHECKPOINT.md).
