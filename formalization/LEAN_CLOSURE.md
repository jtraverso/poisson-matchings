# Cierre de la formalización de las cotas de Poisson

Rama privada `research/poisson-palomar`. Esta revisión parte de `23bf2dc8172c59fed0dc017354d0ede1b0488abf`. La versión precedente partió de `316054bb7f4d445b9722e9ef569e1b6c9a5d1633`. El [registro de verificación](CHECKPOINT.md) enlaza los enunciados independientes, la auditoría de axiomas y los resultados de los tres núcleos.

## Cola inferior para el perfecto uniforme y la ley del dummy

Sea $M$ un emparejamiento perfecto uniforme de $K_{2m}$ con $m\ge1$, $0\le w_e\le1$, $X=\sum_{e\in M}w_e$ y $\mu=(\sum_e w_e)/(2m-1)$. Al asignar peso cero a las aristas de un vértice distinguido, $X$ es exactamente el peso que queda al borrar ese vértice. Para $t\ge0$,

$$
\mathbb E e^{-tX}\le \exp\!\left(\frac{\mu}{2}(e^{-2t}-1)\right).
$$

Fijada una arista $ab$, se conserva el perfecto si ya contiene $ab$. En otro caso se sustituyen las aristas $ax,by$ por $ab,xy$. Cada perfecto que contiene $ab$ tiene $2m-1$ preimágenes. La imagen tiene por tanto la ley condicionada a contener $ab$, y su puntuación aumenta a lo sumo en dos. Al multiplicar la comparación condicionada por el peso de cada arista y sumar se obtiene $\mathbb E[Xe^{-tX}]\ge\mu e^{-2t}\mathbb E[e^{-tX}]$. Integrar la desigualdad diferencial desde cero da la cota anterior. En Lean se promedia sobre transposiciones de las etiquetas de una partición en pares. El principio general de acoplamiento por sesgo de tamaño es de Richard Arratia y Peter Baxendale, *Bounded size bias coupling*, §4. Aquí se verifica directamente para esta ley. [Demostración en Lean](Poisson/PairSwitch.lean) · [Artículo](https://doi.org/10.1007/s00440-014-0572-x)

Para $0<q\le1$ la elección $t=-(\log q)/2$ da $\Pr(X\le q\mu)\le\exp[-\mu(1-q+q\log q)/2]$. En el extremo $q=0$, hacer tender $t$ a infinito da $\Pr(X=0)\le e^{-\mu/2}$. También se tiene $\Pr(X\le(1-\delta)\mu)\le e^{-\mu\delta^2/4}$ para todo $\delta\ge0$. Se obtiene así concentración inferior a escala de la media en todos los tamaños. Queda abierta aquí la constante óptima de la ley del dummy. En la construcción cíclica, el reetiquetado uniforme de los vértices da la ley requerida. [Corolarios en Lean](Poisson/LowerEndpoint.lean) · [Comprobaciones finitas y racionales](scripts/check_sealed.py)

## Qué masa puede retener una ley de emparejamientos en K₈

Para un emparejamiento parcial aleatorio $M$, se escribe $p_e=\Pr(e\in M)\le1/7$ y $\mu=\mathbb E|M|$. Una ley es admisible cuando, para todos los $a_e\ge0$, se cumple $\mathbb E\prod_{e\in M}(1+a_e)\le\exp(\sum_e p_e a_e)$. Un test perfecto $F$ tiene media $\sum_{e\in F}p_e$. Hay 105 perfectos en $K_8$.

| Clase | Masa alcanzada | Cota superior estricta del máximo | Anchura |
|---|---:|---:|---:|
| Marginales arbitrarios con $p_e\le1/7$ | $3.256263243110$ | $3.460241$ | $0.203977756890$ |
| Los 105 perfectos tienen media común | $3.256263243110$ | $3.256263243111$ | $10^{-12}$ |
| Marginales uniformes | $3.256263243110$ | $3.256263243111$ | $10^{-12}$ |

Los extremos decimales son racionales exactos. La última revisión reduce el extremo superior general de $3.46025$ a $3.460241$. La masa máxima general sigue sin determinarse.

### Umbral alcanzado con marginales uniformes

Existe un único $\theta\in[3,4]$ tal que, para cada $\mu\in[3,4]$, una ley admisible con marginales uniformes alcanza masa $\mu$ exactamente cuando $\mu\le\theta$. La familia que realiza todo el intervalo sortea un perfecto uniforme, conserva las cuatro aristas con probabilidad $\mu-3$ y, en el caso restante, borra una de las cuatro de manera uniforme. El criterio escalar para esta familia es

$$
H_\mu(t)=1+kt+at^2+bt^3+ct^4\le e^{kt}\quad(t\ge0),\qquad
(k,a,b,c)=\left(\frac\mu7,\frac{3\mu-6}{35},\frac{3\mu-8}{105},\frac{\mu-3}{105}\right).
$$

La desigualdad de Bernoulli da $H_{q\mu}(t)\le H_\mu(qt)$ para $0\le q\le1$ y $3\le\mu\le4$. Esto prueba la monotonía de la factibilidad en el intervalo relevante. La continuidad en $\mu$ da un conjunto cerrado de masas factibles y, por tanto, la existencia del máximo. Promediar sobre los perfectos recupera la misma condición necesaria para toda ley con media común, incluso si sus marginales difieren entre aristas. [Umbral y construcción](Poisson/Closure.lean) · [Monotonía y existencia](Poisson/MassThreshold.lean) · [Reducción de una ley sesgada a la ley de dos tamaños](Poisson/FinalConstruction.lean)

Para comprobar el criterio basta evaluar $H_\mu$ en las raíces positivas de

$$
(2a-k^2)+(3b-ka)t+(4c-kb)t^2-kct^3=0.
$$

La identidad se obtiene derivando $H_\mu(t)e^{-kt}$. La función vale uno en el origen, tiende a cero en el infinito y todo máximo interior tiene derivada nula. Cuando $k>0$, el polinomio de la izquierda no puede ser idénticamente cero, como se ve sucesivamente en los coeficientes cúbico, cuadrático, lineal y constante. Hay a lo sumo tres raíces positivas que revisar. [Criterio estacionario](Poisson/Stationary.lean)

En la masa inferior certificada se aíslan las dos raíces positivas en $[0.81868,0.81869]$ y $[1.5811096541134210,1.5811096541134211]$. En los intervalos restantes el signo del cúbico se prueba con coeficientes de Bernstein o con su desarrollo alrededor del extremo derecho. En las dos cajas basta el polinomio de Taylor de grado 17 de la exponencial. En la masa superior, la actividad racional $t=1.581109654$ ya produce una violación estricta. La convexidad de la exponencial en la masa y la afinidad de $H_\mu$ extienden la obstrucción hasta masa cuatro. [Certificados en Lean](Poisson/Precision.lean) · [Cálculo racional independiente](scripts/check_closure.py)

El máximo de media común queda además determinado por un único contacto de actividad positiva. En $\theta$ se cumplen $H_\theta(t_*)=e^{\theta t_*/7}$ y $H'_\theta(t_*)=(\theta/7)e^{\theta t_*/7}$, con
$$1.581109654113\le t_*\le1.581109654177.$$
La prueba aísla las raíces del cúbico para toda la caja de masas, verifica holgura estricta en la raíz positiva menor y obtiene el contacto en la mayor por compacidad a partir de masas inviables que tienden a $\theta$. El único supuesto del teorema sobre $\theta$ es la equivalencia que define el umbral ya construido. [Contacto único](Poisson/Contact.lean)

### Extremo exacto del perfil de déficits

Sean $c>0$, $u\ge0$, $0\le d_e\le c$ y $D=\sum_e d_e\le4c$. Si $F$ es un perfecto uniforme de $K_8$, el máximo de $\mathbb E_F\exp(-u\sum_{e\in F}d_e)$ se alcanza sobre las aristas de cualquier perfecto prefijado. Se llenan $\lfloor D/c\rfloor$ coordenadas hasta $c$ y, si queda resto, se asigna a una arista más. La convexidad permite saturar todas salvo a lo sumo una coordenada. Para un soporte de hasta cuatro aristas, hacerlas disjuntas domina el polinomio de inclusión y exclusión: cada par incompatible puede aparecer en a lo sumo dos ternas y sus contribuciones se controlan por la del par. [Extremizador con topes](Poisson/AsymmetricMass.lean)

En la aplicación $c=1/7$ y $d_e=1/7-p_e$, por lo que $D=4-\mu$. Cuando $3/7<D<4/7$, sea $A=e^{-u/7}$ y $B=e^{-u(D-3/7)}$. Hay tres déficits saturados y uno residual. El perfil máximo vale exactamente

$$
\frac{60+24A+8B+6A^2+6AB+A^3B}{105}.
$$

Es afín en $B$ y convexo en $D$. A la actividad $u=21/10$ se usa primero la cota $\mu<6921/2000=3.4605$, obtenida con dos cuerdas y dos certificados de Farkas. Para excluir $\mu\ge13841/4000=3.46025$ sólo queda $1079/2000<D\le2159/4000$. El lado inferior de la comparación es $174701/50000-(56391/50000)D$. La convexidad reduce el contraste con el perfil exponencial a los dos extremos del intervalo. El verificador independiente vuelve a contar los 105 tests y obtiene márgenes racionales positivos en ambos extremos. El extremizador se refiere al perfil auxiliar. La masa máxima entre todas las leyes admisibles sigue abierta. [Forma del vector residual](Poisson/ResidualShape.lean) · [Perfil en las cuatro aristas](Poisson/ResidualProfile.lean) · [Cota de masa](Poisson/ResidualMass.lean) · [Certificados de las dos cuerdas](Poisson/ClosureUpper.lean)

Con una segunda actividad $u=25/12$ y el mismo perfil residual, basta estudiar $0.53975\le D\le0.539759$. Certo-Math certifica el margen de la cuerda frente a la función afín inferior. Su exportación coincide con la declaración Lean y el verificador racional enumera los 105 perfectos en ambos extremos. En los dos extremos los márgenes superan $4\cdot10^{-7}$. Se obtiene la cota estricta $\mu<3.460241$. La prueba usa los tests perfectos a $21/10$ y $25/12$. [Refinamiento numérico](Poisson/ResidualTuning.lean)

Fijado el perfecto estándar $S$, los 60 perfectos sin aristas en $S$ forman dos clases según si al unirlos a $S$ se obtiene un ciclo de longitud ocho o dos ciclos de longitud cuatro. Aplicar actividades 1 y 3, respectivamente, da $\mathbb E|M\setminus S|\le652500/191419<3.409$. Como hay 24 aristas fuera de $S$, los déficits $1/7-p_e$ suman allí al menos $24/7-652500/191419=26556/1339933$. Con ello se excluye que una ley admisible concentre todo el déficit en un solo perfecto. La declaración Lean fija $S=\{01,23,45,67\}$ y la lectura para cualquier perfecto se obtiene por reetiquetado. [Obstrucción exterior](Poisson/ReleaseMass.lean)

La desigualdad entera que se promedia es $525+537r\le27\sum_{F\in C_8}2^{|M\cap F|}+\sum_{F\in C_{4,4}}4^{|M\cap F|}$, donde $r=|M\setminus S|$. Hay 48 tests en $C_8$ y 12 en $C_{4,4}$. Por ejemplo, para $M=\{06,12,37\}$ las dos sumas valen 78 y 30. Para $M=\{07,16,25,34\}$ valen 88 y 297. Ambos casos dan igualdad. El control independiente recorre los 764 emparejamientos parciales. [Verificador](scripts/check_sealed.py)

## Estabilidad y paso entre pivotes

Para pesos reales $p_e$ en $K_{2m}$, $m\ge2$, sea $\bar s=\sum_e p_e/(2m-1)$. El potencial $b_v=(\sum_{e\ni v} p_e-\bar s)/(2m-2)$ alcanza el mínimo en

$$
\operatorname{Var}_F\!\left(\sum_{e\in F}p_e\right)
=\frac{2m-2}{(2m-1)(2m-3)}\min_b\sum_{vw}(p_{vw}-b_v-b_w)^2 .
$$

La prueba da la identidad pitagórica frente a cualquier otro potencial. En $K_8$ el factor es $6/35$. En norma supremo, dos aristas incidentes de peso uno y el resto de peso cero dan puntuaciones en $[0,1]$, mientras que la mejor aproximación aditiva tiene error exactamente $1/3$. En esa norma, los resultados certificados en Lean acotan la constante entre $2/3$ y $5/6$. El [ledger de estabilidad](STABILITY_SUP.md) demuestra por dualidad de circuitos que su valor óptimo es $2/3$ para cada completo par desde seis vértices. Esa demostración superior se entrega como argumento matemático escrito. [Proyección y obstrucción](Poisson/ClosureStability.lean)

Para componer exponenciales en un proceso finito basta la no negatividad de los pesos iniciales. La recurrencia con transiciones y multiplicadores no negativos la propaga a cada etapa. La prueba conserva el requisito de que cada transición con probabilidad positiva respete el presupuesto disponible. Aplicar este resultado a todo el proceso de Tuza-split aún exige establecer ese presupuesto para el proceso concreto. [Composición adaptativa](Poisson/Adaptive.lean)

## Simplificación de las pruebas

Las tres demostraciones de cotas cuárticas comparten ahora `quartic_interval_bounds`. El lema reúne las cuerdas para $x^2$ y $x^4$ y la tangente cúbica, válida porque $(x-b)^2(x+2b)\ge0$ en $0\le x\le b$. Esto elimina tres usos de `nlinarith`. Los cinco módulos añadidos en esta revisión usan comparaciones lineales, identidades de anillo y desigualdades explícitas para su aritmética. La prueba de la nueva cota de masa también reutiliza la evaluación del perfil residual a cualquier actividad no negativa. [Lema común](Poisson/FinalNegative.lean) · [Comparación residual](Poisson/ResidualMass.lean)

## Estado de la entrega

El alcance del cierre es el paquete Lean de la rama privada. El manuscrito, la revisión humana y el envío a Palomar constituyen etapas posteriores. La [verificación](verification/build.txt) distingue las demostraciones de los huecos intencionales del archivo de enunciados. El [cotejo de los núcleos](verification/comparator.txt) y el [replay de Certo](verification/certo.txt) identifican los resultados reproducidos.
