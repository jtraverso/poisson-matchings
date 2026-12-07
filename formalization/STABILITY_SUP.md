# Estabilidad óptima de los pesos de los emparejamientos perfectos

**Estado.** Demostración matemática del ledger. El paquete Lean certifica el testigo inferior de $K_8$ mediante `eight_perfect_weight_stability_obstruction` y la cota superior constructiva $5/6$ mediante `perfect_weight_stability`. La cota superior óptima que se prueba aquí queda fuera de las declaraciones certificadas del paquete.

## Teorema

Sea $n$ par, $n\ge 2$, y sea $p:E(K_n)\to\mathbb R$. Para cada emparejamiento perfecto $F$ escribimos $p(F)=\sum_{e\in F}p_e$. Sean

$$
 W(p)=\max_F p(F)-\min_F p(F),\qquad
 D(p)=\min_{b\in\mathbb R^n}\max_{ij\in E(K_n)}|p_{ij}-b_i-b_j|.
$$

Para todo $n\ge6$ se tiene $D(p)\le W(p)/3$, y la constante $1/3$ es óptima para cada uno de esos órdenes. Por tanto, si todos los pesos perfectos están a distancia a lo sumo $\varepsilon$ de un centro común, existen potenciales con error por arista a lo sumo $2\varepsilon/3$. Este coeficiente también es óptimo tomando como centro el punto medio del intervalo de pesos perfectos. En $K_4$ la constante óptima respecto de $W$ es $1/4$. En $K_2$ siempre se tiene $D(p)=0$.

## 1. Reducción a los circuitos de incidencia

Sea $B$ la matriz de incidencia con dos unos en la columna de cada arista. La imagen de $B^\mathsf T$ es el espacio de pesos aditivos. Es un subespacio cerrado de dimensión finita, por lo que la mejor aproximación existe. La dualidad de la distancia a un subespacio da

$$
 D(p)=\max\{\langle z,p\rangle:Bz=0,\ \|z\|_1\le1\}.
$$

En efecto, cada vector dual factible anula los pesos aditivos, y Hölder acota su valor por $D(p)$. Para la otra desigualdad, la clase de $p$ en el cociente por los pesos aditivos tiene norma $D(p)$. Si la clase es distinta de cero, el funcional que toma ese valor en la clase y tiene norma uno sobre la recta que genera se extiende con la misma norma por Hahn–Banach. Compuesto con la proyección, es un funcional sobre el espacio de aristas de norma dual uno que anula la imagen de $B^\mathsf T$.

El máximo se alcanza en un vértice de ese politopo compacto. Si $D(p)>0$, tal vértice $z$ tiene norma uno. Sea $S=\operatorname{supp} z$. La restricción de $B$ a las columnas de $S$ tiene núcleo de dimensión uno. Si tuviera dimensión al menos dos, habría un vector no nulo $h$ de ese núcleo con $\sum_{e\in S}\operatorname{sgn}(z_e)h_e=0$. Para $t>0$ suficientemente pequeño, tanto $z+th$ como $z-th$ conservarían los signos en $S$ y la norma uno, contradiciendo que $z$ es un vértice. En particular ningún subconjunto propio de $S$ admite una dependencia, pues tendría que ser proporcional a $z$. Basta, así, acotar los vectores de núcleo sobre soportes mínimamente dependientes.

## 2. Clasificación y normalización

El grafo $H$ formado por las aristas de $S$ y sus extremos es conexo por minimalidad. Cada vértice tiene grado al menos dos, pues $Bz=0$ y las coordenadas de $z$ sobre $S$ son no nulas. Si $v=|V(H)|$, la incidencia tiene rango $v-1$ cuando $H$ es bipartito y $v$ en caso contrario. En efecto, una relación entre filas asigna valores $s_i$ con $s_i=-s_j$ en cada arista. Por conexidad, queda una dimensión de libertad en el caso bipartito, y un ciclo impar obliga a anular todo valor en el otro caso.

En el caso bipartito, la nulidad uno da $|S|=v$. El grado mínimo dos obliga a que $H$ sea un ciclo par simple. Su vector primitivo tiene signos alternos y módulo uno en todas sus aristas.

En el caso no bipartito, $|S|=v+1$, por lo que $\sum_i(\deg i-2)=2$. Si hay un vértice de grado cuatro, siguiendo las cadenas de vértices de grado dos se obtienen dos ciclos que se tocan únicamente en ese vértice. Si hay dos vértices de grado tres, las cadenas dan o bien tres caminos entre ambos, o bien un ciclo en cada extremo y un camino entre ellos. Tres caminos contienen un ciclo par formado por dos caminos de igual paridad. Tal ciclo daría una dependencia con soporte propio. Por la misma razón los dos ciclos de las otras configuraciones son impares.

Quedan dos ciclos impares de longitudes $a,b\ge3$, unidos por un camino de longitud $k\ge0$. El caso $k=0$ designa el vértice común. En cada ciclo los coeficientes del núcleo alternan salvo en el vértice de unión, donde llegan con el mismo signo. El balance en dicho vértice y en el camino muestra que el vector primitivo tiene módulo uno en ambos ciclos y módulo dos en cada arista del camino. Su norma es $a+b+2k$.

Esta clasificación también se obtiene de los circuitos de un grafo signado asignando signo negativo a todas las aristas. Véase Thomas Zaslavsky, *Signed Graphs and Geometry*, §§2.4 y 3.1. [Texto del autor](https://people.math.binghamton.edu/zaslav/Tpapers/sggm.pdf)

## 3. Comparación con la oscilación de los perfectos

En cualquier ciclo par simple $C$, los dos conjuntos alternos de aristas son emparejamientos que cubren los mismos vértices. Se completan con el mismo perfecto en el complemento, de cardinal par, que puede ser vacío. El vector alterno $g_C$ es pues la diferencia de dos indicadores de perfectos y satisface $|\langle g_C,p\rangle|\le W(p)$. Al normalizar por $|C|\ge4$, su contribución es a lo sumo $W(p)/4$.

Para los dos ciclos impares, sean $x,y$ los extremos del camino común $P$, admitiendo $x=y$ para $k=0$. Elíjanse vértices $u\ne x$, $v\ne y$, uno en cada ciclo, y añádase la arista $uv$, que existe por completitud. Los dos arcos de $u$ a $x$ tienen paridad opuesta, al igual que los dos arcos de $y$ a $v$. Emparejemos los arcos de forma que cada recorrido de $u$ a $v$ por un arco, $P$, y un arco, tenga longitud impar. Ambos recorridos junto con $uv$ forman ciclos pares simples.

Tomemos sus dos vectores alternos con signos opuestos en $uv$. La suma se anula en $uv$ y tiene módulo uno en cada arista de los dos ciclos impares originales, que aparece exactamente una vez. La suma está en el núcleo de $B$ y su soporte está contenido en $S$. Como el núcleo sobre $S$ tiene dimensión uno, la suma es, salvo signo, el vector primitivo descrito en §2. Así, dos diferencias de perfectos bastan incluso cuando el camino es largo. La contribución normalizada satisface

$$
 \frac{|\langle g,p\rangle|}{\|g\|_1}
   \le \frac{2W(p)}{a+b+2k}\le \frac{W(p)}{3}.
$$

Esto termina la prueba superior. Para $W(p)>0$, la igualdad $D(p)=W(p)/3$ equivale a la existencia de dos triángulos con un único vértice común cuyo vector primitivo $g$ satisface $|\langle g,p\rangle|=2W(p)$. En efecto, la igualdad exige $a=b=3$ y $k=0$, y tal vector proporciona directamente un test dual de norma uno tras dividir por seis.

## 4. Agudeza desde seis vértices

En $K_n$, con $n\ge6$ par, elijamos cinco vértices distintos $o,a,b,c,d$, y pongamos $p_{oa}=p_{ob}=1$ y cero en las otras aristas. Cada perfecto usa a lo sumo una arista marcada. Un perfecto que contiene $oa$ tiene peso uno y un perfecto que contiene $oc$ tiene peso cero. Ambos existen también en $K_6$, pues después de fijar esa arista quedan cuatro vértices que se emparejan. Así $W=1$.

Tomemos el vector $g$ que vale $+1$ en $oa,ob,cd$, $-1$ en $ab,oc,od$ y cero en las demás aristas. Se cumple $Bg=0$, $\|g\|_1=6$ y $\langle g,p\rangle=2$. Esto da $D(p)\ge1/3$. Un potencial óptimo explícito vale $1/2$ en $o$, $1/6$ en $a,b$ y $-1/6$ en los demás vértices. La distancia máxima es $1/3$. Con centro $1/2$ y radio $1/2$ se alcanza el cociente $2/3$ para cada $n\ge6$ par.

En $K_4$ sólo caben circuitos de tipo ciclo par, de modo que $D\le W/4$. Marcar una sola arista da $W=1$, y el vector alterno de un cuadrilátero que la contiene tiene producto escalar de módulo uno y norma cuatro. En $K_2$ su única arista admite siempre una representación aditiva.

Para el caso exacto $W=0$, la caracterización de los pesos aditivos en completos pares figura en el teorema 4.4(ii) de Ante Ćustić y Bettina Klinz, *The constant objective value property for combinatorial optimization problems*. [Texto de los autores](https://optimization-online.org/wp-content/uploads/2014/05/4364.pdf)
