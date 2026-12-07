# Cotas de Poisson para emparejamientos marcados y masa retenida óptima

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Preprint 1.0 · 7 de diciembre de 2026**  
**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)  
**Repositorio:** https://github.com/jtraverso/poisson-matchings

## Resumen {#resumen .unnumbered}

Para un emparejamiento perfecto uniforme de un grafo completo de orden par al menos cuatro, caracterizamos los conjuntos de aristas marcadas para los que todos los momentos de productos con actividades no negativas están acotados por los de recuentos de Poisson independientes con las mismas medias. La comparación se cumple exactamente cuando el conjunto marcado no contiene un emparejamiento perfecto. Al eliminar un vértice se obtiene un emparejamiento casi perfecto; un adelgazamiento independiente de sus aristas realiza marginales menores prescritos y conserva una cota superior de cola de tipo Poisson. Determinamos también el mayor tamaño esperado $\theta_r$ de un emparejamiento parcial de $K_{2r}$ sujeto a la comparación completa y a la condición de que todos los emparejamientos perfectos tengan el mismo número esperado de aciertos. Una ley óptima elimina como máximo una arista de un emparejamiento perfecto uniforme. Para cuatro vértices se tiene $\theta_2=3-\sqrt3$. En todos los órdenes pares mayores, tanto el óptimo como su único punto de tangencia positiva son trascendentes. En seis y ocho vértices las masas óptimas son aproximadamente $2.2645068827512$ y $3.2562632431107$. La probabilidad de conservar todas las aristas bajo la ley óptima es de orden $r^{-1/4}$.

**Clasificación de Matemáticas 2020 (MSC).** Primaria: 60C05, 05C70. Secundaria: 60E15, 11J81.

**Palabras clave.** Emparejamiento perfecto aleatorio, comparación de Poisson, número de emparejamiento, polinomio de aciertos, marginales exactos.

# Dos preguntas sobre un emparejamiento aleatorio

Fijemos un conjunto de aristas $H\subseteq E(G)$ antes de muestrear un emparejamiento $M$. Escribamos $p_e=\mathbb P(e\in M)$. Para actividades $a_e\ge0$, consideremos la desigualdad $$\mathcal T_H(a):=\mathbb E\!\prod_{e\in M\cap H}(1+a_e)
 \ \le\ \exp\!\left(\sum_{e\in H}p_ea_e\right).                  \tag{1}$$ El lado derecho es el mismo momento de producto para recuentos de Poisson independientes $Z_e$ con medias $p_e$, pues $\mathbb E(1+a_e)^{Z_e}=e^{p_ea_e}$. Denominaremos *comparación de Poisson* en $H$ a la validez de (1) para toda asignación $a$ no negativa. Tomar $a_e=e^{\lambda w_e}-1$ produce una cota de momentos exponenciales cuando $\lambda\ge0$.

Comencemos con $G=K_{2r}$ y un emparejamiento perfecto elegido uniformemente. ¿Qué conjuntos $H$ satisfacen (1)? La respuesta depende únicamente de si $H$ contiene un emparejamiento perfecto. Permitamos ahora que la ley de muestreo elija un emparejamiento parcial de $K_{2r}$. Para un emparejamiento perfecto fijo $F$, llamaremos $|M\cap F|$ al número de aciertos. ¿Cuánto puede valer $\mathbb E|M|$ si la comparación se cumple sobre todas las aristas y $\mathbb E|M\cap F|$ es la misma cantidad para todo $F$? Esta condición permite marginales distintos. Por ejemplo, elegir una sola arista uniformemente de una estrella da media $1/(2r-1)$ a cada prueba perfecta.

Las dos preguntas conducen a la misma prueba extremal. A actividad total fija, el mayor momento de producto de las leyes simétricas que estudiaremos se obtiene repartiendo la actividad por igual entre las aristas de un emparejamiento de tamaño máximo. Para un emparejamiento perfecto uniforme basta el coeficiente cuadrático; en el problema de retención ocurre lo mismo con cuatro vértices, mientras que desde seis vértices la prueba decisiva aparece a una actividad estrictamente positiva.

Haglund estudió los polinomios ponderados de aciertos en grafos no bipartitos [5] y, junto con Remmel, desarrolló la teoría de torres correspondiente a los emparejamientos perfectos [6]. Deng demostró límites conjuntos de Poisson para los aciertos en subgrafos marcados dispersos [4], y la versión para grafos de la desigualdad de Maclaurin de Nikiforov proporciona la cota extremal de sus coeficientes ponderados [7]. El Lema 2.1 ofrece una demostración breve en la forma que necesitamos. La concentración sobre el conjunto completo de aristas tiene otros antecedentes: Ben-Hamou y Salez demostraron una cota gaussiana de cola inferior para un emparejamiento uniforme ponderado [2, Lema 6.1], y la desigualdad de hafnianos de Roos [8, Corolario 2.1, (42)] da cotas de momentos exponenciales en ambas direcciones, con escala dos. La Sección 5 explica su relación con la comparación superior de escala uno sobre un conjunto marcado. Para puntos generales del politopo de emparejamientos, Chekuri, Vondrák y Zenklusen [3] obtienen concentración independiente de la dimensión mediante un redondeo que pasa de $x$ a marginales $(1-\delta)x$ para un $0<\delta<1$ fijo. El Corolario 2.3 identifica una región del completo impar donde una ley explícita realiza los marginales prescritos sin pérdida.

# Cuando el conjunto marcado no contiene un emparejamiento perfecto {#sec:support}

Para un conjunto de aristas $H$, sea $s=\nu(H)$ su número de emparejamiento, y definamos $A=\sum_{e\in H}a_e$. Escribamos $$W_j(a)=\sum_{\substack{J\subseteq H,\ |J|=j\\J\text{es un emparejamiento}}}\prod_{e\in J}a_e,\qquad W_0(a)=1.$$

::: {#lem:clique .lemma}
**Lema 2.1**. *Si $s\ge1$, entonces $W_j(a)\le\binom{s}{j}(A/s)^j$ para $0\le j\le s$. Asignar actividad $A/s$ a cada arista de cualquier emparejamiento de tamaño $s$ alcanza simultáneamente todas estas cotas.*
:::

::: proof
*Demostración.* Fijemos $j\ge1$. Si dos aristas incidentes $e,f$ tienen actividad positiva, ningún término de $W_j$ utiliza ambas. Manteniendo fijas las demás actividades, $W_j=C+c_ea_e+c_fa_f$. Concentramos toda la actividad $a_e+a_f$ en la arista cuyo coeficiente sea mayor. Esto preserva $A$, no disminuye $W_j$ y elimina una arista de actividad positiva. Al repetirlo, las actividades positivas quedan sobre un emparejamiento. Añadimos ceros para obtener un vector de longitud $s$. Su suma simétrica elemental de orden $j$ es, por la desigualdad de Maclaurin, a lo sumo $\binom{s}{j}(A/s)^j$. También podemos demostrar directamente esta última cota. Entre los vectores que maximizan la suma con total fijo, elegimos uno cuya suma de cuadrados sea mínima. Sustituir dos coordenadas desiguales por su promedio aumenta su producto y conserva su suma. La suma simétrica no disminuye, porque el coeficiente de ese producto es no negativo; en cambio, la suma de cuadrados disminuye estrictamente, contradicción. Por tanto, existe un máximo con todas las coordenadas iguales. Un emparejamiento de tamaño $s$ con pesos iguales realiza la igualdad simultánea indicada. ◻
:::

::: {#th:support .theorem}
**Teorema 2.2**. *Sean $r\ge2$ y $M$ un emparejamiento perfecto uniforme de $K_{2r}$. La comparación de Poisson se cumple en $H$ si y solo si $\nu(H)\le r-1$.*
:::

::: proof
*Demostración.* El compañero de cada vértice es uniforme entre los otros $2r-1$ vértices. Una vez prescrita una arista, el emparejamiento de los vértices restantes sigue siendo uniforme. Por ello, un conjunto fijado de $j$ aristas disjuntas aparece con probabilidad $D_j^{-1}$, donde $$D_0=1,\qquad D_j=\prod_{i=0}^{j-1}(2r-1-2i).$$ Desarrollando el producto y tomando esperanzas obtenemos $\mathcal T_H(a)=\sum_{j=0}^s W_j(a)/D_j$. Si $s=0$, la expresión vale uno. En caso contrario, el Lema 2.1 da el máximo exacto a actividad total $A$: $$\max\mathcal T_H(a)=\sum_{j=0}^{s}\binom{s}{j}\frac{(A/s)^j}{D_j}.       \tag{2}$$ Para $s\le r-1$ y $0\le i<s$ se cumple $(s-i)(2r-1)\le s(2r-1-2i)$, pues la diferencia entre el lado derecho y el izquierdo es $i(2r-1-2s)\ge0$. Multiplicar estas desigualdades acota el sumando de orden $j$ en (2) por $(A/(2r-1))^j/j!$. La suma demuestra (1).

Si $s=r$, tomamos un emparejamiento perfecto marcado y asignamos actividad $t$ a cada una de sus aristas. Los coeficientes constante y lineal de ambos lados coinciden. La diferencia de los coeficientes cuadráticos es $$\frac{\binom r2}{(2r-1)(2r-3)}-\frac{r^2}{2(2r-1)^2}
 =\frac{r}{2(2r-1)^2(2r-3)}>0.$$ En consecuencia, el polinomio excede a $e^{rt/(2r-1)}$ para valores positivos suficientemente pequeños de $t$. ◻
:::

::: {#cor:odd .corollary}
**Corolario 2.3**. *En $K_{2r-1}$ existe una ley sobre emparejamientos con marginales prescritos $0\le z_e\le 1/(2r-1)$ tal que, para todos $0\le w_e\le1$ y $\lambda\ge0$, $$\mathbb Ee^{\lambda X}\le\exp\!\bigl(\mu(e^\lambda-1)\bigr),
 \qquad X=\sum_{e\in M}w_e,\quad\mu=\sum_e z_e w_e .$$*
:::

::: proof
*Demostración.* Añadimos un vértice, elegimos un emparejamiento perfecto uniforme y eliminamos la arista incidente al vértice añadido. Cada arista original tiene marginal $p=1/(2r-1)$. Como ninguna de las aristas originales utiliza ese vértice, se aplica el Teorema 2.2. Conservamos cada arista superviviente independientemente con probabilidad $z_e/p$. Condicionando en el emparejamiento superviviente, la esperanza del producto sustituye $a_e$ por $(z_e/p)a_e$. Así, el emparejamiento adelgazado satisface (1) con marginales $z_e$. Sustituimos $a_e=e^{\lambda w_e}-1$ y aplicamos la cota por la cuerda $e^{\lambda w_e}-1\le w_e(e^\lambda-1)$. ◻
:::

Por ejemplo, dos aristas disjuntas de $K_5$ bajo la ley sin adelgazar tienen probabilidad conjunta $1/(5\cdot3)$ y marginal individual $1/5$. Asignar actividad $t$ a ambas produce $1+2t/5+t^2/15$, cuyo discriminante es $-8/75$. Por tanto, incluso este ejemplo de dos aristas presenta covarianza positiva y un polinomio de aciertos con ceros no reales, aunque satisface el Corolario 2.3.

## Otros dos criterios por rango

La prueba de los coeficientes también da fórmulas cerradas para dos modelos habituales de particiones. Para particiones uniformes de $qr$ vértices en $r$ bloques de tamaño $q$, con $q,r\ge2$, definamos $N_i=\binom{q(r-i)-1}{q-1}$ para $0\le i<r$. Para las transversales, tomemos una clase ancla y $h\ge1$ clases adicionales, todas de tamaño $n\ge2$, y elijamos independientemente una biyección uniforme del ancla a cada una de las otras clases. Aquí $N_i=(n-i)^h$ para $0\le i<n$. En ambos modelos, sea $s$ el número máximo de bloques marcados disjuntos dos a dos.

::: {#cor:part .corollary}
**Corolario 2.4**. *La comparación con marginal $1/N_0$ se cumple para toda actividad no negativa exactamente cuando $(s-1)N_0\le sN_1$. El umbral de rango es el menor entre $\lfloor N_0/(N_0-N_1)\rfloor$ y el rango máximo posible ($r$ para bloques, $n$ para transversales). Para dos clases transversales es $n$; para tres, $\lfloor n/2\rfloor$.*
:::

::: proof
*Demostración.* Después de prescribir $i$ bloques disjuntos, los compañeros de un vértice fijo restante constituyen una de las $N_i$ opciones equiprobables. La expansión de (2) tiene ahora denominadores $\prod_{i<j}N_i$. La demostración del Lema 2.1 utiliza solamente la disjunción, por lo que sigue siendo válida. La comparación cuadrática da la condición necesaria cuando $s\ge2$. Para demostrar la suficiencia observamos que las diferencias sucesivas $N_i-N_{i+1}$ son no crecientes en $i$. En el caso de bloques esto se deduce sumando la identidad de Pascal durante $q$ pasos, pues $\binom{k}{q-2}$ es no decreciente en $k$. Para las transversales basta que $x^h-(x-1)^h$ sea no decreciente para enteros positivos $x$. En consecuencia, $N_i\ge N_0-i(N_0-N_1)\ge(1-i/s)N_0$ cuando $s>0$. Multiplicamos como en el Teorema 2.2. Los casos $s=0,1$ se siguen directamente. Para tres clases, $h=2$ da $s\le n^2/(2n-1)$. Este cociente es $n/2+n/(4n-2)$ y su parte entera es $\lfloor n/2\rfloor$. ◻
:::

# Masa retenida óptima en un grafo completo par {#sec:mass}

Sea $r\ge2$, pongamos $B=2r-1$ y permitamos cualquier ley sobre emparejamientos parciales de $K_{2r}$. Su *masa* es $m=\mathbb E|M|=\sum_e p_e$. Una *prueba perfecta* es un emparejamiento perfecto $F$; su media es $s_F=\sum_{e\in F}p_e$. Una prueba uniforme contiene cada arista con probabilidad $1/B$, por lo que el promedio de las medias de prueba es $m/B$.

La condición de media común admite una descripción mediante potenciales de vértices. Se cumple exactamente cuando existen números reales $b_v$ tales que $p_{uv}=b_u+b_v$. En ese caso cada prueba perfecta tiene media $\sum_v b_v$. Para la recíproca, prolongamos dos emparejamientos distintos de cuatro vértices mediante el mismo emparejamiento de los vértices restantes. La igualdad de las medias de prueba obliga a que las dos sumas de esos cuatro vértices coincidan. Fijemos el vértice $1$. Para $i,j\ne1$ distintos, la identidad de los cuatro vértices hace que $p_{1i}+p_{1j}-p_{ij}$ sea independiente de $j$. Por simetría, también es independiente de $i$. Llamemos a ese valor $2b_1$ y definamos $b_i=p_{1i}-b_1$. Los números obtenidos dan la representación requerida.

Para $r-1\le m\le r$, escribimos $d=r-m$, el número esperado de aristas eliminadas por la construcción que sigue. Con $D_j$ como en la Sección 2, definamos $$H_{r,m}(t)=\sum_{j=0}^r
 \frac{d\binom{r-1}{j}+(1-d)\binom{r}{j}}{D_j}\,t^j .
 \tag{3}$$ Adoptamos la convención $\binom{k}{j}=0$ cuando $j>k$.

::: {#th:mass .theorem}
**Teorema 3.1**. *Para $r-1\le m\le r$, son equivalentes las siguientes afirmaciones.*

1.  *Una ley de masa $m$ satisface la comparación de Poisson en $E(K_{2r})$ y todas sus pruebas perfectas tienen la misma media.*

2.  *$H_{r,m}(t)\le e^{mt/B}$ para todo $t\ge0$.*

3.  *La siguiente ley satisface la comparación de Poisson: se elige un emparejamiento perfecto uniforme; con probabilidad $d$ se elimina uniformemente una de sus $r$ aristas y, en el caso restante, se conservan todas.*

*Entre todas las leyes con medias de prueba comunes y comparación de Poisson, la mayor masa es un número $\theta_r\in(r-1,r)$. La ley de la parte 3 lo alcanza y cada arista tiene marginal $\theta_r/(rB)$.*
:::

::: proof
*Demostración.* Elegimos una prueba perfecta $F$ uniformemente e independientemente de $M$. Condicionando en un emparejamiento de tamaño $k$, la probabilidad de que $F$ contenga cualesquiera $j$ aristas fijadas de aquel es $1/D_j$. Al desarrollar el producto obtenemos $$\mathbb E_F(1+t)^{|M\cap F|}=\sum_{j=0}^r\binom{k}{j}\frac{t^j}{D_j}.
 \tag{4}$$ Para $j\ge1$, las diferencias sucesivas de $\binom{k}{j}$ son $\binom{k}{j-1}$ y son no decrecientes en $k$. Por tanto, la recta que une sus valores en $r-1$ y $r$ queda por debajo del valor de la función en todo entero $0\le k\le r$. Al promediar esta cota afín inferior en $k=|M|$ obtenemos el numerador de (3); si $j=0$ hay igualdad. En la parte 1, asignar actividad $t$ a $F$ y cero al resto acota la transformada por $e^{s_Ft}$. Ese valor es $e^{mt/B}$ para todas las pruebas. Al promediar se obtiene la parte 2.

La ley de la parte 3 tiene masa $m$ y marginal $m/(rB)$ por arista. La probabilidad de que sobrevivan $j$ aristas disjuntas prescritas es $(1-jd/r)/D_j$: condicionando en su presencia antes de eliminar una arista, la eliminación afecta a una de ellas con probabilidad $j/r$. Para actividades de suma $A$, desarrollamos la transformada como la suma de los $W_j(a)$ multiplicados por estas probabilidades no negativas. El Lema 2.1 muestra que la actividad $t=A/r$ sobre una prueba perfecta maximiza todos los términos. La transformada resultante es $H_{r,m}(t)$ y su cota de comparación es $e^{mt/B}$. Esto demuestra la parte 3 a partir de la 2; los marginales uniformes dan después la parte 1.

Las desigualdades escalares definen un subconjunto cerrado de $[r-1,r]$. La factibilidad es monótona hacia abajo: basta conservar cada arista de una ley factible independientemente con probabilidad $m'/m$. La esperanza condicional escala todas las actividades por $m'/m$, y todas las medias de prueba se escalan por el mismo factor. En $m=r-1$, el numerador de (3) es $\binom{r-1}{j}$. Para $2\le j\le r-1$, el coeficiente queda estrictamente por debajo de $((r-1)/B)^j/j!$ por la comparación de productos del Teorema 2.2; si $j=r$, vale cero. Las desigualdades estrictas, que son finitas para $2\le j\le r$, persisten si $m$ supera ligeramente $r-1$. Los coeficientes constante y lineal coinciden idénticamente. En $m=r$ falla la comparación cuadrática por el mismo teorema. Así, el intervalo cerrado de factibilidad tiene su extremo derecho estrictamente entre $r-1$ y $r$. Como todo emparejamiento contiene a lo sumo $r$ aristas, ese extremo es el óptimo global. ◻
:::

El adelgazamiento independiente de las aristas de un emparejamiento perfecto uniforme con probabilidades de retención fijadas $u_e$ tiene masa máxima $r-1$. La sustitución de $u_ea_e$ recorre todas las actividades no negativas en el soporte de $u$. Por el Teorema 2.2, ese soporte debe tener número de emparejamiento a lo sumo $r-1$. Asignar $u_e=0$ a las aristas incidentes a un vértice fijo y $u_e=1$ al resto alcanza $r-1$. Sin ninguna de las condiciones de media común ni tope marginal, un emparejamiento perfecto fijo alcanza $r$, pues $1+a_e\le e^{a_e}$. Bajo un tope marginal solamente, la Sección 3.2 da una cota superior estricta en ocho vértices.

## Cuando la cota cuadrática es estricta {#sec-general-contact}

::: {#th-general-contact .theorem}
**Teorema 3.2**. *Para cuatro vértices, $\theta_2=3-\sqrt3$, y la desigualdad escalar óptima es estricta para $t>0$. Para todo $r\ge3$ existe exactamente un $t_r>0$ tal que $H_{r,\theta_r}(t_r)=e^{\theta_rt_r/B}$. Las curvas son tangentes allí. Tanto $\theta_r$ como $t_r$ son trascendentes. Definiendo $$q_r=r-1+\frac{1}{2+\sqrt{2+1/(r-1)}},$$ la comparación de los coeficientes cuadráticos da $\theta_r\le q_r$, con desigualdad estricta para todo $r\ge3$.*
:::

::: proof
*Demostración.* Pongamos $\rho=m/B$. Escribamos $f_j=j![t^j]H_{r,m}$, donde $[t^j]$ significa extracción de coeficientes, y definamos $f_{r+1}=0$. Si $d<1$, todos los $f_j$ con $j\le r$ son positivos. A partir de (3) obtenemos $$\frac{f_{j+1}}{f_j}=
 \frac{(r-j)(r-(j+1)d)}{(B-2j)(r-jd)}
 \qquad(0\le j<r).$$ La derivada de $R_m(t)=e^{-\rho t}H_{r,m}(t)$ es $e^{-\rho t}$ multiplicado por un polinomio cuyo coeficiente de grado $j$ es $(f_{j+1}-\rho f_j)/j!$. Su término constante se anula. Para $1\le j<r$, al eliminar el denominador positivo $B(B-2j)(r-jd)$ en $f_{j+1}/f_j-\rho$ se obtiene $jG_d(j)$, donde $$G_d(j)=r-Bd^2-d+j\,d(2d-1).$$ El último coeficiente, el de grado $r$, es $-\rho f_r/r!<0$.

La comparación cuadrática exige $G_d(1)=r-2d-(2r-3)d^2\le0$. Esta expresión decrece estrictamente desde un valor positivo en $d=1/2$ hasta uno negativo en $d=1$. Su cero es $d_q=r-q_r$. Para $r=2$, el polinomio tiene grado dos, por lo que basta comparar su coeficiente cuadrático con el de la exponencial. La sustitución da $\theta_2=3-\sqrt3$. En la igualdad, la exponencial aún tiene términos positivos de grado tres o mayor. Para $r\ge3$, cuando $d=d_q$, el coeficiente de grado uno de la derivada se anula, pero $G_{d_q}(2)=d_q(2d_q-1)>0$. Por tanto, $R_m(t)>1$ para valores positivos suficientemente pequeños de $t$ cuando $m=q_r$. Por continuidad y cierre del conjunto factible, $\theta_r<q_r$.

En $m=\theta_r$ la derivada es estrictamente negativa para valores positivos de $t$ suficientemente pequeños, pues $G_d(1)<0$. Esto sigue siendo cierto en un intervalo común $(0,\varepsilon)$ para masas próximas a $\theta_r$: dividimos $e^{\rho t}R_m'(t)$ por $t$ y usamos la continuidad en $(\theta_r,0)$. Además, $R_m(t)\to0$ uniformemente cuando $t\to\infty$ para esas masas, ya que los coeficientes del polinomio están acotados y $\rho$ está separado de cero. Tomamos una sucesión de masas no factibles que decrecen hacia $\theta_r$. En cada una existe un punto donde $R_m>1$. Todos esos puntos pertenecen a un subintervalo compacto fijo de $(0,\infty)$. Por factibilidad y continuidad, una subsucesión convergente proporciona $t_r>0$ tal que $R_{\theta_r}(t_r)=1$. Se trata de un máximo, así que la derivada se anula.

En esta masa $d>d_q>1/2$, por lo que $G_d(j)$ crece con $j$. Los coeficientes de $e^{\rho t}R_m'(t)/t$, ordenados por grado creciente y omitiendo los nulos, pueden cambiar de signo a lo sumo dos veces: empiezan negativos, pueden hacerse positivos y terminan negativos. Por la regla de los signos de Descartes, el polinomio tiene como máximo dos raíces positivas, contadas con multiplicidad. Como la curva desciende primero por debajo de uno y vuelve a uno, existe un punto crítico estrictamente entre $0$ y $t_r$. Esas dos raíces distintas agotan el límite de Descartes. Un segundo contacto positivo también sería un punto crítico, mientras que el mínimo anterior tiene valor estrictamente inferior a uno. Esto demuestra la unicidad.

Por último, definimos $S(m,t)=\partial_t H_{r,m}(t)-(m/B)H_{r,m}(t)$. Es un polinomio con coeficientes racionales. En $m=\theta_r$ su coeficiente principal en $t$ es $-\rho f_r/r!\ne0$. Para $t>0$ fijo es cuadrático en $m$, con coeficiente principal $-(\partial_m H_{r,m}(t))/B<0$: el coeficiente de $m$ en $H_{r,m}(t)$ es $\sum_{j=1}^r\binom{r-1}{j-1}t^j/D_j$. Como $S(\theta_r,t_r)=0$, si una de las coordenadas fuera algebraica, también lo sería la otra. En consecuencia, $\theta_rt_r/B$ sería un número algebraico no nulo cuya exponencial $H_{r,\theta_r}(t_r)$ también sería algebraica, en contradicción con el teorema de Hermite--Lindemann [9, cap. 1, §3, p. 6]. ◻
:::

El exceso $x_r=\theta_r-(r-1)$ es la probabilidad de que la ley óptima del Teorema 3.1 conserve sus $r$ aristas.

::: {#cor-asym .corollary}
**Corolario 3.3**. *Para todo $r\ge2$, $$x_r\ge\max\left\{\frac1{6\sqrt r},\frac1{32r^{1/4}}\right\}.$$ Si $r\ge5$, además, $$x_r\le\frac43\sqrt{\frac{4\sqrt r+1}{r+1}}.$$ En particular, $x_r=\Theta(r^{-1/4})$.*
:::

::: proof
*Demostración.* Para $m=r-1+x$, ponemos $d=1-x$, $\rho=m/(2r-1)$ y $a_j=f_j/\rho^j$. Para $0\le j\le r$, la fórmula de los coeficientes del Teorema 3.2 da $$a_j=\left(1-\frac{jd}{r}\right)\gamma^j
       \prod_{i=r-j+1}^r\frac{2i}{2i-1},
 \qquad \gamma=\frac{2r-1}{2(r-d)}.$$ Definimos $a_j=0$ para $j>r$. Si $Y$ tiene distribución de Poisson con media $\lambda=\rho t$, entonces $e^{-\rho t}H_{r,m}(t)=\mathbb Ea_Y$. Por consiguiente, $m$ es factible exactamente cuando $\mathbb Ea_Y\le1$ para todo $\lambda\ge0$.

Para la cota superior, tomamos $x=x_r$. Tenemos $1-jd/r\ge x_r$ y $\gamma\ge1$, ya que $d>1/2$. La desigualdad $(2i/(2i-1))^2\ge(i+1)/i$, multiplicada sobre los índices pertinentes, da $a_j\ge x_r\sqrt{(r+1)/(r-j+1)}$. En $\lambda=r-2\sqrt r>0$, la desigualdad de Chebyshev proporciona $\mathbb P(|Y-\lambda|<2\sqrt r)\ge1-\lambda/(4r)\ge3/4$. En este suceso, $r-4\sqrt r<Y<r$. Su contribución a $\mathbb Ea_Y\le1$ demuestra la cota superior.

Para obtener la primera cota inferior, tomamos $x=1/(6\sqrt r)$. Entonces $a_0=a_1=1$. Si $1\le j<r$, el signo de $a_{j+1}-a_j$ coincide con el de $G_d(j)$, que crece con $j$ cuando $d>1/2$. En consecuencia, el mayor coeficiente normalizado es $\max(a_0,a_r)$. Como $\gamma\le1+1/(2(r-1))$, tenemos $\gamma^r\le e$. El producto que comienza en $i=1$ es a lo sumo $2\sqrt r$: el primer factor vale dos y $(2i/(2i-1))^2\le i/(i-1)$ para $i\ge2$. Por ello, $a_r\le 2ex\sqrt r=e/3<1$. Queda probada la factibilidad para todo $r\ge2$.

Para la segunda cota inferior, el caso $r<512$ se deduce de la primera porque $r^{1/4}<5$. Supongamos $r\ge512$ y tomemos $x=1/(32r^{1/4})$, de modo que $d>9/10$. Los índices pequeños ya satisfacen $a_j\le1$ cuando $j<3r/4$. En efecto, $G_d(3r/4)=r(1-d^2/2-3d/4)+d^2-d<0$. Para $3r/4\le j\le r$, escribimos $k=r-j$ y afirmamos que $$a_j\le\frac34+\frac{10}3 x\sqrt{\frac{r}{k+1}}.$$ Para comprobarlo, separamos $1-jd/r=k/r+xj/r$. Si $k\ge1$, el producto es a lo sumo $\sqrt{r/k}$ por la misma cota telescópica. La contribución de $k/r$ no supera $e^{sr/(2(r-1))}\sqrt{1-s}$, donde $s=j/r$. Esta función es decreciente en $3/4\le s<1$ y, por tanto, no supera $e^{192/511}/2<3/4$. Cuando $k=0$, esa contribución es nula. Para todo $k\ge0$, el producto es a lo sumo $2\sqrt{r/(k+1)}$; esto también cubre $k=0$, comprobado antes. Como $\gamma^j\le e^{256/511}<5/3$, la contribución de $xj/r$ proporciona la desigualdad anunciada. Ambas cotas numéricas para las exponenciales se deducen de $e^v\le 1+v+v^2/(2(1-v/3))$ si $0\le v<3$, comparando con una serie geométrica.

Un coeficiente individual próximo a $j=r$ puede superar uno. Para promediar estos coeficientes, definimos $w_k=\mathbb P(Y=r-k)$ para $0\le k\le r/4$ y cero en los demás casos. Si $j\ge3r/4$, la probabilidad puntual de Poisson $\mathbb P(Y=j)$, considerada como función de $\lambda$, alcanza su máximo en $\lambda=j$. La cota inferior de Stirling [11] $j!\ge\sqrt{2\pi j}(j/e)^j$ da entonces $w_k\le \beta=r^{-1/2}$. Definimos $V_k=\sum_{i=0}^k w_i$ y $V_{-1}=0$. Puesto que $V_k\le(k+1)\beta$, $$\frac{w_k}{\sqrt{k+1}}
 =\frac{\sqrt{V_k}+\sqrt{V_{k-1}}}{\sqrt{k+1}}
   (\sqrt{V_k}-\sqrt{V_{k-1}})
 \le2\sqrt\beta\,(\sqrt{V_k}-\sqrt{V_{k-1}}).$$ El lado derecho telescopa. Como $\sum_k w_k\le1$, la suma del lado izquierdo es a lo sumo $2\sqrt\beta=2r^{-1/4}$. Por ello, el segundo término de la cota para $a_j$ contribuye como máximo $(20/3)xr^{1/4}=5/24$ a la esperanza.

En $\lambda_0=7r/8$, Chebyshev da $\mathbb P(3r/4\le Y\le r)\ge1-56/r\ge7/8$. Para $\lambda\ge\lambda_0$, la probabilidad de $Y\ge3r/4$ solo puede aumentar: basta sumar una variable de Poisson independiente con media $\lambda-\lambda_0$. Como $a_j=0$ por encima de $r$, las cotas obtenidas dan $\mathbb Ea_Y-1\le-(1/4)(7/8)+5/24=-1/96$.

En $\lambda_0$ se obtiene la misma desigualdad incluso si descartamos los términos negativos por encima de $r$, pues el intervalo $[3r/4,r]$ tiene por sí solo probabilidad al menos $7/8$. En particular, $\sum_{j=0}^r(a_j-1)\lambda_0^j/j!<0$. Para $0<\lambda<\lambda_0$, esta suma sigue siendo no positiva. En efecto, la sucesión finita $a_0,\ldots,a_r$ es primero no creciente y después no decreciente, como se desprende del signo de $G_d(j)$. Si aparece un coeficiente positivo $a_j-1$, sea $j_0$ su primer índice. Multiplicar cada término por $(\lambda/\lambda_0)^j$ multiplica los términos no positivos con $j<j_0$ por un factor al menos igual a $(\lambda/\lambda_0)^{j_0}$, y cada término positivo por un factor a lo sumo igual a ese valor. Si no hay coeficientes positivos, la conclusión es inmediata. Al reincorporar los términos de índice mayor que $r$ obtenemos $\mathbb Ea_Y\le1$. Para $\lambda=0$ hay igualdad. Esto prueba la factibilidad y la segunda cota inferior. ◻
:::

Al multiplicar por $r^{1/4}$, la cota inferior es al menos $1/32$ y la superior tiende a $8/3$. Sigue abierto determinar si $r^{1/4}x_r$ tiene límite.

## Medias de prueba desiguales en ocho vértices {#sec:capped}

En $K_8$, el tope marginal $p_e\le1/7$ sigue imponiendo $m<3.460241$ aunque las medias de prueba puedan ser distintas. Para verlo, supongamos $m\ge m_0=3.460241$ y conservemos cada arista del emparejamiento elegido, independientemente, con probabilidad $m_0/m$. La ley resultante tiene masa $m_0$ y sigue satisfaciendo el tope y la comparación de Poisson. Definimos sus déficits por $\delta_e=1/7-p_e$; su suma es $\Delta=4-m_0=0.539759$. Promediamos las pruebas perfectas sobre $F$ uniforme con actividad $t=25/12$. La cota inferior binomial de la demostración del Teorema 3.1 vale antes de utilizar la hipótesis de media común. Así, $$H_{4,m_0}(t)\le e^{4t/7}\mathbb E_F\exp\!\left(-t\sum_{e\in F}\delta_e\right).$$ La esperanza es convexa en el vector de déficits, de modo que alcanza su máximo en un vértice de la caja cortada por la restricción de suma. Si dos coordenadas estuvieran estrictamente entre sus extremos, podríamos perturbarlas en sentidos opuestos. Por tanto, en un vértice tres déficits valen $1/7$, uno vale $\Delta-3/7$ y los demás se anulan. La esperanza se maximiza al colocar los cuatro déficits positivos en aristas disjuntas. En efecto, pongamos $w_e=1-e^{-t\delta_e}$ y sea $C_j$ la suma de los productos de $w_e$ sobre los subconjuntos de $j$ aristas que contienen al menos dos aristas incidentes. Al desarrollar $\mathbb E_F\prod_{e\in F}(1-w_e)$, trasladar los pesos a cuatro aristas disjuntas produce la ganancia $C_2/35-C_3/105+C_4/105$. Cada terna de aristas con una intersección contiene un par de aristas incidentes, cada par pertenece a dos ternas, y $w_e\le1$; por ello, $C_3\le2C_2$.

La configuración disjunta tiene tres déficits completos y un déficit residual. Toda prueba que contiene tres de esas aristas también contiene la cuarta, por lo que existe exactamente una prueba que contiene las cuatro. Para un par fijado, dos de los tres emparejamientos de los otros cuatro vértices evitan las otras dos aristas. Para una arista fijada, inclusión--exclusión da $15-3\cdot3+3-1=8$ pruebas que evitan las otras tres. Entre las pruebas que contienen exactamente dos, seis contienen dos déficits completos y otras seis contienen el déficit residual y uno completo. Otras 24 contienen solo un déficit completo, ocho contienen solo el residual y 60 evitan los cuatro. Con $\alpha=e^{-t/7}$ y $\beta=e^{-t(\Delta-3/7)}$, los recuentos dan $$e^{4t/7}\frac{\alpha^3\beta+6\alpha^2+6\alpha\beta+24\alpha+8\beta+60}{105}
 <\frac{1505981-482225\Delta}{435456}-4\cdot10^{-7}
 =H_{4,m_0}(t)-4\cdot10^{-7}.$$ Esto contradice el promedio de las pruebas. La desigualdad estricta se obtiene sustituyendo la exponencial positiva por $T_{14}(4t/7)$ y las dos exponenciales decrecientes por $1/S_{14}(t/7)$ y $1/S_{14}(t(\Delta-3/7))$, mediante las cotas racionales de Taylor de la Sección 4. El punto de igualdad de esta envolvente para una sola actividad es aproximadamente $m=3.4602400615266592$, por lo que la cota racional indicada está cerca del límite de esta prueba específica. No es el valor exacto del óptimo acotado, que sigue abierto.

# Los contactos en seis y ocho vértices {#sec:contact}

En seis vértices, la prueba escalar es cúbica: $$H_{3,m}(t)=1+\frac{m}{5}t+\frac{2m-3}{15}t^2+\frac{m-2}{15}t^3 .$$ El Teorema 3.2 establece la existencia y unicidad de su contacto positivo en el óptimo. Para localizarlo, multiplicamos la derivada de $e^{-mt/5}H_{3,m}(t)$ por $75e^{mt/5}/t$, si $t>0$. Obtenemos $$Q^{(3)}_m(t)=-3m^2+20m-30+(-2m^2+18m-30)t-m(m-2)t^2.$$ Para $2.264\le m\le2.265$, la sustitución directa en $0,1/2,3/5$ da los signos $-,+,-$. Podemos comprobar los extremos respecto de $m$ porque $\partial_m Q^{(3)}_m(t)>0$ en esos tres argumentos: su término constante es $20-6m$, el lineal es $(18-4m)t$ y el cuadrático es $(2-2m)t^2$. El término constante ya supera la posible contribución negativa para $0\le t\le3/5$. Así, la raíz mayor $b_m$ pertenece a $(1/2,3/5)$ y constituye el único máximo local positivo de la curva normalizada. La factibilidad equivale a $H_{3,m}(b_m)\le e^{mb_m/5}$.

Para encerrar el contacto, definimos $$\ell_3=2.264506882751159879826397660778600671,\quad u_3=\ell_3+10^{-36}.$$ Con $m=\ell_3,u_3$, efectuamos 160 pasos de bisección a partir de $(1/2,3/5)$ para la raíz mayor de $Q^{(3)}_m$, obteniendo $\alpha_m<b_m<\beta_m$. Usamos la suma de Taylor $S_N(x)=\sum_{j=0}^N x^j/j!$ y la cota superior $T_N(x)=S_N(x)+x^{N+1}/((N+1)!(1-x/(N+2)))$. Esta última se deduce de acotar las razones entre términos consecutivos después del primero omitido y se aplica si $0\le x<N+2$. Para $N=42$, las comparaciones racionales dan $$S_{42}(\ell_3\alpha_{\ell_3}/5)-H_{3,\ell_3}(\beta_{\ell_3})>10^{-40},\qquad
 H_{3,u_3}(\alpha_{u_3})-T_{42}(u_3\beta_{u_3}/5)>10^{-40}.$$ Ambas funciones crecen con el argumento de la raíz. Por tanto, $\ell_3<\theta_3<u_3$: la primera comparación estricta persiste para masas cercanas, por continuidad de la raíz simple mayor, y la segunda excluye $u_3$. Si $z=0.567078289836022917756530768538$, los signos de $Q^{(3)}_m$ en $z$ y $z+10^{-30}$ son, respectivamente, positivo y negativo en todo $[\ell_3,u_3]$. Estas dos pruebas sitúan $t_3$ estrictamente entre esos extremos. El Apéndice A indica cómo ejecutar las comparaciones.

La Tabla 1 compara los tres órdenes pares más pequeños. Los decimales se redondean a seis cifras.

| Grafo | Masa óptima $\theta_r$ | Cota cuadrática $q_r$ | Contacto positivo $t_r$ |
|---|---:|---:|---:|
| $K_4$ | $3-\sqrt3$ | $3-\sqrt3$ | ninguno |
| $K_6$ | $2.264507$ | $2.279241$ | $0.567078$ |
| $K_8$ | $3.256263$ | $3.283485$ | $1.581110$ |

Ocho vértices dan el primer caso cuártico. Lo usamos para describir cómo calcular la masa óptima con precisión arbitraria. En el resto de la sección escribimos $\theta=\theta_4$, $t_*=t_4$ y $H_m=H_{4,m}$, de modo que $$H_m(t)=1+\frac{mt}{7}+\frac{(3m-6)t^2}{35}
                +\frac{(3m-8)t^3}{105}+\frac{(m-3)t^4}{105}.          \tag{5}$$

::: {#th:contact .theorem}
**Teorema 4.1**. *La masa óptima $\theta=\theta_4$ del Teorema 3.1 y un único $t_*>0$ satisfacen $$H_\theta(t_*)=e^{\theta t_*/7},\qquad
 H'_\theta(t_*)=(\theta/7)e^{\theta t_*/7}.                         \tag{6}$$ La prima indica derivación respecto de $t$. Las cotas racionales de ambas coordenadas son $$\begin{split}
3.256263243110&\le\theta<3.256263243111,\\
1.581109654113&\le t_*\le1.581109654177.
\end{split}$$ Los dos números son trascendentes.*
:::

::: proof
*Demostración.* *Los posibles puntos de contacto.* Escribimos $H_m=1+h_1t+h_2t^2+h_3t^3+h_4t^4$, con $h_1=m/7$ y los otros coeficientes dados por (5). Sea $R_m(t)=e^{-h_1t}H_m(t)$. Al derivar obtenemos $R_m'(t)=t e^{-h_1t}Q_m(t)$, donde $$Q_m(t)=(2h_2-h_1^2)+(3h_3-h_1h_2)t+(4h_4-h_1h_3)t^2-h_1h_4t^3.$$ Sea $I=[L,U]$ el intervalo cerrado cuyos extremos son las cotas de masa mostradas. Los signos siguientes valen en todo $I$. Cada número de la tabla representa un racional exacto.

| $t$ | $-1$ | $0$ | $0.81868$ | $0.81869$ | $1.581109654113$ | $1.581109654177$ |
|---|---:|---:|---:|---:|---:|---:|
| signo de $Q_m(t)$ | $+$ | $-$ | $-$ | $+$ | $+$ | $-$ |

Para comprobar los seis signos, calculamos $v_0=Q_L(t)$, $v_1=Q_{(L+U)/2}(t)$ y $v_2=Q_U(t)$ en cada valor de $t$ de la tabla. El polinomio cuadrático en $m$ tiene coeficientes de Bernstein $v_0,\,2v_1-(v_0+v_2)/2,\,v_2$ en $I$. Los tres tienen el signo indicado. La base de Bernstein consta de $(1-x)^2,2x(1-x),x^2$ para $0\le x\le1$, lo que prueba el signo en todo $I$. Por consiguiente, el cúbico tiene exactamente tres raíces simples, una en cada intervalo donde cambia de signo. La raíz positiva menor es un mínimo de $R_m$; la mayor, que denotamos por $b_m$, es un máximo. Desde $R_m(0)=1$, la función primero decrece, después crece y finalmente decrece hasta cero. En consecuencia, $m\in I$ es factible exactamente cuando $R_m(b_m)\le1$.

*Aislamiento de la masa.* Para $m=L,U$, bisecamos 32 veces el intervalo de la raíz mayor de la tabla, conservando extremos consecutivos $u,v$ con $Q_m(u)>0>Q_m(v)$. Usamos las mismas cotas racionales para la exponencial que en seis vértices. Con $N=20$, la sustitución directa da $$S_{20}(Lu/7)-H_L(v)>10^{-13},\qquad
 H_U(u)-T_{20}(Uv/7)>4\cdot10^{-14},$$ para los intervalos de $L$ y $U$, respectivamente. Como $H_m$ y la exponencial son crecientes en $t\ge0$ en todo el intervalo de masas, estas comparaciones estrictas sitúan $R_L(b_L)$ por debajo de uno y $R_U(b_U)$ por encima de uno. Esto demuestra las cotas indicadas para $\theta$. El Apéndice A identifica los programas que reproducen las operaciones racionales de esta sección. Por el Teorema 3.2, la curva óptima tiene un único contacto positivo; en este intervalo debe producirse en la raíz estacionaria mayor $b_\theta$. La Figura 1 muestra cómo cambia el máximo cuando la masa atraviesa $\theta$.

*Eliminación de la exponencial.* En el punto estacionario, $H'_m-(m/7)H_m=0$. Al multiplicar por $-735/t$ obtenemos la ecuación polinómica $P(m,t)=0$, donde $$\begin{aligned}
 P(m,t)&=C_2(t)m^2-C_1(t)m+C_0(t),\\
 C_2(t)&=t^3+3t^2+9t+15,\qquad C_1(t)=3(t^3+12t^2+27t+42),\\
 C_0(t)&=84(t^2+2t+3).
\end{aligned}$$ El Teorema 3.2 demuestra la trascendencia de ambas coordenadas. La ecuación explícita $P(m,t)=0$ también permite calcularlas. ◻
:::

![El eje vertical representa $10^4(e^{-mt/7}H_m(t)-1)$ y el horizontal, la actividad de prueba $t$. La comparación exige que la curva permanezca sobre el eje o por debajo de él. Para $m=\theta$ toca cero por segunda vez en $t_*$. Al aumentar la masa a $m=3.257$, la desigualdad falla cerca de ese punto.](contact.png){#fig:contact width=".79\\linewidth"}

## Una iteración exacta para el umbral {#sec:iteration}

La demostración proporciona dos procedimientos para calcular $\theta$. El primero construye dos sucesiones racionales cuya separación se conoce en cada paso. Comenzamos con $(\ell_0,u_0)=(L,U)$ del Teorema 4.1. Dados $(\ell_n,u_n)$, ponemos $h=(\ell_n+u_n)/2$ y aislamos la raíz positiva mayor $b_h$ de $Q_h$ usando las dos últimas entradas de la tabla de signos. Si $H_h(b_h)\le e^{hb_h/7}$, tomamos $(\ell_{n+1},u_{n+1})=(h,u_n)$; en caso contrario, tomamos $(\ell_n,h)$. La prueba del Teorema 4.1 identifica el primer caso con $h\le\theta$. Por inducción, ambos extremos encierran $\theta$ en cada paso y $$u_n-\ell_n=10^{-12}2^{-n},\qquad
 \theta=\lim_{n\to\infty}\ell_n=\lim_{n\to\infty}u_n .$$ Cada signo puede decidirse con precisión finita. Si el punto medio racional es $h$, la raíz cúbica positiva $b_h$ es algebraica. Los valores $H_h(b_h)$ y $e^{hb_h/7}$ son algebraico y trascendente, respectivamente. Al refinar sus intervalos racionales, necesariamente se separan después de un número finito de pasos.

Para evaluar numéricamente con mayor rapidez, podemos eliminar primero la variable de masa. Cerca del contacto aislado, ponemos $$m(t)=\frac{2C_0(t)}{C_1(t)+\sqrt{C_1(t)^2-4C_2(t)C_0(t)}},
 \qquad R(t)=H_{m(t)}(t)e^{-tm(t)/7}.$$ La fracción representa la raíz menor de $P(m,t)=0$, escrita así para evitar restar números cercanos. En $3.256\le m\le3.257$ y $1.581\le t\le1.582$, la sustitución da $P_m<-90$ y $P_t>9/10$. En este rectángulo, $C_2>0$ y $P_m<0$ seleccionan la raíz menor. Los signos $P(3.256,1.581)>0>P(3.257,1.582)$, junto con $P_t>0$, muestran un cambio de signo en $m$ para todo $t$ del intervalo señalado. La derivación allí da $$m'(t)=-P_t/P_m,\qquad
 R'(t)=e^{-tm/7}m'(t)\bigl(tC_2(t)/105-tH_m(t)/7\bigr).$$ Los términos que contienen $\partial_t H_m-(m/7)H_m$ se cancelan por estacionariedad. El programa numérico comienza en $791/500$ y aplica los pasos de Newton $t\gets t+(1-R(t))/R'(t)$.

La siguiente comprobación hace que las cifras publicadas no dependan de la precisión de la implementación de Newton. Ponemos $F(m,t)=(H_m(t)-e^{mt/7},-P(m,t)/735)$ y $J=\left(\begin{smallmatrix}7&0\\443&-506\end{smallmatrix}\right)$. En el rectángulo cerrado de contacto del Teorema 4.1, la evaluación por intervalos racionales da $\sup\|I-J\,DF\|_\infty<1/10$. Si $x_0$ es un punto aproximado del rectángulo y $x$ el contacto conocido, aplicamos la desigualdad del valor medio a $y\mapsto y-JF(y)$ sobre el segmento entre ambos. Como $F(x)=0$, obtenemos $$\|x-x_0\|_\infty\le\tfrac{10}{9}\|JF(x_0)\|_\infty.$$ Al evaluar el residuo con las cotas racionales de Taylor anteriores, las cifras, redondeadas aquí a 24 decimales, son $$\theta\approx3.256263243110708124369221,\qquad
 t_*\approx1.581109654157750614150659 .$$ La misma comprobación del residuo proporciona intervalos racionales de anchura $10^{-105}$ para los dos números. La demostración de optimalidad solo utiliza los rectángulos racionales más amplios del Teorema 4.1.

# Una comparación para la cola inferior {#sec:tail}

Para comparar con el Corolario 2.3, volvemos a tomar $M$ como emparejamiento perfecto uniforme de $K_{2r}$. Asignamos a cada arista un peso $w_e\in[0,1]$, definimos $X=\sum_{e\in M}w_e$ y escribimos $\mu=\mathbb EX$. La siguiente estimación con factor dos también se deduce del resultado de Roos [8]. Incluimos una prueba directa porque el origen de la constante puede observarse ya en cuatro vértices.

::: {#lem:tail .lemma}
**Lema 5.1**. *Para $s\ge0$ tenemos $\mathbb Ee^{-sX}\le\exp\bigl((\mu/2)(e^{-2s}-1)\bigr)$. En particular, si $0\le q\le1$, $$\mathbb P(X\le q\mu)\le\exp\!\bigl(-\tfrac\mu2(1-q+q\log q)\bigr),$$ con la convención $0\log0=0$. Esto da $\mathbb P(X=0)\le e^{-\mu/2}$.*
:::

::: proof
*Demostración.* Fijamos $e=uv$. Si $M$ contiene $e$, conservamos $M$. En caso contrario, supongamos que contiene $ux$ y $vy$. Sustituimos estas dos aristas por $uv$ y $xy$. Cada emparejamiento perfecto que contiene $e$ tiene $1+2(r-1)$ preimágenes: él mismo y las dos maneras de volver a conectar $u,v$ con cada una de sus otras aristas. Por tanto, la salida tiene la ley de $M$ condicionada a $e\in M$. Su puntuación es como máximo $X+2$. Para $s\ge0$ se obtiene $$\mathbb E[e^{-sX}\mid e\in M]\ge e^{-2s}\mathbb Ee^{-sX}.$$ Multiplicamos por $w_ep_e$ y sumamos sobre $e$. Si $\mathcal L(s)=\mathbb Ee^{-sX}$, el resultado es $-\mathcal L'(s)\ge\mu e^{-2s}\mathcal L(s)$. Integramos $(\log\mathcal L)'\le-\mu e^{-2s}$ entre 0 y $s$, usando $\mathcal L(0)=1$, y obtenemos la primera desigualdad. La desigualdad de Markov da $\mathbb P(X\le q\mu)\le e^{sq\mu}\mathcal L(s)$. Elegimos $s=-(\log q)/2$ si $0<q\le1$ y hacemos $s\to\infty$ cuando $q=0$. ◻
:::

Ghosh y Goldstein [10] desarrollaron estimaciones de concentración a partir de acoplamientos por sesgo de tamaño acotado. El intercambio anterior realiza el acoplamiento acotado utilizado por Arratia y Baxendale [1, Proposición 4.1]. La cota gaussiana de Ben-Hamou y Salez corresponde a utilizar $1-q+q\log q\ge(1-q)^2/2$. Para una segunda derivación, el hafniano de una matriz simétrica $Z$ es la suma de $\prod_{e\in M}Z_e$ sobre los emparejamientos perfectos. Si $Z_e=e^{\lambda w_e}$, dividir por el número de emparejamientos perfectos da $\mathbb Ee^{\lambda X}$. Roos acota esta cantidad por $(\operatorname{avg}_e e^{2\lambda w_e})^{r/2}$. Puesto que $\operatorname{avg}_e w_e=\mu/r$, una desigualdad de cuerdas seguida de $1+x\le e^x$ da $$\mathbb Ee^{\lambda X}\le\bigl(1+(\mu/r)(e^{2\lambda}-1)\bigr)^{r/2}
    \le\exp\!\bigl((\mu/2)(e^{2\lambda}-1)\bigr)
 \qquad(\lambda\in\mathbb R).$$ Si $\lambda>0$, el criterio de soporte del Teorema 2.2 indica exactamente cuándo vale la comparación de productos con factor uno (1) y marginales originales. Para la ley sin adelgazar del Corolario 2.3, asignamos peso cero a cada arista incidente al vértice añadido. El Lema 5.1 proporciona entonces la cota de cola inferior de la misma puntuación cuya cola superior controla el Corolario 2.3.

# Apéndice A. Guía de la prueba formal {#sec:formal}

Toda ley sobre emparejamientos de un grafo finito tiene soporte finito, por lo que el modelo formal trabaja directamente en un espacio de probabilidad finito. Representa un emparejamiento perfecto uniforme como imagen de un emparejamiento fijo mediante una permutación uniforme. La declaración `equipartition_pushforward_uniform` demuestra que cada emparejamiento tiene el mismo número de preimágenes. Los teoremas de optimalidad en seis y ocho vértices abarcan leyes arbitrarias con medias comunes en las pruebas perfectas. Lean también verifica el criterio escalar general y la obstrucción cuadrática estricta. El Corolario 3.3, incluidas ambas cotas finitas y el orden $r^{-1/4}$, está formalizado para el óptimo sobre todas las leyes admisibles. La demostración de unicidad y trascendencia de la Sección 3.1 vale para todo $r\ge3$; el paquete certifica estas dos conclusiones para $r=3,4$. Salvo que se indique otro espacio de nombres, las declaraciones siguientes pertenecen a `PoissonRoute`.

Para cada declaración, la entrada $\mathcal A$ de la última columna denota la salida exacta de `#print axioms`: `[propext, Classical.choice, Quot.sound]`. El archivo complementario contiene los informes individuales del núcleo y las instrucciones para reproducirlos.

::: center
  Enunciado                                             Declaraciones Lean                                                                                                   Axiomas
  ----------------------------------------------------- ----------------------------------------------------------------------------------------------------------------- --------------
  Emparejamiento uniforme                               `equipartition_pushforward_uniform`                                                                                $\mathcal A$
  Máximo con actividad total fija                       `PoissonMatching.weighted_clique_bound`, `attain_profile`                                                          $\mathcal A$
  Emparejamientos pares e impares                       `perfect_pairing_poisson_iff_no_marked_perfect`, `odd_exact_rounding`, `weighted_positive_test`                    $\mathcal A$
  Modelos de particiones                                `equipartition_floor_iff`, `transversal_poisson_rank_iff`, `three_classes_half_iff`                                $\mathcal A$
  Representación mediante vértices                      `perfect_weight_constant_iff_vertex_potentials`                                                                    $\mathcal A$
  Óptimo de seis vértices                               `six_common_mean_mass_iff`, `six_common_mean_optimum_contact`, `six_threshold_contact_precision`                   $\mathcal A$
  Criterio general de masa                              `general_common_mean_mass_iff`, `general_common_mean_optimum`                                                      $\mathcal A$
  Prueba de cuatro vértices y cota cuadrática general   `four_layer_optimal_mass`, `layer_mass_lt_quadratic_bound`                                                         $\mathcal A$
  Cotas de rango finito y orden asintótico              `common_mean_gain_bounds`, `common_mean_gain_order`                                                                $\mathcal A$
  Promedios de pruebas perfectas                        `uniform_test_binomial_moment_partial`, `eight_common_test_mean`, `eight_common_mean_ray`                          $\mathcal A$
  Criterio cuártico y optimizador                       `eight_uniform_mass_criterion`, `eight_layer_poisson_iff`, `eight_common_mean_optimum_contact`                     $\mathcal A$
  Contacto, trascendencia e iteración                   `eight_threshold_contact_transcendental`, `eight_common_mean_bisection`, `eight_rational_stationary_separation`    $\mathcal A$
  Medias desiguales con tope                            `eight_capped_mass_residual_tuned`                                                                                 $\mathcal A$
  Comparación inferior                                  `perfect_weight_lower_laplace`, `perfect_weight_lower_chernoff`, `perfect_weight_zero_score_bound`                 $\mathcal A$
:::

El suplemento contiene cuatro programas en Python que usan la biblioteca estándar para los cálculos de la Sección 4. En seis vértices, `supplements/k6/verify.py` comprueba los 76 emparejamientos parciales frente a las 15 pruebas perfectas, los dos signos de la comparación en el máximo y los intervalos de contacto. Para ocho vértices hay tres programas. `scripts/check_sealed.py` comprueba los signos; en `supplements/common-mean/`, `bisect.py` calcula los intervalos anidados de masa y `verify.py` certifica los dos intervalos de 105 cifras mediante una cota del residuo.

La estimación de una actividad de la Sección 3.2 se comprueba con `supplements/capped/verify.py`. El teorema de Lean de la tabla prueba la cota también bajo la hipótesis más débil de conocer solamente las pruebas en $21/10$ y $25/12$.

El proyecto Lean reproducible se distribuye en el repositorio oficial bajo `formalization/` y como archivo adicional `poisson-matchings-proof.zip` del release. Sus instrucciones principales describen la compilación, las comprobaciones racionales exactas y la salida por declaración de `verification/appendix-axioms.txt`. No se importan ni la formalización anterior del autor sobre el teorema de Baranyai ni su formalización del politopo de emparejamientos de Edmonds; ambas se describen en el registro de procedencia del release. El paquete utiliza Lean 4.35.0-rc3 y la revisión de Mathlib `c55e6e786f49`, fijada íntegramente en `lake-manifest.json`. La prueba de Hermite--Lindemann utilizada aquí es `Complex.transcendental_exp`. Los dos archivos locales de Lindemann adaptan *AlgebraicPart* y *Basic* de Mathlib, procedentes del [commit upstream 5c8ad5696097](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c) (pull request 28013). Un archivo local de compatibilidad aporta los lemas auxiliares para la revisión fijada, y la auditoría del núcleo cubre también esas dependencias.

## Agradecimientos {#agradecimientos .unnumbered}

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales {#uso-de-inteligencia-artificial-y-herramientas-computacionales .unnumbered}

Lean verifica las declaraciones enumeradas en el Apéndice A, mientras que [Certo-Math 0.40.0](https://pypi.org/project/certo-math/0.40.0/) verifica ocho certificados de desigualdades lineales. Cada certificado contiene multiplicadores racionales que combinan las desigualdades especificadas para obtener la cota afirmada. Lean demuestra independientemente las cotas en el desarrollo formal; reproducir los certificados proporciona una segunda comprobación aritmética. ChatGPT/Codex (OpenAI) ayudó a desarrollar y comprobar los argumentos, a elaborar la formalización en Lean y a preparar el manuscrito. Claude Opus 5.5 (Anthropic) colaboró en la revisión matemática y editorial, incluidos los cálculos numéricos. El autor sigue siendo responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.


## Referencias

1. R. Arratia and P. Baxendale. Bounded size bias coupling: a Gamma function bound, and universal Dickman-function behavior. *Probability Theory and Related Fields* **162** (2015), 411--429. [DOI](https://doi.org/10.1007/s00440-014-0572-x).

2. A. Ben-Hamou and J. Salez. Cutoff for nonbacktracking random walks on sparse random graphs. *Annals of Probability* **45** (2017), 1752--1770. [Author version](https://arxiv.org/abs/1504.02429).

3. C. Chekuri, J. Vondrák, and R. Zenklusen. Multi-budgeted matchings and matroid intersection via dependent rounding. *Proceedings of the Twenty-Second Annual ACM--SIAM Symposium on Discrete Algorithms* (2011), 1080--1097. [DOI](https://doi.org/10.1137/1.9781611973082.82).

4. B. Deng. Deranged perfect matchings on complete graph and balanced complete $r$-partite graph. [arXiv:2505.13799v3](https://arxiv.org/abs/2505.13799v3), 2026.

5. J. Haglund. Further investigations involving rook polynomials with only real zeros. *European Journal of Combinatorics* **21** (2000), 1017--1037. [DOI](https://doi.org/10.1006/eujc.2000.0422).

6. J. Haglund and J. B. Remmel. Rook theory for perfect matchings. *Advances in Applied Mathematics* **27** (2001), 438--481. [DOI](https://doi.org/10.1006/aama.2001.0744).

7. V. Nikiforov. An extension of Maclaurin's inequality. [arXiv:math/0608199](https://arxiv.org/abs/math/0608199), revised 2013.

8. B. Roos. New inequalities for permanents and hafnians and some generalizations. *Linear and Multilinear Algebra* **73** (2025), 1634--1667. [DOI](https://doi.org/10.1080/03081087.2024.2436061).

9. A. Baker. *Transcendental Number Theory*. Cambridge University Press, 1975. [DOI](https://doi.org/10.1017/CBO9780511565977).

10. S. Ghosh and L. Goldstein. Concentration of measures via size-biased couplings. *Probability Theory and Related Fields* **149** (2011), 271--278. [DOI](https://doi.org/10.1007/s00440-009-0253-3).

11. H. Robbins. A remark on Stirling's formula. *American Mathematical Monthly* **62** (1955), 26--29. [DOI](https://doi.org/10.2307/2308012).