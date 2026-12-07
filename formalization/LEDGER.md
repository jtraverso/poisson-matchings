# Ruta candidata matemática · Umbrales de Poisson

**Juan Pablo Traverso · expediente previo al manuscrito · 7 de diciembre de 2026.** Este ledger fija los cuantificadores y el criterio de cierre antes de desarrollar Lean. El estado de la verificación formal se lleva por separado en CHECKPOINT.md.

## Objeto y criterio de cierre

Para una muestra uniforme finita M de objetos compatibles, una familia marcada H y actividades reales a_e ≥ 0 nulas fuera de H, escribimos Z(a)=E∏_{e∈M}(1+a_e), A=Σ_e a_e y p=Pr(e∈M). Se pide Z(a)≤exp(pA) para **toda** actividad admisible. La sustitución a_e=exp(h_e)−1 da la transformada exponencial en el ortante positivo. Se acepta H vacío, donde Z=1. El rango s de H es el máximo número de objetos de H disjuntos entre sí. Para los criterios con divisiones se trata aparte s=0.

| Hito | Enunciado que debe demostrarse | Dependencias |
|---|---|---|
| L1 | El reetiquetado uniforme de una clase fija induce la ley uniforme sobre su órbita. En orden impar 2R+1, la órbita de una ronda cíclica comprende todos los casi perfectos, con 2^R R! permutaciones por fibra. | Conteo de biyecciones |
| L2 | Para objetos compatibles con probabilidades de inclusión α_r dependientes sólo del tamaño r, Z(a)=Σ_r α_r W_r(a), donde W_r suma productos sobre familias disjuntas marcadas de tamaño r. | Producto finito, intercambio de sumas |
| L3 | A suma de actividades fija, el máximo de Z es P_s(A)=Σ_{r=0}^s binom(s,r)(A/s)^r α_r. Lo alcanza un peso constante sobre una familia disjunta máxima. | L2, Maclaurin en el grafo de disjunción |
| L4 | En una equipartición uniforme de N=qm vértices en bloques de tamaño q, α_r=1/(B₀⋯B_{r−1}), B_i=binom(N−iq−1,q−1). Para s>0 y q,m≥2, la cota vale si y sólo si (s−1)B₀≤sB₁. | L2, L3, conteo de bloques, L6 |
| L5 | Para q clases de n vértices y q−1 permutaciones independientes uniformes, α_r=1/(n)_r^{q−1}. Para q,n≥2 y s>0, la cota vale si y sólo si (s−1)n^{q−1}≤s(n−1)^{q−1}. | L2, L3, conteo de inyecciones, L6 |
| L6 | Un perfil positivo B_i de pérdidas decrecientes B_i−B_{i+1} lleva la prueba de segundo orden a todos los coeficientes. Si falla la comparación de orden dos, falla la comparación de transformadas para alguna actividad positiva. | Productos finitos y exponencial cerca de cero |
| L7 | En un casi perfecto uniforme de K_t impar, p=1/t y toda prueba pasa. La retención independiente con probabilidad z_e/p da marginales z y preserva la cota a esas medias. Si b≤p, se alcanza la masa óptima Σb. | L4 con un vértice dummy, adelgazamiento |
| L8 | En K₈ con b_e=1/7, toda ley de masa óptima 4 contiene perfectos con probabilidad uno y tiene marginales 1/7. Existe un perfecto fijo F cuya segunda factorial excede (EX)². El exceso medio en F es 4/245. | Doble conteo, L6 |
| L9 | El completo par con ley perfecta satisface el criterio precisamente en soportes sin perfecto (orden ≥4). La igualdad en L3, cuando A>0, s≥2 y α₂>0, equivale a soporte positivo multipartito completo equilibrado en el grafo de disjunción. | L3–L4, igualdad de Motzkin–Straus |

## Demostraciones de referencia

**L1.** Si dos resultados están relacionados por g, la aplicación σ↦gσ es una biyección entre las fibras del mapa órbita σ↦σM₀. Para un casi perfecto hay un único vértice libre, R! formas de permutar los pares y dos orientaciones independientes en cada par. Para una equipartición, el estabilizador tiene (q!)^m m! elementos. En K₅, dos aristas de la misma ronda cíclica se eligen juntas con probabilidad 1/5, frente a 1/15 después de uniformizar.

**L2–L3.** Expandir ∏_{e∈M}(1+a_e) da una suma sobre los subconjuntos contenidos en M. Promediar produce los coeficientes α_r. En el grafo cuyos vértices son objetos de H y cuyas aristas representan disjunción, W_r es el polinomio ponderado de cliques r. La desigualdad de Nikiforov es W_r≤binom(s,r)(A/s)^r. El mismo s-emparejamiento con actividades A/s satura simultáneamente todos los órdenes. Para una prueba directa del máximo basta fusionar dos vértices de soporte no adyacentes en el extremo del segmento que maximiza el polinomio multiafín y repetir hasta obtener una clique. En una clique las simétricas elementales aumentan al equilibrar las actividades.

**L4–L6.** Condicionado a i bloques prescritos, hay B_i posibles bloques equiprobables que contienen un vértice fijo restante. Las pérdidas B_i−B_{i+1} son decrecientes. En efecto, binom(x,k)−binom(x−q,k) es la suma de q coeficientes consecutivos de orden k−1 por Pascal. En el modelo transversal se sustituye B_i por (n−i)^{q−1}; las diferencias consecutivas de potencias son crecientes en su argumento. Telescopar da B_i≥B₀−i(B₀−B₁). Bajo (s−1)B₀≤sB₁ se sigue (s−i)B₀≤sB_i. El producto para 0≤i<r≤s da (s)_r α_r ≤ (s/B₀)^r y la serie exponencial da la suficiencia. Para la necesidad se colocan actividades iguales u en s objetos disjuntos. La transformada tiene términos 1+spu+binom(s,2)α₂u²+O(u³), frente a 1+spu+(sp)²u²/2+O(u³). Si falla el criterio, su diferencia es positiva para u>0 pequeño. Para s=1 la comparación es 1+x≤exp(x).

**L7.** Añadir un vértice a K_t identifica el casi perfecto con un perfecto en K_{t+1} y deja sin marcar las aristas del dummy. Ningún soporte así puede contener un perfecto del grafo ampliado. Condicionar a la muestra y tomar esperanzas sobre las retenciones independientes cambia cada actividad a_e por (z_e/p)a_e. La esperanza de la cardinalidad es Σz. Para b≤p, z=b satura cualquier cota primal de masa.

**L8.** En K₈ hay 28 aristas y el perfecto uniforme realiza las 28 marginales 1/7. La masa esperada máxima es 4. Saturar la suma fuerza cada marginal y la cardinalidad de cada resultado de probabilidad positiva. Para todo F fijo, EX=4/7. Condicionando en cualquier M perfecto, para F uniforme se tiene E_F(X)_2=4·3/(7·5)=12/35. Existe F fijo con exceso al menos 12/35−16/49=4/245. El test a_e=u·1_{e∈F} contradice la cota mediante L6.

**L9.** Para q=2 se tiene B₀=2m−1, B₁=2m−3; el criterio equivale a s≤m−1. Para la igualdad en L3, el término cuadrático con α₂>0 obliga a igualdad en Motzkin–Straus. En el soporte positivo se obtienen s partes completas entre sí, cada una de masa A/s, condición que a su vez satura todos los órdenes. Si los objetos son aristas de un grafo simple, dentro de cada parte forman una estrella o un triángulo y partes distintas son disjuntas en vértices.

## Controles de frontera

Con N=12 y q=3, B₀=55 y B₁=28, de modo que s=2 pasa y s=3 falla. En el transversal de tres clases, el criterio equivale a s≤⌊n/2⌋. Una ronda cíclica de K₅ da varianza 16/25 para un test de media 2/5. En K₈ el exceso 4/245 concierne a cualquier ley óptima, incluso sesgada. Las fuentes primarias para el paso extremal y el conteo de impactos son [Nikiforov](https://arxiv.org/abs/math/0608199) y [Haglund–Remmel](https://doi.org/10.1006/aama.2001.0744).

## Criterio de envío

Los enunciados públicos deben cuantificar la ley finita efectiva, los pesos reales y el soporte, en las dos direcciones de los criterios. La aceptación de una desigualdad aritmética de coeficientes no verifica por sí sola L4 o L5. Un cierre requiere compilación con la versión fijada, impresión de axiomas de los enunciados públicos, y trazabilidad desde cada hito hasta su declaración. Alcance de este expediente: ruta y formalización. El manuscrito queda para después de ese cierre.
