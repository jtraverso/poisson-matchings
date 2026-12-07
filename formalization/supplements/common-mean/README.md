# Valor óptimo con media común en K₈

Sea $M$ un emparejamiento parcial aleatorio de $K_8$ y sea $p_e=\mathbb P(e\in M)$. La admisibilidad exige $\mathbb E\prod_{e\in M}(1+a_e)\le \exp(\sum_e p_ea_e)$ para toda elección de actividades $a_e\ge0$. Supongamos que $\sum_{e\in F}p_e$ es el mismo número para los 105 emparejamientos perfectos $F$. El máximo de $\mathbb E|M|$ entre todas las leyes admisibles de media común es el número trascendente

$$
\theta=3.25626324311070812436922148262911302642432247872314\ldots
$$

El óptimo se alcanza sorteando un perfecto uniforme, conservándolo completo con probabilidad $\theta-3$ y borrándole una arista uniforme con probabilidad $4-\theta$. Cada arista tiene marginal $\theta/28<1/7$. El teorema de optimalidad admite marginales individuales arbitrarios; imponer además $p_e\le1/7$ da el mismo máximo porque el optimizador satisface ese tope. Toda ley finita que alcanza el óptimo tiene al menos una probabilidad de resultado trascendente, pues la masa esperada es una combinación entera de esas probabilidades. Cuando la media del test puede depender del perfecto, el valor óptimo con tope $1/7$ sigue abierto. [Máximo sobre todas las leyes de media común](../../Poisson/NoteTheorems.lean) · [Criterio escalar](../../Poisson/FinalConstruction.lean)

## Caracterización exacta en una variable

Escribamos
$$
H_m(t)=1+\frac{mt}{7}+\frac{(3m-6)t^2}{35}+\frac{(3m-8)t^3}{105}+\frac{(m-3)t^4}{105}.
$$
El teorema de contacto proporciona $t_*>0$ con $H_\theta(t_*)=e^{\theta t_*/7}$ y $\partial_t H_\theta(t_*)=(\theta/7)e^{\theta t_*/7}$. Al eliminar la exponencial obtenemos $P(\theta,t_*)=0$, donde
$$
P(m,t)=-\frac{735}{t}\bigl(\partial_t H_m(t)-(m/7)H_m(t)\bigr)=U(t)m^2-V(t)m+W(t)
$$
y
$$
U=t^3+3t^2+9t+15,\qquad V=3(t^3+12t^2+27t+42),\qquad W=84(t^2+2t+3).
$$
Para $1.581\le t\le1.582$, definimos
$$
m(t)=\frac{V-\sqrt{V^2-4UW}}{2U}.
$$
Entonces **$t_*$ es la única raíz en ese intervalo** de $H_{m(t)}(t)e^{-m(t)t/7}=1$, y **$\theta=m(t_*)$**. [Contacto certificado en Lean](../../Poisson/Contact.lean)

En efecto, en $[3.256,3.257]\times[1.581,1.582]$ el verificador racional da $P_m<-90$ y $P_t>9/10$. En las esquinas, $P(3.256,1.581)>0>P(3.257,1.582)$. Luego para cada $t$ hay una raíz en el intervalo de masas. Como $U>0$ y $P_m<0$, es la raíz menor. Su derivada $-P_t/P_m$ es estrictamente positiva. A lo largo de esa rama, la derivada del perfil exponencialmente normalizado es
$$
e^{-m(t)t/7}m'(t)\left(\partial_m H_m(t)-\frac{t}{7}H_m(t)\right).
$$
El paréntesis multiplicado por $735/t^2$ vale $(3-m)t^3+(15-3m)t^2+(39-9m)t+63-15m$ y supera 40 en toda la caja. Por tanto el perfil es estrictamente creciente. El contacto cuya existencia garantiza Lean está en el interior de la caja y proporciona la raíz.

## Bisección racional certificada

Se inicia con el intervalo de masas $[3.256263243110,3.256263243111]$. Dado su punto medio $h$, se toma la única raíz $b_h$ de $P(h,t)=0$ en $[1.581109654113,1.581109654177]$. Se conserva la mitad derecha si $H_h(b_h)\le\exp(hb_h/7)$ y la izquierda en caso contrario. La raíz es algebraica y positiva para cada $h$ racional del intervalo. Por Hermite–Lindemann, el valor de la exponencial es trascendente, así que aproximaciones racionales sucesivas permiten decidir el signo en un número finito de pasos.

Tras $n$ pasos, ambos extremos encierran $\theta$ y su distancia es exactamente $10^{-12}2^{-n}$. Ambos convergen a $\theta$. Lean prueba la equivalencia del test en la raíz con la viabilidad, la anchura exacta y los dos límites. Desde este directorio, `python3 bisect.py --steps 25` imprime los extremos y la anchura como fracciones. La prueba cruzada `python3 ../../scripts/check_note_bisection.py` verifica, para 0, 25 y 100 pasos, que el intervalo contiene el certificado independiente de 105 decimales. [Formalización](../../Poisson/NoteBisection.lean) · [Bisección](bisect.py) · [Prueba cruzada](../../scripts/check_note_bisection.py)

## Iteración de Newton

Sea $R(t)=e^{-tm(t)/7}H_{m(t)}(t)$. El resultado anterior da la representación exacta
$$
t_0=\frac{791}{500},\qquad t_{n+1}=t_n+\frac{1-R(t_n)}{R'(t_n)},\qquad \theta=\lim_{n\to\infty}m(t_n).
$$
Sólo se requieren operaciones aritméticas, una raíz cuadrada y la exponencial para cada paso. En efecto, para $m=m(t)$ y $P(m,t)=Um^2-Vm+W$ tenemos
$$
m'=-P_t/P_m,\qquad
R'=e^{-mt/7}m'\left(\frac{tU}{105}-\frac{t H_m(t)}{7}\right).
$$
La caracterización de $\theta$ como límite difiere de una identidad cerrada en términos de $\pi$ o $e$. La trascendencia por sí sola deja abierta la existencia de tal identidad.

En $J=[1.581,1.582]$, el verificador comprueba con racionales $0<m'<1/40$, $\inf_J R'>0$, $\inf_J R''>0$ y $\sup_J R''<8\inf_J R'$. Para ello usa $m''=-(P_{tt}+2P_{mt}m'+P_{mm}(m')^2)/P_m$. Como $R$ es creciente y convexa, la tangente a su gráfica en $t_n\ge t_*$ corta el nivel uno en $[t_*,t_n]$. Los iterados permanecen en $J$ y decrecen a $t_*$. La fórmula de Taylor en $t_n$ da
$$
0\le t_{n+1}-t_*\le 4(t_n-t_*)^2.
$$
Usando $t_0-t_*<10^{-3}$ y la cota de $m'$, se obtiene para todo $n\ge0$
$$
0\le m(t_n)-\theta<\frac{1}{160\,250^{2^n}}.
$$
Tras cuatro pasos el error es menor que $10^{-40}$, y tras seis es menor que $10^{-155}$. Estas cotas se refieren a la iteración matemática exacta. El programa también verifica el error del cálculo decimal por medio del residuo racional descrito más abajo.

## Trascendencia

Si $\theta$ fuera algebraico, $P(\theta,t)=0$ sería una ecuación polinómica en $t$ sobre los algebraicos, con coeficiente cúbico $\theta(\theta-3)>0$. En consecuencia $t_*$ sería algebraico. Recíprocamente, si $t_*$ fuera algebraico, la cuadrática en $m$ y $U(t_*)>0$ harían algebraico a $\theta$. En cualquiera de los dos casos, $\alpha=\theta t_*/7$ sería algebraico y distinto de cero. Hermite–Lindemann implica que $e^\alpha$ es trascendente, mientras que $H_\theta(t_*)$ sería algebraico. La igualdad de contacto descarta ambos supuestos. [Enunciado de Hermite–Lindemann](https://encyclopediaofmath.org/wiki/Lindemann_theorem)

## Certificado racional de los decimales

El certificado parte de la caja de existencia de la versión Lean `a34057a`. Usa $F=(H-e^{mt/7},-P/735)$ y $A=\left(\begin{smallmatrix}7&0\\443&-506\end{smallmatrix}\right)$. Por aritmética de intervalos racionales, $L=\sup\|I-A\,DF\|_\infty<1/10$ en la caja original. Si $x_0$ es el centro numérico propuesto y $x$ el contacto, la desigualdad del valor medio aplicada a $y\mapsto y-AF(y)$ da
$$
\|x-x_0\|_\infty\le \frac{\|AF(x_0)\|_\infty}{1-L}.
$$
Los términos de Taylor de la exponencial son positivos y el resto se acota por una serie geométrica. La iteración decimal propone $x_0$. Aritmética racional exacta verifica que el intervalo de error de cada coordenada queda estrictamente entre dos múltiplos consecutivos de $10^{-105}$. Los extremos inferiores son

```text
θ   3.256263243110708124369221482629113026424322478723144660593560541472726247568580844636942391508742977761046
t*  1.581109654157750614150658525788967852457624032567870317892261551229180158326647702234421127520456103104917
```

En ambos casos el extremo superior es el decimal mostrado más $10^{-105}$. Se reproduce con Python estándar mediante `python3 verify.py`. La opción `--digits` selecciona la precisión. La comprobación del residuo usa aritmética racional. Lean certifica la optimalidad, el contacto, la trascendencia de ambas coordenadas y la convergencia de la bisección. El argumento de convergencia cuadrática de Newton se detalla arriba y sus desigualdades numéricas se comprueban con el verificador racional. [Verificador](verify.py) · [Trascendencia en Lean](../../Poisson/ContactTranscendence.lean) · [Bisección en Lean](../../Poisson/NoteBisection.lean)
