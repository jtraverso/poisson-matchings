# Poisson bounds for marked matchings and the optimal retained mass

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Preprint 1.0 · December 7, 2026**  
**DOI:** [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)  
**Repository:** https://github.com/jtraverso/poisson-matchings

## Abstract {#abstract .unnumbered}

For a uniform perfect matching of a complete graph of even order at least four, we characterize the marked edge sets on which all nonnegative product moments are bounded by those of independent Poisson counts with the same means. The comparison holds exactly when the marked set contains no perfect matching. Removing one vertex gives an almost-perfect matching. Independent thinning of its edges realizes prescribed smaller marginals with a Poisson upper tail. We also determine the largest expected size $\theta_r$ of a partial matching on $K_{2r}$ under the full comparison and the assumption that all perfect matchings have the same expected number of hits. An optimal law deletes at most one edge of a uniform perfect matching. On four vertices $\theta_2=3-\sqrt3$. At every larger even order the optimum and its unique positive point of tangency are transcendental. On six and eight vertices the optimal masses are approximately $2.2645068827512$ and $3.2562632431107$. The probability that the optimizer keeps every edge is of order $r^{-1/4}$.

**2020 Mathematics Subject Classification.** Primary 60C05, 05C70. Secondary 60E15, 11J81.

**Keywords.** Random perfect matching, Poisson comparison, matching number, hit polynomial, exact marginals.

# Two questions about a random matching

Fix an edge set $H\subseteq E(G)$ before sampling a matching $M$. Write $p_e=\mathbb P(e\in M)$. For activities $a_e\ge0$, consider the inequality $$\mathcal T_H(a):=\mathbb E\!\prod_{e\in M\cap H}(1+a_e)
 \ \le\ \exp\!\left(\sum_{e\in H}p_ea_e\right).                  \tag{1}$$ The right side is the same product moment for independent Poisson counts $Z_e$ of means $p_e$, since $\mathbb E(1+a_e)^{Z_e}=e^{p_ea_e}$. We call (1), for every nonnegative $a$, the *Poisson comparison* on $H$. Taking $a_e=e^{\lambda w_e}-1$ gives an exponential moment bound when $\lambda\ge0$.

First take $G=K_{2r}$ and sample a perfect matching uniformly. Which $H$ satisfy (1)? The answer depends only on whether $H$ contains a perfect matching. Now allow the sampling law to choose a partial matching of $K_{2r}$. For a fixed perfect matching $F$, call $|M\cap F|$ the number of hits. How large can $\mathbb E|M|$ be if the comparison holds on all edges and $\mathbb E|M\cap F|$ is the same for every $F$? This condition allows unequal edge marginals. Choosing a single edge uniformly from a star, for instance, gives each perfect test mean $1/(2r-1)$.

Both questions lead to the same extremal test. At fixed total activity, the largest product moment for the symmetric laws below occurs when the activity is divided equally among the edges of a largest matching. For a uniform perfect matching, the quadratic coefficient decides the comparison. In the retention problem it still suffices on four vertices, while from six vertices onward the decisive test occurs at strictly positive activity.

Haglund studied weighted hit polynomials for nonbipartite graphs [5] and, with Remmel, developed the corresponding rook theory for perfect matchings [6]. For hit counts on sparse marked subgraphs, Deng proved joint Poisson limits [4]. Nikiforov's graph version of Maclaurin's inequality supplies the extremal bound for their weighted coefficients [7]. Lemma 2.1 gives a short proof in the form we need. Concentration on the full edge set has a different history. Ben-Hamou and Salez proved a Gaussian lower tail for a weighted uniform pairing [2, Lemma 6.1]. Roos's hafnian inequality [8, Corollary 2.1, (42)] gives an exponential moment bound on both sides with scale two. Section 5 explains how these results relate to the scale-one upper comparison on a marked set. For general points of a matching polytope, Chekuri, Vondrák, and Zenklusen [3] obtain dimension-free concentration by rounding a point $x$ to marginals $(1-\delta)x$ for fixed $0<\delta<1$. Corollary 2.3 gives a region of the odd complete graph on which one explicit law realizes the prescribed marginals exactly.

# When the marked set contains no perfect matching {#sec:support}

For an edge set $H$, let $s=\nu(H)$ be its matching number, and put $A=\sum_{e\in H}a_e$. Write $$W_j(a)=\sum_{\substack{J\subseteq H,\ |J|=j\\J\text{ is a matching}}}\prod_{e\in J}a_e,\qquad W_0(a)=1.$$

::: {#lem:clique .lemma}
**Lemma 2.1**. *If $s\ge1$, then $W_j(a)\le\binom{s}{j}(A/s)^j$ for $0\le j\le s$. Assigning activity $A/s$ to each edge of any matching of size $s$ attains all the bounds at once.*
:::

::: proof
*Proof.* Fix $j\ge1$. If two intersecting edges $e,f$ have positive activity, no term of $W_j$ uses them both. With the other activities fixed, $W_j=C+c_ea_e+c_fa_f$. Put all of $a_e+a_f$ on the edge with the larger coefficient. This preserves $A$, weakly increases $W_j$, and removes one positive edge. Repeating the operation leaves positive weights on a matching. Append zeros to obtain a vector of length $s$. Its $j$th elementary symmetric sum is at most $\binom{s}{j}(A/s)^j$ by Maclaurin's inequality. To see this last bound directly, among the maximizing vectors of fixed sum choose one of smallest sum of squares. Replacing two unequal coordinates by their average increases their product and preserves their sum. The symmetric sum cannot decrease, since the coefficient of their product is nonnegative. The sum of squares strictly decreases, a contradiction. Thus there is a maximizer with all coordinates equal. A matching of size $s$ with equal weights gives the stated simultaneous equality. ◻
:::

::: {#th:support .theorem}
**Theorem 2.2**. *Let $r\ge2$, and let $M$ be a uniform perfect matching of $K_{2r}$. The Poisson comparison holds on $H$ if and only if $\nu(H)\le r-1$.*
:::

::: proof
*Proof.* The partner of any vertex is uniform among the other $2r-1$ vertices. After prescribing one edge, the matching on the remaining vertices is still uniform. Thus a specified set of $j$ disjoint edges is present with probability $D_j^{-1}$, where $$D_0=1,\qquad D_j=\prod_{i=0}^{j-1}(2r-1-2i).$$ Expand the product and take expectations to get $\mathcal T_H(a)=\sum_{j=0}^s W_j(a)/D_j$. For $s=0$ this is one. Otherwise Lemma 2.1 gives the exact maximum at total activity $A$, $$\max\mathcal T_H(a)=\sum_{j=0}^{s}\binom{s}{j}\frac{(A/s)^j}{D_j}.       \tag{2}$$ For $s\le r-1$ and $0\le i<s$, we have $(s-i)(2r-1)\le s(2r-1-2i)$, because the right side minus the left side is $i(2r-1-2s)\ge0$. Multiplication bounds the $j$th summand in (2) by $(A/(2r-1))^j/j!$. Summing proves (1).

If $s=r$, take a marked perfect matching and assign activity $t$ to each of its edges. The constant and linear coefficients of the two sides agree. The difference of their quadratic coefficients is $$\frac{\binom r2}{(2r-1)(2r-3)}-\frac{r^2}{2(2r-1)^2}
 =\frac{r}{2(2r-1)^2(2r-3)}>0.$$ The polynomial therefore exceeds $e^{rt/(2r-1)}$ for all sufficiently small positive $t$. ◻
:::

::: {#cor:odd .corollary}
**Corollary 2.3**. *On $K_{2r-1}$ there is a law on matchings with prescribed marginals $0\le z_e\le 1/(2r-1)$ for which, for all $0\le w_e\le1$ and $\lambda\ge0$, $$\mathbb Ee^{\lambda X}\le\exp\!\bigl(\mu(e^\lambda-1)\bigr),
 \qquad X=\sum_{e\in M}w_e,\quad\mu=\sum_e z_e w_e .$$*
:::

::: proof
*Proof.* Add one vertex, sample a uniform perfect matching, and delete its edge at that vertex. Every original edge has marginal $p=1/(2r-1)$. All original edges together miss the added vertex, so Theorem 2.2 applies. Keep each surviving edge independently with probability $z_e/p$. Conditional on the surviving matching, the mean of the product replaces $a_e$ by $(z_e/p)a_e$. The thinned matching therefore satisfies (1) with marginals $z_e$. Substitute $a_e=e^{\lambda w_e}-1$ and use the chord bound $e^{\lambda w_e}-1\le w_e(e^\lambda-1)$. ◻
:::

For example, two disjoint edges of $K_5$ under the unthinned law have joint probability $1/(5\cdot3)$ and each has marginal $1/5$. Giving both edges activity $t$ produces $1+2t/5+t^2/15$. Its discriminant is $-8/75$. Thus even this two-edge example has positive covariance and a hit polynomial with nonreal zeros, while satisfying Corollary 2.3.

## Two other rank criteria

The coefficient test also gives closed forms for two standard partition models. For uniform partitions of $qr$ vertices into $r$ blocks of size $q$, $q,r\ge2$, put $N_i=\binom{q(r-i)-1}{q-1}$ for $0\le i<r$. For transversals, take one anchor class and $h\ge1$ other classes, all of size $n\ge2$, and independently choose a uniform bijection from the anchor to each other class. Here $N_i=(n-i)^h$ for $0\le i<n$. In either model let $s$ be the maximum number of pairwise disjoint marked blocks.

::: {#cor:part .corollary}
**Corollary 2.4**. *The comparison with marginal $1/N_0$ holds for all nonnegative activities exactly when $(s-1)N_0\le sN_1$. The rank threshold is the smaller of $\lfloor N_0/(N_0-N_1)\rfloor$ and the maximum possible rank ($r$ for blocks, $n$ for transversals). For two transversal classes it is $n$; for three it is $\lfloor n/2\rfloor$.*
:::

::: proof
*Proof.* After prescribing $i$ disjoint blocks, the partners of a fixed remaining vertex form one of $N_i$ equally likely choices. The expansion in (2) now has denominators $\prod_{i<j}N_i$. The proof of Lemma 2.1 uses only disjointness, so it still applies. Comparing the quadratic coefficients gives the necessary inequality when $s\ge2$. To see sufficiency, the successive differences $N_i-N_{i+1}$ are nonincreasing with $i$. For blocks this follows by summing Pascal's identity over $q$ steps, since $\binom{k}{q-2}$ is nondecreasing in $k$. For transversals it follows since $x^h-(x-1)^h$ is nondecreasing for positive integers $x$. Hence $N_i\ge N_0-i(N_0-N_1)\ge(1-i/s)N_0$ when $s>0$. Multiply these inequalities as in Theorem 2.2. The cases $s=0,1$ follow directly. For three classes, $h=2$ gives $s\le n^2/(2n-1)$. This quotient is $n/2+n/(4n-2)$ and its floor is $\lfloor n/2\rfloor$. ◻
:::

# Optimal retained mass on an even complete graph {#sec:mass}

Let $r\ge2$, set $B=2r-1$, and allow any law on partial matchings of $K_{2r}$. Its *mass* is $m=\mathbb E|M|=\sum_e p_e$. A *perfect test* is a perfect matching $F$; its mean is $s_F=\sum_{e\in F}p_e$. A uniform test contains each edge with probability $1/B$, so the average of the test means is $m/B$.

The common-mean condition has a description in terms of vertices. It holds precisely when there are real numbers $b_v$ such that $p_{uv}=b_u+b_v$. Indeed, every perfect test then has mean $\sum_v b_v$. Conversely, extend two different pairings of four vertices by the same matching on the remaining vertices. Equality of the test means gives equality of the two sums on those four vertices. Fix vertex $1$. For distinct $i,j\ne1$, the value $p_{1i}+p_{1j}-p_{ij}$ is independent of $j$ by this four-vertex identity. Symmetry makes it independent of $i$ as well. Call the value $2b_1$ and put $b_i=p_{1i}-b_1$. These numbers give the required representation.

For $r-1\le m\le r$, write $d=r-m$, the expected number of deleted edges in the construction below. With $D_j$ as in Section 2, put $$H_{r,m}(t)=\sum_{j=0}^r
 \frac{d\binom{r-1}{j}+(1-d)\binom{r}{j}}{D_j}\,t^j .
 \tag{3}$$ We use $\binom{k}{j}=0$ for $j>k$.

::: {#th:mass .theorem}
**Theorem 3.1**. *For $r-1\le m\le r$, the following are equivalent.*

1.  *A law of mass $m$ satisfies the Poisson comparison on $E(K_{2r})$ and all its perfect tests have the same mean.*

2.  *$H_{r,m}(t)\le e^{mt/B}$ for all $t\ge0$.*

3.  *The following law satisfies the Poisson comparison. Sample a uniform perfect matching. With probability $d$ delete one of its $r$ edges uniformly; otherwise keep them all.*

*Among all laws with common test means and the Poisson comparison, the largest mass is a number $\theta_r\in(r-1,r)$. The law in part 3 attains it, and each of its edges has marginal $\theta_r/(rB)$.*
:::

::: proof
*Proof.* Choose a perfect test $F$ uniformly, independently of $M$. Conditional on a matching of size $k$, the probability that $F$ contains any specified $j$ of its edges is $1/D_j$. Expanding the product gives $$\mathbb E_F(1+t)^{|M\cap F|}=\sum_{j=0}^r\binom{k}{j}\frac{t^j}{D_j}.
 \tag{4}$$ For $j\ge1$ the forward differences of $\binom{k}{j}$ are $\binom{k}{j-1}$ and are nondecreasing in $k$. Thus the line through its values at $r-1$ and $r$ is at or below its value at every integer $0\le k\le r$. Averaging this affine lower bound at $k=|M|$ gives the numerator of (3). For $j=0$ there is equality. In part 1, activity $t$ on $F$ and zero elsewhere bounds the transform by $e^{s_Ft}$. This is the same number $e^{mt/B}$ for every test. Averaging proves part 2.

The law in part 3 has mass $m$ and marginal $m/(rB)$ on each edge. The probability that $j$ prescribed disjoint edges survive is $(1-jd/r)/D_j$: conditional on their presence before deletion, a deletion hits one of them with probability $j/r$. For activities of total $A$, expand the transform as the sum of $W_j(a)$ times these nonnegative probabilities. Lemma 2.1 shows that activity $t=A/r$ on a perfect test maximizes every term. Its transform is $H_{r,m}(t)$, and its comparison bound is $e^{mt/B}$. This proves part 3 from part 2. The uniform marginals then give part 1.

The scalar inequalities cut out a closed subset of $[r-1,r]$. Feasibility is downward closed: retain every edge of a feasible law independently with probability $m'/m$. Conditional expectation scales every activity by $m'/m$, and all test means scale by the same factor. At $m=r-1$, the numerator in (3) is $\binom{r-1}{j}$. For $2\le j\le r-1$, the coefficient is strictly below $((r-1)/B)^j/j!$ by the product comparison in Theorem 2.2; at $j=r$ it is zero. The finitely many strict inequalities for $2\le j\le r$ persist for $m$ just above $r-1$. The constant and linear coefficients agree identically. At $m=r$ the quadratic comparison fails by the same theorem. The closed feasible interval therefore has a right endpoint strictly between $r-1$ and $r$. Every matching has at most $r$ edges, so this endpoint is the global optimum. ◻
:::

Thinning the edges of a uniform perfect matching independently, with fixed retention probabilities $u_e$, gives maximum mass $r-1$. Substitution of $u_ea_e$ ranges over all nonnegative activities on the support of $u$. By Theorem 2.2 that support must have matching number at most $r-1$. Setting $u_e=0$ on the edges incident to one fixed vertex and $u_e=1$ on the remaining edges attains $r-1$. With neither the common-mean condition nor a marginal cap, a fixed perfect matching attains $r$ since $1+a_e\le e^{a_e}$. With a marginal cap alone, Section 3.2 gives a strict upper bound on eight vertices.

## When the quadratic bound is strict {#sec-general-contact}

::: {#th-general-contact .theorem}
**Theorem 3.2**. *On four vertices $\theta_2=3-\sqrt3$, and the optimal scalar inequality is strict for $t>0$. For every $r\ge3$, there is exactly one $t_r>0$ for which $H_{r,\theta_r}(t_r)=e^{\theta_rt_r/B}$. The curves are tangent there. Both $\theta_r$ and $t_r$ are transcendental. With $$q_r=r-1+\frac{1}{2+\sqrt{2+1/(r-1)}},$$ comparison of the quadratic coefficients gives $\theta_r\le q_r$, with strict inequality for every $r\ge3$.*
:::

::: proof
*Proof.* Put $\rho=m/B$. Write $f_j=j![t^j]H_{r,m}$, where $[t^j]$ denotes coefficient extraction, and put $f_{r+1}=0$. For $d<1$ all $f_j$ with $j\le r$ are positive. From (3), $$\frac{f_{j+1}}{f_j}=
 \frac{(r-j)(r-(j+1)d)}{(B-2j)(r-jd)}
 \qquad(0\le j<r).$$ The derivative of $R_m(t)=e^{-\rho t}H_{r,m}(t)$ is $e^{-\rho t}$ times a polynomial with coefficient $(f_{j+1}-\rho f_j)/j!$ at degree $j$. Its constant term vanishes. For $1\le j<r$, clearing the positive denominator $B(B-2j)(r-jd)$ in $f_{j+1}/f_j-\rho$ gives $jG_d(j)$, where $$G_d(j)=r-Bd^2-d+j\,d(2d-1).$$ The last coefficient, at degree $r$, is $-\rho f_r/r!<0$.

The quadratic comparison requires $G_d(1)=r-2d-(2r-3)d^2\le0$. This expression decreases strictly from a positive value at $d=1/2$ to a negative one at $d=1$. Its zero is $d_q=r-q_r$. For $r=2$, the polynomial has degree two, so comparing its quadratic coefficient with the exponential is sufficient. Substitution gives $\theta_2=3-\sqrt3$. At equality the exponential still has positive terms of degree at least three. For $r\ge3$, at $d=d_q$ the coefficient at degree one in the derivative vanishes, but $G_{d_q}(2)=d_q(2d_q-1)>0$. Thus $R_m(t)>1$ for small positive $t$ at $m=q_r$. Closedness yields $\theta_r<q_r$.

At $m=\theta_r$ the derivative is strictly negative for sufficiently small positive $t$, since $G_d(1)<0$. This holds on a common interval $(0,\varepsilon)$ for masses near $\theta_r$: divide $e^{\rho t}R_m'(t)$ by $t$ and use continuity at $(\theta_r,0)$. Also $R_m(t)\to0$ uniformly as $t\to\infty$ for such masses, since the polynomial coefficients are bounded and $\rho$ is bounded away from zero. Take infeasible masses decreasing to $\theta_r$. At each there is a point where $R_m>1$. These points lie in a fixed compact subinterval of $(0,\infty)$. A convergent subsequence gives $t_r>0$ with $R_{\theta_r}(t_r)=1$, by feasibility and continuity. It is a maximum, so the derivative vanishes.

At this mass $d>d_q>1/2$, so $G_d(j)$ increases in $j$. The coefficients of $e^{\rho t}R_m'(t)/t$, in ascending order and after zeros are removed, can therefore change sign at most twice: they begin negative, can become positive, and end negative. Descartes' rule of signs gives at most two positive roots, counted with multiplicity. There is a critical point strictly between $0$ and $t_r$, since the curve first drops below one and returns to one. These two distinct roots exhaust the count. A second positive contact would also be a critical point, and the earlier minimum has value strictly below one. This proves uniqueness.

Finally set $S(m,t)=\partial_t H_{r,m}(t)-(m/B)H_{r,m}(t)$. It is a polynomial over the rationals. At $m=\theta_r$ its leading coefficient in $t$ is $-\rho f_r/r!\ne0$. At fixed $t>0$ it is quadratic in $m$, with leading coefficient $-(\partial_m H_{r,m}(t))/B<0$: the coefficient of $m$ in $H_{r,m}(t)$ is $\sum_{j=1}^r\binom{r-1}{j-1}t^j/D_j$. Since $S(\theta_r,t_r)=0$, algebraicity of either coordinate implies algebraicity of the other. Then $\theta_rt_r/B$ would be a nonzero algebraic number with algebraic exponential $H_{r,\theta_r}(t_r)$, contrary to the Hermite--Lindemann theorem [9, Chap. 1, §3, p. 6]. ◻
:::

The excess $x_r=\theta_r-(r-1)$ is the probability that the optimal law of Theorem 3.1 keeps all $r$ edges.

::: {#cor-asym .corollary}
**Corollary 3.3**. *For every $r\ge2$, $$x_r\ge\max\left\{\frac1{6\sqrt r},\frac1{32r^{1/4}}\right\}.$$ For $r\ge5$ we also have $$x_r\le\frac43\sqrt{\frac{4\sqrt r+1}{r+1}}.$$ In particular, $x_r=\Theta(r^{-1/4})$.*
:::

::: proof
*Proof.* For $m=r-1+x$, put $d=1-x$, $\rho=m/(2r-1)$ and $a_j=f_j/\rho^j$. For $0\le j\le r$ the coefficient formula in Theorem 3.2 gives $$a_j=\left(1-\frac{jd}{r}\right)\gamma^j
       \prod_{i=r-j+1}^r\frac{2i}{2i-1},
 \qquad \gamma=\frac{2r-1}{2(r-d)}.$$ Set $a_j=0$ for $j>r$. If $Y$ has Poisson mean $\lambda=\rho t$, then $e^{-\rho t}H_{r,m}(t)=\mathbb Ea_Y$. Thus $m$ is feasible exactly when $\mathbb Ea_Y\le1$ for every $\lambda\ge0$.

For the upper bound, take $x=x_r$. We have $1-jd/r\ge x_r$ and $\gamma\ge1$ since $d>1/2$. The inequality $(2i/(2i-1))^2\ge(i+1)/i$ gives $a_j\ge x_r\sqrt{(r+1)/(r-j+1)}$ by multiplication. At $\lambda=r-2\sqrt r>0$, Chebyshev's inequality gives $\mathbb P(|Y-\lambda|<2\sqrt r)\ge1-\lambda/(4r)\ge3/4$. On this event $r-4\sqrt r<Y<r$. Its contribution to $\mathbb Ea_Y\le1$ proves the upper bound.

To get the first lower bound, take $x=1/(6\sqrt r)$. We have $a_0=a_1=1$. For $1\le j<r$ the sign of $a_{j+1}-a_j$ is the sign of $G_d(j)$, which increases with $j$ for $d>1/2$. Thus the largest normalized coefficient is $\max(a_0,a_r)$. Since $\gamma\le1+1/(2(r-1))$, we have $\gamma^r\le e$. The product starting at $i=1$ is at most $2\sqrt r$: the first factor is two, and $(2i/(2i-1))^2\le i/(i-1)$ for $i\ge2$. Thus $a_r\le 2ex\sqrt r=e/3<1$. This proves feasibility for every $r\ge2$.

For the second lower bound, $r<512$ follows from the first because $r^{1/4}<5$. Take $r\ge512$ and $x=1/(32r^{1/4})$, so $d>9/10$. The low indices already satisfy $a_j\le1$ for $j<3r/4$. Indeed, $G_d(3r/4)=r(1-d^2/2-3d/4)+d^2-d<0$. For $3r/4\le j\le r$, write $k=r-j$. We claim $$a_j\le\frac34+\frac{10}3 x\sqrt{\frac{r}{k+1}}.$$ To see this, split $1-jd/r=k/r+xj/r$. For $k\ge1$ the product is at most $\sqrt{r/k}$ by the same telescoping bound. The contribution from $k/r$ is at most $e^{sr/(2(r-1))}\sqrt{1-s}$, where $s=j/r$. This function decreases on $3/4\le s<1$, so it is at most $e^{192/511}/2<3/4$. At $k=0$ that contribution vanishes. For all $k\ge0$ the product is at most $2\sqrt{r/(k+1)}$, including the case $k=0$ checked above. Since $\gamma^j\le e^{256/511}<5/3$, the contribution from $xj/r$ gives the claim. Both numerical bounds on exponentials follow from $e^v\le 1+v+v^2/(2(1-v/3))$ for $0\le v<3$, by comparison with a geometric series.

A single coefficient near $j=r$ can exceed one. To average these coefficients, put $w_k=\mathbb P(Y=r-k)$ for $0\le k\le r/4$ and zero thereafter. For $j\ge3r/4$ the Poisson atom $\mathbb P(Y=j)$ as a function of $\lambda$ is largest at $\lambda=j$. The lower Stirling bound [11] $j!\ge\sqrt{2\pi j}(j/e)^j$ thus gives $w_k\le \beta=r^{-1/2}$. Let $V_k=\sum_{i=0}^k w_i$ and $V_{-1}=0$. Since $V_k\le(k+1)\beta$, $$\frac{w_k}{\sqrt{k+1}}
 =\frac{\sqrt{V_k}+\sqrt{V_{k-1}}}{\sqrt{k+1}}
   (\sqrt{V_k}-\sqrt{V_{k-1}})
 \le2\sqrt\beta\,(\sqrt{V_k}-\sqrt{V_{k-1}}).$$ The right side telescopes. Since $\sum_k w_k\le1$, the sum on the left is at most $2\sqrt\beta=2r^{-1/4}$. The second term in the bound for $a_j$ consequently contributes at most $(20/3)xr^{1/4}=5/24$ to the expectation.

At $\lambda_0=7r/8$, Chebyshev's inequality gives $\mathbb P(3r/4\le Y\le r)\ge1-56/r\ge7/8$. For $\lambda\ge\lambda_0$, the probability of $Y\ge3r/4$ can only increase: one may add an independent Poisson variable of mean $\lambda-\lambda_0$. Since $a_j=0$ above $r$, the bounds just proved give $\mathbb Ea_Y-1\le-(1/4)(7/8)+5/24=-1/96$.

At $\lambda_0$ the same inequality holds even if we discard the negative terms above $r$, since the interval $[3r/4,r]$ alone has probability at least $7/8$. In particular $\sum_{j=0}^r(a_j-1)\lambda_0^j/j!<0$. For $0<\lambda<\lambda_0$ the sum stays nonpositive. Indeed, the finite sequence $a_0,\ldots,a_r$ is first nonincreasing and then nondecreasing, as follows from the sign of $G_d(j)$. If a positive coefficient $a_j-1$ occurs, let $j_0$ be its first index. Multiplication by $(\lambda/\lambda_0)^j$ multiplies the nonpositive terms with $j<j_0$ by at least $(\lambda/\lambda_0)^{j_0}$, and every positive term by at most that factor. If there is no positive coefficient, the conclusion holds directly. Restoring the terms above $r$ therefore gives $\mathbb Ea_Y\le1$. At $\lambda=0$ equality holds. This proves feasibility and the second lower bound. ◻
:::

After multiplication by $r^{1/4}$, the lower bound is at least $1/32$ and the upper bound tends to $8/3$. It remains open whether $r^{1/4}x_r$ has a limit.

## Unequal test means on eight vertices {#sec:capped}

On $K_8$, the marginal cap $p_e\le1/7$ still forces $m<3.460241$ when the test means may vary. To see this, suppose $m\ge m_0=3.460241$ and retain each sampled edge independently with probability $m_0/m$. The resulting law has mass $m_0$ and still satisfies the cap and the Poisson comparison. Write $\delta_e=1/7-p_e$ for its deficits, whose sum is $\Delta=4-m_0=0.539759$. Average the perfect tests over uniform $F$ at activity $t=25/12$. The binomial lower bound in the proof of Theorem 3.1 applies before the common-mean assumption is used, so $$H_{4,m_0}(t)\le e^{4t/7}\mathbb E_F\exp\!\left(-t\sum_{e\in F}\delta_e\right).$$ The expectation is convex in the deficit vector, so it attains its maximum at a vertex of the box cut out by the sum constraint. Two coordinates strictly between their bounds could be perturbed in opposite directions. Thus at a vertex three deficits equal $1/7$, one equals $\Delta-3/7$, and the rest vanish. Putting the four positive deficits on disjoint edges maximizes the expectation. Indeed, set $w_e=1-e^{-t\delta_e}$ and let $C_j$ be the sum of the products of $w_e$ over intersecting $j$-edge subsets, meaning those containing a pair of edges with a common endpoint. Expanding $\mathbb E_F\prod_{e\in F}(1-w_e)$ shows that moving the weights onto four disjoint edges gains $C_2/35-C_3/105+C_4/105$. Each intersecting triple contains an intersecting pair, each pair lies in two triples, and $w_e\le1$, so $C_3\le2C_2$.

The disjoint configuration has three full deficits and one residual deficit. Any test meeting three of these edges contains the fourth, so precisely one test meets all four. For a specified pair, two of the three pairings of the remaining four vertices avoid the other two edges. For one specified edge, inclusion--exclusion gives $15-3\cdot3+3-1=8$ tests that avoid the other three. Of the tests meeting exactly two, six meet two full deficits and six meet the residual deficit and one full deficit. Another 24 meet only one full deficit, eight meet only the residual deficit, and 60 avoid all four. With $\alpha=e^{-t/7}$ and $\beta=e^{-t(\Delta-3/7)}$, these counts give $$e^{4t/7}\frac{\alpha^3\beta+6\alpha^2+6\alpha\beta+24\alpha+8\beta+60}{105}
 <\frac{1505981-482225\Delta}{435456}-4\cdot10^{-7}
 =H_{4,m_0}(t)-4\cdot10^{-7}.$$ This contradicts the averaged test. The strict inequality follows by replacing the positive exponential by $T_{14}(4t/7)$ and the two decaying exponentials by $1/S_{14}(t/7)$ and $1/S_{14}(t(\Delta-3/7))$, using the rational Taylor bounds in Section 4. The equality point of this one-activity envelope is approximately $m=3.4602400615266592$, so the stated rational bound is close to the limit of this particular test. It is not an exact value of the unknown capped optimum.

# The contacts on six and eight vertices {#sec:contact}

On six vertices the scalar test is a cubic, $$H_{3,m}(t)=1+\frac{m}{5}t+\frac{2m-3}{15}t^2+\frac{m-2}{15}t^3 .$$ Theorem 3.2 gives the existence and uniqueness of its positive contact at the optimum. To locate it, multiply the derivative of $e^{-mt/5}H_{3,m}(t)$ by $75e^{mt/5}/t$ for $t>0$. The result is $$Q^{(3)}_m(t)=-3m^2+20m-30+(-2m^2+18m-30)t-m(m-2)t^2.$$ For $2.264\le m\le2.265$, direct substitution at $0,1/2,3/5$ gives the signs $-,+,-$. One can check the endpoints in $m$ because $\partial_m Q^{(3)}_m(t)>0$ at these three arguments: its constant term is $20-6m$, its linear term is $(18-4m)t$, and its quadratic term is $(2-2m)t^2$. The constant term already exceeds the possible negative contribution on $0\le t\le3/5$. Thus the larger root $b_m$ is in $(1/2,3/5)$ and is the only positive local maximum of the normalized curve. Feasibility is equivalent to $H_{3,m}(b_m)\le e^{mb_m/5}$.

To enclose the contact, set $$\ell_3=2.264506882751159879826397660778600671,\quad u_3=\ell_3+10^{-36}.$$ For $m=\ell_3,u_3$, take 160 bisection steps from $(1/2,3/5)$ for the larger root of $Q^{(3)}_m$ to get $\alpha_m<b_m<\beta_m$. Use the Taylor sum $S_N(x)=\sum_{j=0}^N x^j/j!$ and the upper bound $T_N(x)=S_N(x)+x^{N+1}/((N+1)!(1-x/(N+2)))$. The latter follows by bounding the ratios of consecutive terms after the first omitted one; it applies for $0\le x<N+2$. At $N=42$ the rational comparisons give $$S_{42}(\ell_3\alpha_{\ell_3}/5)-H_{3,\ell_3}(\beta_{\ell_3})>10^{-40},\qquad
 H_{3,u_3}(\alpha_{u_3})-T_{42}(u_3\beta_{u_3}/5)>10^{-40}.$$ Both functions increase in the root argument. Hence $\ell_3<\theta_3<u_3$: the first strict comparison persists for nearby masses by continuity of the larger simple root, and the second excludes $u_3$. For $z=0.567078289836022917756530768538$, the signs of $Q^{(3)}_m$ at $z$ and $z+10^{-30}$ are respectively positive and negative throughout $[\ell_3,u_3]$. These two tests put $t_3$ strictly between those endpoints. Appendix A gives the executable comparisons.

Table 1 compares the three smallest orders. Decimal entries are rounded to six places.

| Graph | Optimal mass $\theta_r$ | Quadratic bound $q_r$ | Positive contact $t_r$ |
|---|---:|---:|---:|
| $K_4$ | $3-\sqrt3$ | $3-\sqrt3$ | none |
| $K_6$ | $2.264507$ | $2.279241$ | $0.567078$ |
| $K_8$ | $3.256263$ | $3.283485$ | $1.581110$ |

Eight vertices give the first quartic. We use this case to spell out how to compute the optimal mass to arbitrary precision. For the rest of this section write $\theta=\theta_4$, $t_*=t_4$, and $H_m=H_{4,m}$, so $$H_m(t)=1+\frac{mt}{7}+\frac{(3m-6)t^2}{35}
                +\frac{(3m-8)t^3}{105}+\frac{(m-3)t^4}{105}.          \tag{5}$$

::: {#th:contact .theorem}
**Theorem 4.1**. *The optimal mass $\theta=\theta_4$ in Theorem 3.1 and a unique $t_*>0$ satisfy $$H_\theta(t_*)=e^{\theta t_*/7},\qquad
 H'_\theta(t_*)=(\theta/7)e^{\theta t_*/7}.                         \tag{6}$$ Here the prime differentiates in $t$. Rational bounds for the two coordinates are $$\begin{split}
3.256263243110&\le\theta<3.256263243111,\\
1.581109654113&\le t_*\le1.581109654177.
\end{split}$$ Both numbers are transcendental.*
:::

::: proof
*Proof.* *The possible contact points.* Write $H_m=1+h_1t+h_2t^2+h_3t^3+h_4t^4$, with $h_1=m/7$ and the other coefficients from (5). Set $R_m(t)=e^{-h_1t}H_m(t)$. Differentiation gives $R_m'(t)=t e^{-h_1t}Q_m(t)$, where $$Q_m(t)=(2h_2-h_1^2)+(3h_3-h_1h_2)t+(4h_4-h_1h_3)t^2-h_1h_4t^3.$$ Let $I=[L,U]$ be the closed interval with the displayed mass endpoints. The signs below hold on all of $I$. Every number in the table denotes an exact rational.

| $t$ | $-1$ | $0$ | $0.81868$ | $0.81869$ | $1.581109654113$ | $1.581109654177$ |
|---|---:|---:|---:|---:|---:|---:|
| sign of $Q_m(t)$ | $+$ | $-$ | $-$ | $+$ | $+$ | $-$ |

To verify all six signs, compute $v_0=Q_L(t)$, $v_1=Q_{(L+U)/2}(t)$, and $v_2=Q_U(t)$ at each listed value of $t$. The quadratic polynomial in $m$ has Bernstein coefficients $v_0,\,2v_1-(v_0+v_2)/2,\,v_2$ on $I$. All three have the indicated sign. The Bernstein basis consists of $(1-x)^2,2x(1-x),x^2$ for $0\le x\le1$, which proves the sign throughout $I$. The cubic thus has exactly three simple roots, one in each sign-changing interval. The smaller positive root is a minimum of $R_m$; the larger, say $b_m$, is a maximum. Starting at $R_m(0)=1$, the function first decreases, then increases, and finally decreases to zero. Hence $m\in I$ is feasible precisely when $R_m(b_m)\le1$.

*Isolating the mass.* At $m=L,U$, bisect the larger root interval in the table 32 times, keeping adjacent endpoints $u,v$ with $Q_m(u)>0>Q_m(v)$. Use the same rational exponential bounds as on six vertices. With $N=20$, direct substitution gives $$S_{20}(Lu/7)-H_L(v)>10^{-13},\qquad
 H_U(u)-T_{20}(Uv/7)>4\cdot10^{-14},$$ using the brackets for $L$ and $U$, respectively. Since both $H_m$ and the exponential increase in $t\ge0$ throughout the mass interval, these strict comparisons put $R_L(b_L)$ below 1 and $R_U(b_U)$ above 1. This proves the stated bounds on $\theta$. Appendix A identifies the scripts that reproduce the rational calculations in this section. By Theorem 3.2 the optimal curve has a unique positive contact. In this interval it must occur at the larger stationary root $b_\theta$. Figure 1 shows how the maximum changes as the mass passes through $\theta$.

*Eliminating the exponential.* At the stationary point, $H'_m-(m/7)H_m=0$. Multiplying by $-735/t$ gives a polynomial equation $P(m,t)=0$, where $$\begin{aligned}
 P(m,t)&=C_2(t)m^2-C_1(t)m+C_0(t),\\
 C_2(t)&=t^3+3t^2+9t+15,\qquad C_1(t)=3(t^3+12t^2+27t+42),\\
 C_0(t)&=84(t^2+2t+3).
\end{aligned}$$ Theorem 3.2 gives transcendence of both coordinates. The explicit equation $P(m,t)=0$ will also let us compute them. ◻
:::

![The vertical axis is $10^4(e^{-mt/7}H_m(t)-1)$ and the horizontal axis is the test activity $t$. The comparison requires the curve to stay at or below zero. At $m=\theta$ it touches zero a second time at $t_*$. Increasing $m$ to $3.257$ makes the inequality fail near that point.](contact.png){#fig:contact width=".79\\linewidth"}

## An exact iteration for the threshold {#sec:iteration}

The proof gives two ways to compute $\theta$. The first gives two rational sequences with a known gap at every step. Start with $(\ell_0,u_0)=(L,U)$ from Theorem 4.1. Given $(\ell_n,u_n)$, put $h=(\ell_n+u_n)/2$ and isolate the larger positive root $b_h$ of $Q_h$ using the last two entries of the sign table. If $H_h(b_h)\le e^{hb_h/7}$, take $(\ell_{n+1},u_{n+1})=(h,u_n)$; otherwise take $(\ell_n,h)$. The proof of Theorem 4.1 identifies the first case with $h\le\theta$. By induction both endpoints enclose $\theta$ at every step and $$u_n-\ell_n=10^{-12}2^{-n},\qquad
 \theta=\lim_{n\to\infty}\ell_n=\lim_{n\to\infty}u_n .$$ Each sign test can be decided to finite precision. At a rational midpoint $h$, the positive cubic root $b_h$ is algebraic. The values $H_h(b_h)$ and $e^{hb_h/7}$ are algebraic and transcendental, respectively. Refining their rational enclosures must therefore separate them after finitely many steps.

For faster numerical evaluation one can eliminate the mass variable first. Near the isolated contact put $$m(t)=\frac{2C_0(t)}{C_1(t)+\sqrt{C_1(t)^2-4C_2(t)C_0(t)}},
 \qquad R(t)=H_{m(t)}(t)e^{-tm(t)/7}.$$ The fraction is the smaller root of $P(m,t)=0$, written to avoid subtraction of nearby numbers. On $3.256\le m\le3.257$, $1.581\le t\le1.582$, substitution bounds $P_m<-90$ and $P_t>9/10$. In this rectangle $C_2>0$ and $P_m<0$ select the smaller root. The signs $P(3.256,1.581)>0>P(3.257,1.582)$ and $P_t>0$ give a sign change in $m$ for every $t$ in the stated interval. Differentiating there gives $$m'(t)=-P_t/P_m,\qquad
 R'(t)=e^{-tm/7}m'(t)\bigl(tC_2(t)/105-tH_m(t)/7\bigr).$$ The terms containing $\partial_t H_m-(m/7)H_m$ cancel by stationarity. The numerical program starts at $791/500$ and takes Newton steps $t\gets t+(1-R(t))/R'(t)$.

The following check makes the printed digits independent of the accuracy of the Newton implementation. Put $F(m,t)=(H_m(t)-e^{mt/7},-P(m,t)/735)$ and $J=\left(\begin{smallmatrix}7&0\\443&-506\end{smallmatrix}\right)$. On the closed contact rectangle in Theorem 4.1, rational interval evaluation gives $\sup\|I-J\,DF\|_\infty<1/10$. For an approximate point $x_0$ in the rectangle and the known contact $x$, apply the mean value inequality to $y\mapsto y-JF(y)$ on the segment between them. Since $F(x)=0$, this yields $$\|x-x_0\|_\infty\le\tfrac{10}{9}\|JF(x_0)\|_\infty.$$ Evaluating the residual with the rational Taylor bounds above gives, rounded here to 24 decimal places, $$\theta\approx3.256263243110708124369221,\qquad
 t_*\approx1.581109654157750614150659 .$$ The same residual check gives rational enclosures of width $10^{-105}$ for both numbers. The proof of optimality uses only the wider rational rectangles in Theorem 4.1.

# A lower-tail comparison {#sec:tail}

For comparison with Corollary 2.3, let $M$ again be a uniform perfect matching of $K_{2r}$. Assign each edge a weight $w_e\in[0,1]$, set $X=\sum_{e\in M}w_e$, and write $\mu=\mathbb EX$. The following scale-two estimate also follows from Roos [8]. We include a direct proof because the way in which the constant enters is visible on four vertices.

::: {#lem:tail .lemma}
**Lemma 5.1**. *For $s\ge0$ we have $\mathbb Ee^{-sX}\le\exp\bigl((\mu/2)(e^{-2s}-1)\bigr)$. In particular, for $0\le q\le1$, $$\mathbb P(X\le q\mu)\le\exp\!\bigl(-\tfrac\mu2(1-q+q\log q)\bigr),$$ with $0\log0=0$. This gives $\mathbb P(X=0)\le e^{-\mu/2}$.*
:::

::: proof
*Proof.* Fix $e=uv$. If $M$ contains $e$, keep $M$. Otherwise, say it contains $ux$ and $vy$. Replace these two edges by $uv$ and $xy$. Each perfect matching containing $e$ has $1+2(r-1)$ preimages: itself, and two ways to reconnect $u,v$ to each of its other edges. Thus the output has the law of $M$ conditioned on $e\in M$. Its score is at most $X+2$. For $s\ge0$ this gives $$\mathbb E[e^{-sX}\mid e\in M]\ge e^{-2s}\mathbb Ee^{-sX}.$$ Multiply by $w_ep_e$ and sum over $e$. For $\mathcal L(s)=\mathbb Ee^{-sX}$ the result is $-\mathcal L'(s)\ge\mu e^{-2s}\mathcal L(s)$. Integrate $(\log\mathcal L)'\le-\mu e^{-2s}$ from 0 to $s$, using $\mathcal L(0)=1$. This gives the first inequality. Markov's inequality gives $\mathbb P(X\le q\mu)\le e^{sq\mu}\mathcal L(s)$. Choose $s=-(\log q)/2$ for $0<q\le1$ and let $s\to\infty$ at $q=0$. ◻
:::

Ghosh and Goldstein [10] developed concentration estimates from bounded size-bias couplings. The switch above realizes the bounded coupling used by Arratia and Baxendale [1, Proposition 4.1]. Ben-Hamou and Salez's Gaussian bound corresponds to using $1-q+q\log q\ge(1-q)^2/2$. For a second derivation, the hafnian of a symmetric matrix $Z$ is the sum, over perfect matchings, of $\prod_{e\in M}Z_e$. With $Z_e=e^{\lambda w_e}$, division by the number of perfect matchings gives $\mathbb Ee^{\lambda X}$. Roos bounds this by $(\operatorname{avg}_e e^{2\lambda w_e})^{r/2}$. Since $\operatorname{avg}_e w_e=\mu/r$, a chord bound followed by $1+x\le e^x$ gives $$\mathbb Ee^{\lambda X}\le\bigl(1+(\mu/r)(e^{2\lambda}-1)\bigr)^{r/2}
    \le\exp\!\bigl((\mu/2)(e^{2\lambda}-1)\bigr)
 \qquad(\lambda\in\mathbb R).$$ For $\lambda>0$, the support criterion in Theorem 2.2 specifies exactly when the scale-one product comparison (1) holds with the original marginals. For the unthinned matching in Corollary 2.3, assign weight zero to every edge incident to the added vertex. Lemma 5.1 then gives the lower-tail estimate for the same score whose upper tail is controlled by Corollary 2.3.

# Appendix A. Guide to the formal proof {#sec:formal}

Every law on matchings of a fixed finite graph has finite support, so the formal model works directly on a finite probability space. It represents a uniform perfect matching as the image of a fixed pairing under a uniform permutation. The declaration `equipartition_pushforward_uniform` proves that each pairing has the same number of preimages. The six- and eight-vertex optimum theorems cover arbitrary laws with common perfect-test means. Lean also verifies the general scalar criterion and the strict quadratic obstruction. Corollary 3.3, including its two finite-rank estimates and the order $r^{-1/4}$, is formalized for the optimum over all admissible laws. The uniqueness and transcendence proof in Section 3.1 applies at every $r\ge3$. The package certifies these two conclusions at $r=3,4$. The declarations below belong to `PoissonRoute` unless another namespace is shown.

For each declaration, the entry $\mathcal A$ in the last column denotes the exact output of `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The companion archive includes individual kernel reports and the commands used to reproduce them.

| Statement | Lean declarations | Axioms |
|---|---|---|
| Uniform pairing | `equipartition_pushforward_uniform` | $\mathcal A$ |
| Maximum at fixed total activity | `PoissonMatching.weighted_clique_bound`, `attain_profile` | $\mathcal A$ |
| Even and odd matchings | `perfect_pairing_poisson_iff_no_marked_perfect`, `odd_exact_rounding`, `weighted_positive_test` | $\mathcal A$ |
| Partition models | `equipartition_floor_iff`, `transversal_poisson_rank_iff`, `three_classes_half_iff` | $\mathcal A$ |
| Vertex representation | `perfect_weight_constant_iff_vertex_potentials` | $\mathcal A$ |
| Six-vertex optimum | `six_common_mean_mass_iff`, `six_common_mean_optimum_contact`, `six_threshold_contact_precision` | $\mathcal A$ |
| General mass criterion | `general_common_mean_mass_iff`, `general_common_mean_optimum` | $\mathcal A$ |
| Four-vertex test and general quadratic bound | `four_layer_optimal_mass`, `layer_mass_lt_quadratic_bound` | $\mathcal A$ |
| Finite-rank bounds and asymptotic order | `common_mean_gain_bounds`, `common_mean_gain_order` | $\mathcal A$ |
| Perfect-test averages | `uniform_test_binomial_moment_partial`, `eight_common_test_mean`, `eight_common_mean_ray` | $\mathcal A$ |
| Quartic criterion and optimizer | `eight_uniform_mass_criterion`, `eight_layer_poisson_iff`, `eight_common_mean_optimum_contact` | $\mathcal A$ |
| Contact, transcendence, iteration | `eight_threshold_contact_transcendental`, `eight_common_mean_bisection`, `eight_rational_stationary_separation` | $\mathcal A$ |
| Unequal means with a cap | `eight_capped_mass_residual_tuned` | $\mathcal A$ |
| Lower comparison | `perfect_weight_lower_laplace`, `perfect_weight_lower_chernoff`, `perfect_weight_zero_score_bound` | $\mathcal A$ |

The supplement contains four standard-library Python scripts for Section 4. On six vertices, `supplements/k6/verify.py` checks all 76 partial matchings against the 15 perfect tests, the two signs of the peak comparison, and the contact intervals. On eight vertices there are three scripts. The sign checks use `scripts/check_sealed.py`. In `supplements/common-mean/`, `bisect.py` computes the nested mass intervals, and `verify.py` certifies the two 105-place enclosures by bounding the residual.

The one-activity estimate in Section 3.2 is checked by `supplements/capped/verify.py`. The Lean theorem in the table also proves the bound under the weaker assumption that only the tests at $21/10$ and $25/12$ are known.

The reproducible Lean project is distributed in the official repository under `formalization/`, and as a separate release asset `poisson-matchings-proof.zip`. Its top-level instructions identify the build, the exact rational checks, and the per-declaration output in `verification/appendix-axioms.txt`. Neither the author's earlier Baranyai formalization nor the Edmonds matching-polytope formalization is imported; both are discussed in the release provenance record. The package uses Lean 4.35.0-rc3 and Mathlib revision `c55e6e786f49`, pinned in full in `lake-manifest.json`. The proof of Hermite--Lindemann used here is `Complex.transcendental_exp`. The two local Lindemann files adapt Mathlib's *AlgebraicPart* and *Basic* from [upstream commit 5c8ad5696097](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c) (pull request 28013). A local compatibility file supplies the supporting lemmas on the pinned revision, and the kernel audit covers all these dependencies.

## Acknowledgments {#acknowledgments .unnumbered}

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools {#use-of-artificial-intelligence-and-computational-tools .unnumbered}

Lean checks the declarations listed in Appendix A, while [Certo-Math 0.40.0](https://pypi.org/project/certo-math/0.40.0/) verifies eight certificates for linear inequalities. Each records rational multipliers that combine specified inequalities into the claimed bound. Lean proves the bounds in the formal development independently; replaying the certificates supplies a second arithmetic check. ChatGPT/Codex (OpenAI) assisted with developing and checking arguments, the Lean formalization, and preparing the manuscript. Claude Opus 5.5 (Anthropic) assisted with mathematical and editorial review, including the numerical claims. The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.


## References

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