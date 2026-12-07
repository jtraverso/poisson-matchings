# The six-vertex optimum

For a partial matching $M$ on $K_6$, define its mass by $m=\mathbb E|M|$. Assume that $\mathbb E|M\cap F|$ is the same for all 15 perfect matchings $F$, and require the Poisson product comparison for every nonnegative vector of edge activities, at the law's own marginals. The largest mass $\theta_3$ is attained by sampling a uniform perfect matching and deleting a uniformly chosen edge with probability $3-\theta_3$.

On the layer $2\le m\le3$, existence of such a law is equivalent to the following inequality for every $t\ge0$.

$$
H_{3,m}(t)=1+\frac{mt}{5}+\frac{2m-3}{15}t^2+\frac{m-2}{15}t^3\ \le\ e^{mt/5}.
$$

At $m=\theta_3$, equality holds at exactly one positive activity $t_3$. The two curves have the same slope there. Both coordinates are transcendental. In the next display the endpoints are exact rationals.

$$
\begin{aligned}
2.264506882751159879826397660778600671 &<\theta_3<2.264506882751159879826397660778600672,\\
0.567078289836022917756530768538 &<t_3<0.567078289836022917756530768539.
\end{aligned}
$$

## Reproduction

From the project root, run the following commands with the toolchain pinned in `lean-toolchain`.

```sh
lake build Poisson.SixOptimum
python3 supplements/k6/verify.py
```

The Lean theorem `PoissonRoute.six_common_mean_optimum_contact` quantifies over all admissible finite laws. It proves that the largest mass is attained, gives rational bounds of widths $10^{-32}$ and $63\cdot10^{-32}$ for the mass and the contact respectively, and proves uniqueness and transcendence. Every probability law on the finite set of partial matchings has a finite realization. The separate theorem `PoissonRoute.six_layer_parameters` gives the expected size and the marginal $m/15$ of the explicit law. [Lean statement and proof](../../Poisson/SixOptimum.lean) · [Construction and criterion](../../Poisson/SixCriterion.lean) · [Scalar contact](../../Poisson/SixContact.lean)

The Python verifier uses integer arithmetic and `fractions.Fraction` from the standard library. It enumerates the 76 partial matchings and the 15 perfect tests, checks the binomial hit coefficients, isolates the larger root of the stationary quadratic, and compares the cubic there against upper and lower Taylor bounds for the exponential. The endpoint margins both exceed $10^{-40}$. The explicit intervals above come from this independent verifier. [Verifier](verify.py) · [Recorded output](../../verification/k6-rational.txt)
