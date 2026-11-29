# A radial obstruction for Cauchy localization

Let $P_s^{(d)}$ be the isotropic Cauchy law on $\mathbb R^d$ with density proportional to $s(s^2+\|x\|^2)^{-(d+1)/2}$. Fix $0<w<s$, an integer $r$, a lower bound $\tau_0>0$ for the scales of the refined kernels, and a circle interval $I$ of length $p<1/40$ centered at $1/4$. Take $T\to\infty$ and integers $d$ with $d/T^2\to\infty$. Define

$$\phi(x)=T\|x\|^2/d\pmod1,\qquad A=\{x:\phi(x)\in I\},\qquad \alpha=P_{s+w}^{(d)}(A),\qquad a=\mathbf1_A/\alpha.$$

The following properties hold simultaneously.

- $\alpha=p+o(1)$. Every translate of every $P_\tau^{(d)}$ with $\tau\ge\tau_0$, even after arbitrary conditioning or reweighting using at most $r$ linear measurements of the sample, assigns $A$ probability $p+o(1)$. The error is uniform in the translate, the measurements, and the distribution of the conditioned values.
- There is a probability $Q$ obtained by conditioning $P_s^{(d)}$ on a subset of $A$ with $dQ/dP_s^{(d)}\le 3/p$. For independent $W\sim P_w^{(d)}$,
  $$\mathbb E_W\left(\int a(W+u)\,dQ(u)\right)^2\ge (1-o(1))/(8p).$$
- For independent centered Cauchy endpoints $X,Y$ of any two fixed positive scales, $\mathbb P(X,Y,(X+Y)/2\in A)=o(1)$.

Here is the uniform estimate behind the first claim. Replace the linear measurements by the orthogonal projection onto their row span of dimension $r'\le r$. Given the value $z$ of that projection, the remaining component has a uniform spherical direction and independent radius. Divided by $\sqrt d$, its radius has distribution

$$U=\frac{\sqrt{\tau^2+\|z\|^2}\,\chi_{d-r'}}{\sqrt d\,\chi_{r'+1}},$$

where the chi variables are independent. This follows by writing the conditional Cauchy density in polar coordinates. Conditional also on the direction and $\chi_{d-r'}$, the phase of the translated point before reduction modulo one is $T(U^2+bU+c)$ for real $b,c$ depending on the translate and the conditioned values.

The density of $1/\chi_\nu$ is proportional to $v^{-(\nu+1)}\exp(-1/(2v^2))$ on $v>0$. It is unimodal, and its maximum is $O(\nu)$, by evaluating at $v=(\nu+1)^{-1/2}$ and applying Stirling's formula. For a positive scalar multiple of this random variable, both the maximum and the total variation of its density are divided by the scalar. The second-derivative van der Corput bound, or the uniform boundedness of Fresnel integrals followed by integration by parts, therefore gives

$$\left|\mathbb E\left[e^{2\pi i j\phi(X+y)}\mid z\right]\right|\ll
\frac{(r'+1)\sqrt d\,\mathbb E[1/\chi_{d-r'}]}
{\sqrt{\tau^2+\|z\|^2}\sqrt{|j|T}}
\ll\frac{r+1}{\tau_0\sqrt{|j|T}}\qquad(j\ne0,\ r\le d/2,\ d-r\ge2).$$

The Fourier coefficients of any interval have magnitude $O(1/|j|)$. Summing their products with this bound, for example by Fejér approximation, proves a uniform interval-probability error $O((r+1)/(\tau_0\sqrt T))$. This persists under arbitrary mixing over $z$. The proof also covers a refined pullback density proportional to $(\tau^2+\|x\|^2+H(z))^{-(d+q+1)/2}$ for any nonnegative $H$ depending on the measured projection and $q$ extra coordinates. Conditional on $z$, add $H(z)$ to the squared numerator scale and replace $\chi_{r'+1}$ by $\chi_{r'+q+1}$. The bound then has numerator $O(r+q+1)$.

For the correlation claim, take $Q$ to be the restriction to the middle half of $I$. Let $J$ be the interval centered at zero with length $p/8$. Independent unconditioned Cauchy samples $U_0,W$ have tight normalized radii $\|U_0\|/\sqrt d,\|W\|/\sqrt d$: each is distributed as a fixed scale times $\chi_d/(\sqrt d\,\chi_1)$. Their independent directions have scalar product of second moment $1/d$. Thus $2T\langle U_0,W\rangle/d\to0$ in probability. The conditioning to obtain $U\sim Q$ has bounded likelihood ratio. Consequently

$$\mathbb P(\phi(W)\in J,\ W+U\in A)\ge\mathbb P(\phi(W)\in J)-o(1),$$

since $\phi(W+U)=\phi(W)+\phi(U)+2T\langle W,U\rangle/d\pmod1$. Cauchy–Schwarz on $\{\phi(W)\in J\}$ gives the asserted second moment. For the endpoint claim, membership of all three points would imply $2T\langle X,Y\rangle/d\pmod1\in4I-I-I$. This interval is centered at $1/2$ and separated from zero. The same convergence in probability excludes it.

A bounded-radius variant makes the progression probability exponentially small. Restrict $A$ further to $\|x\|\le R\sqrt d$ and condition $Q$ also on this bound. For fixed $p$ and any fixed error tolerance, taking $R$ large first makes the loss in each marginal arbitrarily small. The same holds for $W+U$ by tightness, so the second-moment lower bound persists up to the chosen tolerance. On the truncated endpoint supports the required absolute cosine between independent directions is at least $c/(T R^2)$. The usual spherical-cap estimate bounds the progression probability by $2\exp(-c'd/(T^2R^4))$.

This gives a continuous counterexample to an inverse statement uniform in old dimension at fixed density and refinement rank. It applies to the independent-endpoint coupling specified above. It neither estimates the integer extremal function nor analyzes all possible rank budgets tied to the current density during an iteration.

## Compact cyclic models for smooth frequency kernels

For fixed $d,r,T$ the construction also gives a local obstruction for sufficiently large prime cyclic groups and bounded-width smooth frequency kernels. The order of choices is important. First choose the continuous example at scale one and the radial cutoff $R$. Then rescale all old coordinates by a common sufficiently small $s_0$ and identify the cube $[-1/2,1/2)^d$ with the torus. The old profile is the Cauchy density evaluated on this cube. Put the compact mask in the central chart, with support of radius $R s_0\sqrt d<1/8$. Suppose refinements have raw masses at least $1/M$ times the old raw mass, for a fixed finite $M$, have at most $r$ extra circular characters, and have old scale comparable to $s_0$ by fixed constants. Use profiles proportional to

$$\left(1+\|x\|^2/\tau^2+H(z)\right)^{-(d+q+1)/2},\qquad q\le r,\qquad H(z)\ge0,$$

where $x$ is the signed chart coordinate and $z$ the new phase vector. The raw profiles have maximum at most one. They are bounded pointwise by the old-scale Cauchy profile, up to the change of old scale. The ratio of unnormalized integrals due to the latter change is bounded by a constant for fixed $d$. Thus the total mass outside $\|x\|<1/4$ in the extension to Euclidean space can be made arbitrarily small relative to the refined raw mass, by choosing $s_0$ small after $M$. This also controls the error from the chart boundary. For each translate, at most one periodic copy of the compact mask can meet this central ball. The uniform Euclidean upper estimate applies there, by extending the character measurements periodically on Euclidean space and dropping the radial cutoff on that single copy. For the base density, correlation and independent-endpoint estimates the loss is arbitrarily small by the same localization. For the midpoint event, if the endpoints and the algebraic group midpoint all land in the central chart mask, the midpoint's chart representative is their ordinary Euclidean average.

To pass to $\mathbb Z/p$, choose integers $m_p\to\infty$ with $m_p^d=o(p)$, and use the old frequency vector $(1,m_p,\ldots,m_p^{d-1})$ modulo $p$. Its phases become Haar-equidistributed on the old torus: every fixed nonzero integer combination is a nonzero integer of size $o(p)$ for all sufficiently large $p$. Given any sequence of $q\le r$ additional characters, pass to a subsequence along which every Fourier coefficient of the joint old/new phase distribution stabilizes. Each coefficient is zero or one, and the vectors where the stabilized value is one form a lattice. The limiting measure is Haar measure on the closed subgroup $H$ annihilated by that lattice. Its projection to the old torus is full Haar measure. Let $K$ be the kernel of this projection, viewed as a subgroup of the new torus. Given old coordinate $x$, the new phases are Haar on a coset of $K$. This coset is a continuous homomorphic function of $x$ with values in $\mathbb T^q/K$, so it depends on at most $q$ old characters: the dual group of $\mathbb T^q/K$ is a subgroup of $\mathbb Z^q$. Conditional on those old characters, the new phases have a law independent of the residual old coordinate. In particular, integrating over their coset gives a mixture of the Euclidean conditional profiles treated above, with the same upper bound.

For refinements $H(z)=\sum_j\mathrm{dist}(z_j,b_j)^2/h_j^2$ the cyclic limiting argument is uniform under the fixed raw-volume restriction. A nonconstant new character is Haar-uniform on the $p$-grid of the circle, and the raw average of the profile is at most $O(h_j+1/p)$ for each such coordinate. Thus active widths are bounded below independently of $p$ (at fixed $d,s_0,M$). Infinite width is harmless. A constant character contributes only a nonnegative additive constant to the denominator, which is also bounded by the raw-volume condition. Compactness of the scales, translates and phase offsets then gives limiting continuous kernels. The boundary of the radial mask has zero old Haar measure, so its translates present no boundary mass under any such joint limit. Independent old samples, including an algebraic midpoint, converge by the same character calculation: writing the two samples as $2u,2v$, their midpoint is $u+v$. This establishes the stated local obstruction with ordinary smooth frequency refinements, without asserting progression-freeness of the cyclic sets.
