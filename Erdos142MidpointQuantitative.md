# A quantitative exponent for dense midpoint potentials

Write $H(S,F)=\max_S F-\min_S F$. Suppose $S\subseteq[0,N)\cap\mathbb Z$ has density at least $\alpha>0$ and $F:S\to\mathbb R$ satisfies
\[
 F(y-h)+F(y+h)-2F(y)\ge1
\]
whenever $h>0$ and all three points belong to $S$. There is an absolute constant $C$ such that, for all sufficiently large $N$ depending on $\alpha$,
\[
 H(S,F)\ \gg\ N^{\,\exp(-C A\log(2A))},\qquad A=\log(2/\alpha).
\]
This strengthens the dependence on density in the elementary argument. The quantitative strengthening below is a paper proof. Its terminal geometric estimate is [the Lean theorem coarse_height](Erdos142CoarseHeight.lean). For the bounded-function formulation of the question, rescale the least second difference of a function $F:S\to[0,1]$ when that difference is positive. [Hunter’s question](https://mathoverflow.net/questions/440273/on-behrends-construction)

## A cyclic estimate for two different endpoint sets

Use normalized convolution on a group of prime order $L$. Write $\mu_X=1_X/\mathbb E1_X$, and use $\circ$ for difference convolution. There is an absolute $c_0\in(0,1/4)$ with the following property. Suppose $X,Y$ have relative densities $\xi,\upsilon\ge\alpha/2$. For $0<\zeta<1/2$, at least one of these alternatives holds.

- Fewer than $\zeta L$ sums have fewer than $\xi\upsilon L/2$ representations in $X+Y$.
- One of the two sets has density at least $1+c_0$ times its own density on a translate of a regular Bohr set of rank $D\ll A^4\log^4(2/\zeta)$ and density at least a positive constant depending only on $\alpha,\zeta$.

Indeed, let $f=\mu_X-1$, $g=\mu_Y-1$, and take an even integer $p\asymp\log(2/\zeta)$ large enough that $\zeta^{1/p}\ge1/2$. If the first alternative fails, $\|f*g\|_p\ge1/4$. In the Fourier expansion of its $p$-th power, take absolute values and apply Cauchy–Schwarz over tuples of $p$ frequencies summing to zero. This gives
\[
 \|f*g\|_p^2\le \|f\circ f\|_p\ \|g\circ g\|_p .
\]
One autocorrelation therefore has norm at least $1/4$. It has nonnegative Fourier transform. Bloom and Sisask’s Lemma 6, used with uniform measure and then monotonicity of the norms, gives an integer $p'=O(p)$ with $\|\mu_Z\circ\mu_Z\|_{p'}\ge1+1/8$ for $Z=X$ or $Y$. Their Proposition 14 gives the second alternative with $k=1$ and each input Bohr set equal to the full group. One may give these three sets the sole trivial frequency so they have rank one and every positive contraction is still the whole group. [Bloom and Sisask, Lemma 6 and Proposition 14](https://arxiv.org/html/2302.07211v1)

For fixed $\alpha,\zeta$ and large prime $L$, the second alternative supplies an ordinary progression in $[0,L)$ on which the density of $Z$ is at least $(1+c_0/2)\mathbb E1_Z$, of length at least $L^{1/(2(D+2))}$. Indeed the regular Bohr set has relative size bounded below. Since the group has prime order, every nontrivial frequency is surjective, so each relevant width is bounded below in terms of that size for large $L$. Put $Q=\lfloor L^{1/(D+2)}\rfloor$. Simultaneous Dirichlet approximation gives $1\le q\le Q^D$ with each frequency within $1/Q$ of an integer on $q$, in angular coordinates modulo one. For $P=\{0,q,\ldots,(T-1)q\}$ with $T=\lfloor c_{\alpha,\zeta}Q\rfloor$, regularity makes $\|\mu_B*\mu_P-\mu_B\|_1<c_0\alpha/32$, by choosing the constant small. Averaging the Bohr increment across translates of $P$ supplies a cyclic translate with density at least $(1+3c_0/4)\mathbb E1_Z$. Because $qT<L$, its representatives split into at most two ordinary progressions. Discard parts of length less than $c_0\alpha T/100$. The remaining points contain a part with density at least $(1+c_0/2)\mathbb E1_Z$. Its length exceeds the asserted power for large $L$. Using only trivial frequencies would give an increment on the whole group, which is impossible.

## Endpoint windows in the integer interval

Work in the indices of the current progression, of length $n$ and density $p\ge\alpha$. Choose an odd prime $L$ comparable to $\sqrt n$ by Bertrand’s postulate. There are $M=\lfloor n/L\rfloor$ full cells $I_i=[iL,(i+1)L)$ and a tail shorter than $L$. All intervals below are integer intervals. Choose small absolute constants $b<c_0/100$, $b<1/1000$, and $0<u<b/10000$. Put $\eta=\min(b,\alpha^2/1000)$ and $s=\lfloor\eta L\rfloor$.

If any interval of length at least $s$ has density exceeding $(1+u)p$, restart there. Otherwise call $I_i$ bad if its density is below $(1-b)p$. At most $M/1000$ full cells are bad for large $n$. Indeed their total deficit compared with the upper density cap is at least $bpL$ apiece, all full cells have density at most $(1+u)p$, and the tail contributes at most $L$ sites. In particular the bad fraction is at most $u/b+1/(bpM)$.

For each good $I_i$ in the middle half, take the least $d\ge3$ for which $I_{i-d}$ and $I_{i+d-1},I_{i+d},I_{i+d+1}$ are good. Each bad cell forbids at most four radii, so such a $d$ exists for all central cells when $M$ is sufficiently large. Partition $I_i$ into at most $K=\lceil 3/\eta\rceil$ intervals of length at most $s$. For one such part, let $t$ be its first point and use the left window $J=I_{i-d}$ and the exact reflected right window $W=2t-J$. Its $L$ points lie in the three good right cells.

Every such $W$ has density at least $(1-6b)p$. If it is a full cell this follows from goodness. Otherwise it crosses two adjacent good cells of total occupation at least $2(1-b)pL$. Their two complementary end intervals have combined length $L$. Each piece of length below $s$ can be enclosed in an interval of length $s$, so the occupation of the complement is at most $(1+u)p(L+2s)$. Subtraction proves the bound.

Apply the cyclic estimate to $S\cap J$ and $S\cap W$ in their separate length-$L$ coordinates, with $\zeta=\alpha^2/(100K)$. The density increment alternative restarts the process on an ordinary progression with density at least
\[
 (1+c_0/2)(1-6b)p>(1+u)p.
\]
Otherwise all but $\zeta L$ sites $y$ of this part have at least $(1-6b)^2p^2L/2$ cyclic pairs. The target local sum for the ordinary equation $x+z=2y$ equals $L-1+2(y-t)$. Among its cyclic pairs, at most $2(y-t)\le 2s$ can have the other integer sum. That sum is $2(y-t)-1$, with at most $2(y-t)$ possible pairs of representatives. The map from $y$ to the cyclic target residue is injective in this cell, since $L$ is odd. Thus for all but $K\zeta L$ sites in the whole cell there are at least $\alpha^2L/3$ ordinary pairs. Each has its left endpoint in $J$ and its right endpoint in the three designated good right cells.

Remove the exceptional occupied sites from each interior good cell and keep all occupied points in the outer good cells. For each retained center at most $4K\zeta L<\alpha^2L/3$ pairs disappear, since either endpoint specifies the pair and there are four target cells. Every retained interior site consequently has a symmetric move with both endpoints retained and radius strictly between $(d-1)L$ and $(d+1)L$. A retained start exists within $ML/16$ of the midpoint, since each good cell loses at most $\alpha^2 L/100$ points and at most one cell in a thousand is bad. The quadratic barrier for these moves gives $H(S,F)\gg M^2\gg n$. [Coarse barrier proof](Erdos142Midpoint.md)

## Iteration and comparison with torus examples

We have $\log(2/\zeta)=O(A)$, so $D\ll A^8$. A restart retains length at least $n^{1/(C_1(1+A)^8)}$ for $n$ sufficiently large in terms of $\alpha$, allowing for the prime cell size and rounding. Each restart multiplies density by $1+u$. After at most $O(A)$ restarts the process terminates. Choosing the original threshold $N_0(\alpha)$ to keep all intermediate lengths large, the final $n$ exceeds $N^{\exp(-C A\log(2A))}$. Ordinary progression pullbacks preserve all the required second differences.

For comparison, let $\theta_*(\alpha)$ be the supremum of exponents that hold uniformly at density $\alpha$, with multiplicative constants and thresholds permitted to depend on $\alpha$. For every fixed $0<B<757/2592$, the torus block with mass at least $B$ satisfies
\[
 \theta_*(B^d)\le \frac1d \qquad (d\ge1).
\]
Indeed, consider its $d$-fold product in $\mathbb T^{2d}$. There is a $\theta$ with $\|h\theta\|_{\mathbb T^{2d}}\ge c_d N^{-1/(2d)}$ for every $1\le h<N$. Uniform $\theta$ makes each $h\theta$ uniform and the union bound on $N$ balls proves existence. For this fixed direction some translate of its $N$-point orbit places at least $B^d N$ sites in the product block. On these sites sum the bounded block weights. Their second difference on a triple is at least the squared distance of its two endpoints in the torus, hence at least $c_d^2N^{-1/d}$. Scaling gives unit-gap height $O_{B,d}(N^{1/d})$. For general $\alpha\downarrow0$, choose $d=\lfloor\log(1/\alpha)/\log(1/B)\rfloor$ and then let $B$ tend to $757/2592$. This gives $\limsup_{\alpha\downarrow0}\theta_*(\alpha)\log(1/\alpha)\le\log(2592/757)$. The elementary digit box gives $2\log 2$ on the right. [Torus block and curvature estimate](Erdos142TorusPatch.md)

## An inverse logarithm for weakly correlated digit distributions

There is a positive result at the scale suggested by the examples for sets with limited dependence between digits. Let $N=\prod_{j=1}^m b_j$ be given by radices $b_j\ge2$. Let $X=(X_1,\ldots,X_m)$ be the mixed-radix digits of a uniformly random point of $S$. Using natural logarithms, write $\mathcal H$ for Shannon entropy. Assume
\[
 I_{\rm tot}=\sum_j\mathcal H(X_j)-\mathcal H(X)\le\log 2-\delta
\]
for some fixed $\delta>0$. For any sequence of these masks of density at least a fixed $\alpha>0$ with $\max_j\log b_j=o(\log N)$, the unit-gap height satisfies
\[
 H(S,F)\gg_\delta N^{c_\delta/\log(2/\alpha)}
\]
for all sufficiently large $N$ along the sequence. Independent digit masks have $I_{\rm tot}=0$.

To prove this, let $s_j=\log b_j-\mathcal H(X_j)\ge0$. Their sum is at most $\log(1/\alpha)$. Put $v=\delta/8$ and mark every digit with $s_j>v$. There are at most $\log(1/\alpha)/v$ marked digits. In each intervening run, accumulate consecutive unmarked digits until their cost first reaches $v$, and repeat. Every completed block has cost between $v$ and $2v$. Each run has at most one terminal block of smaller cost. There are $O_\delta(\log(2/\alpha))$ blocks. Marked digits contribute $o(\log N)$ to the total logarithmic radix. Thus some unmarked block $J$ has radix product $R$ with $\log R\gg_\delta\log N/\log(2/\alpha)$.

Subadditivity of the entropy of the complementary digits gives
\[
 \mathcal H(X_J\mid X_{J^c})\ge \sum_{j\in J}\mathcal H(X_j)-I_{\rm tot}
 \ge\log R-\log2+3\delta/4.
\]
Conditioning on the exterior makes $X_J$ uniform on its corresponding fiber. Some such fiber has at least $Re^{3\delta/4}/2$ points. Freezing all exterior digits identifies it affinely with a subset of $[0,R)$. Apply the quadratic high-density theorem on that interval. [High-density midpoint theorem](Erdos142DenseMidpoint.lean)

## Dependence between blocks in unrestricted progression-free sets

For every three-term-progression-free $S\subseteq[0,2^m)$, let $X$ be a uniform point, and write $D_t=\log(2^t/r_3(2^t))$. Then every contiguous block $J$ of $t$ binary digits satisfies
\[
 I(X_J;X_{J^c})\ge D_t-(t\log2-\mathcal H(X_J)).
\]
Indeed every fiber after conditioning on exterior digits is an affine copy of a progression-free subset of $[0,2^t)$, so its conditional entropy is at most $\log r_3(2^t)$. For any disjoint family of such blocks, the sum of their marginal deficits $t\log2-\mathcal H(X_J)$ is at most $m\log2-\log|S|$, by entropy subadditivity including the leftover digits.

Consequently suppose $|S|\ge2^m\exp(-K\sqrt m)$ for some fixed $K$. This includes all maximizers by Behrend’s bound. Take $t=\lfloor a_K m^{3/5}/(\log m)^{1/5}\rfloor$ and partition into consecutive full blocks and a remainder. The marginal deficit averaged over the full blocks is at most $2Kt/\sqrt m$. The integer Roth bound gives $D_t\gg(t/\log t)^{1/6}$. Choose the positive constant $a_K$ small enough that the average deficit is at most $D_t/8$. On at least three quarters of the full blocks, therefore,
\[
 I(X_J;X_{J^c})\ge D_t/2\gg_K m^{1/10}/(\log m)^{1/5}.
\]
This applies to the ordinary binary digits of unrestricted sets and to any alignment, with at most two incomplete end blocks. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v1)
