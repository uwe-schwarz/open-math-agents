# Entropy of an arithmetic-progression coupling on the integers

Let $J$ have the Poisson distribution of mean $t$. Let $\eta_t$ be the law of the sum of $J$ independent unbiased signs, sampled independently of $J$.
For each integer $j\ge0$, take independent variables $W_j$ with laws
$\eta_{t/2^j}$ and put

$$
Y_t=\sum_{j\ge0}2^jW_j .
$$

The expected total number of jumps is $2t$, so the sum is almost surely finite.
The laws of $Y_t$ form a convolution semigroup. Separating the lowest scale gives
$Y_t\stackrel{d}=W+2Y_{t/2}$ with independent summands and $W\sim\eta_t$.

For a finite list of generators $g_i$ in a discrete abelian group and parameters
$a_i\ge0$, write $P_a$ for the law of the sum of independent $Y_{a_i}g_i$.
Write $E_a$ for the distribution of the same sum with $Y_{a_i}$ replaced by
$W_i\sim\eta_{a_i}$. If $U,V\sim P_{a/2}$ and $W\sim E_a$ are independent,
then

$$
(2U+W,\ U+V,\ 2V-W)
$$

is an arithmetic progression with all three marginals equal to $P_a$. Its
common difference has law $P_a*E_a$, by symmetry. In particular its probability
of being zero is at most $P_a(0)$, since $P_a$ is the convolution of
$P_{a/2}$ with its reflection and thus has its maximum at zero.

## Cost of restricting the parameters

Write $D$ for relative entropy, $H$ for Shannon entropy in nats and $T_z$
for translation by $z$. Let $r$ be the number of generators. For
$0\le b_i\le a_i$ and $Z\sim P_{a-b}$,

$$
\mathbb E_Z D(T_Z P_b\Vert P_a)
= H(P_a)-H(P_b)
\le \sum_{i=1}^r \log\frac{1+a_i}{1+b_i}+Cr.
$$

For every fixed $0<\beta<1/2$, there is also an exponential-moment bound

$$
\mathbb E_Z \exp\bigl(\beta D(T_ZP_b\Vert P_a)\bigr)
 \le C_\beta^r
 \prod_{i=1}^r\left(\frac{1+a_i}{1+b_i}\right)^\beta .
$$

Consequently, conditioning on any event of probability $\gamma>0$ increases the
upper bound for the mean relative entropy by at most
$\beta^{-1}\log(1/\gamma)$, with the coefficient of $r$ depending on
$\beta$. For a deterministic chain of coordinatewise parameter decreases,
the expected unconditioned relative entropies telescope. The exponential bound
also applies to the final translate selected by a path event of probability
$\gamma$, since the sum of the independent residual translations has law
$P_{a_{\mathrm{initial}}-a_{\mathrm{final}}}$.

### Scalar estimate

Let $p_t$ be the mass function of $Y_t$, and use the Fourier variable
$\theta\in[-1/2,1/2]$. Independence gives

$$
\widehat p_t(\theta)=
 \exp\left(-t\sum_{j\ge0}2^{-j}
          (1-\cos(2\pi 2^j\theta))\right).
$$

The sum in the exponent is comparable to $|\theta|$ with absolute constants.
For the lower bound take a term with $2^j|\theta|\in[1/4,1/2]$.
For the upper bound use the quadratic bound for the cosine up to this scale and
the constant bound afterwards. Fourier inversion gives
$\|p_t\|_\infty\le C/(1+t)$.

For $R\ge1$, the probability of any jump of size exceeding $R$ is at most
$2t/R$. The variance of the sum of all smaller jumps is at most
$t\sum_{2^j\le R}2^j\le2tR$. Chebyshev's inequality gives
$\Pr(|Y_t|>R)\le4t/R$.
Set $u=1+t$. Outside $[-u,u]$, a dyadic shell of radius $2^ju$
contains at most $C2^ju$ integers and has probability at most $C2^{-j}$.
For $0<\beta<1/2$, concavity on each shell therefore gives

$$
\sum_n p_t(n)^{1-\beta}
 \le C_\beta u^\beta
 \left(1+\sum_{j\ge0}2^{(2\beta-1)j}\right)
 \le C'_\beta u^\beta.
$$

The entropy lower bound $H(p_t)\ge-\log\|p_t\|_\infty$ and the Rényi
entropy upper bound $H(p_t)\le\beta^{-1}\log\sum_n p_t(n)^{1-\beta}$ give
$H(p_t)=\log(1+t)+O(1)$, uniformly down to $t=0$.

### Translations, products and quotients

For independent $X\sim P_b$ and $Z\sim P_{a-b}$, the conditional law of
$X+Z$ given $Z=z$ is $T_zP_b$. Thus the mean relative entropy equals the
mutual information $I(Z;X+Z)=H(P_a)-H(P_b)$.
Passing from independent integer coordinates to their sum against the generators
is a deterministic map on both variables. Data processing bounds this mutual
information by the sum of the scalar entropy differences.

For the exponential bound first take one integer generator. With
$K_z=T_zp_b$, Jensen's inequality gives

$$
e^{\beta D(K_z\Vert p_a)}
 \le\sum_{n:p_a(n)>0} K_z(n)^{1+\beta}p_a(n)^{-\beta}.
$$

Upon averaging over $z$, use
$K_z(n)^{1+\beta}\le\|p_b\|_\infty^\beta K_z(n)$ and
$\mathbb E K_Z(n)=p_a(n)$. The two scalar estimates bound the result by
$C_\beta((1+a)/(1+b))^\beta$. Independent residual translations multiply
these bounds on an integer product. Data processing for relative entropy gives
the same bound after applying the generator map. For a path event of probability
$\gamma$, divide the unconditioned exponential moment by $\gamma$ and apply
Jensen's inequality again.

### Pointwise limitation

For fixed $t>0$, exactly one positive jump of size $2^j$ and no other jump
has probability $e^{-2t}t2^{-j-1}$. Thus $p_t(2^j)\ge c_t2^{-j}$.
The integer samples of a continuous Cauchy kernel of fixed scale at those points
are $O_t(4^{-j})$. The entropy estimates hold despite this failure of a
pointwise Cauchy upper bound. A density increment for arbitrary
progression-free sets would require an additional argument.

## Integer progressions with identical marginals at every position

Fix an integer $K\ge1$, put $h=1/(4K)$ and take $\lambda\ge1$. Let $X,Y$ be
independent integer variables with periodic characteristic function
$\phi(\theta)=\exp(-\lambda\|\theta\|)$, where $\|\theta\|$ denotes distance to
the nearest integer. Fourier inversion gives positive probabilities

$$
p_n=\frac{2\lambda(1-(-1)^n e^{-\lambda/2})}{\lambda^2+4\pi^2n^2}.
$$

These sum to one by absolute convergence of the Fourier series at zero.
Independently choose an integer variable $W$ whose characteristic function
$\chi$ is supported on $[-h,h]$ modulo one. The triangular function
$\chi(\theta)=(1-\|\theta\|/h)_+$ works, with
$q_n=\Pr(W=n)=h\,\mathrm{sinc}^2(\pi hn)$, where
$\mathrm{sinc}(u)=\sin(u)/u$ and $\mathrm{sinc}(0)=1$.

Put $A=K(X+Y)+W$ and $D=X-Y$. For every integer $-K\le j\le K$ the law of
$A+jD$ has characteristic function

$$
\chi(\theta)\phi((K+j)\theta)\phi((K-j)\theta)
=\chi(\theta)e^{-2K\lambda\|\theta\|}.
$$

Indeed, on the support of $\chi$, both arguments $(K\pm j)\theta$ belong to
$[-1/2,1/2]$ if $\theta$ is taken in that same fundamental interval. This
proves exact stationarity for $2K+1$ positions, and hence for any shorter
length. The endpoints $W+2KX,W+2KY$ are independent given $W$. For a set $S$
of stationary density $\alpha$, the probability that both endpoints belong
to $S$ is therefore at least $\alpha^2$. Parseval gives the exact probability
of a constant progression,

$$
\Pr(D=0)=\int_{-1/2}^{1/2}|\phi(\theta)|^2\,d\theta
=\frac{1-e^{-\lambda}}{\lambda}.
$$

In particular, for $K=1$ and $S$ free of nonconstant three-term progressions,
$$
\mathbb E\!\left[1_S(A-D)1_S(A+D)(\alpha-1_S(A))\right]
\ge \alpha^3-\frac{1-e^{-\lambda}}{\lambda}.
$$

For the triangular choice, put $\tau=2K\lambda$ and $z=\tau+2\pi i n$.
The stationary marginal at $n$ equals

$$
2\operatorname{Re}\!\left(\frac1z-\frac{1-e^{-hz}}{hz^2}\right).
$$

It thus differs from $2\tau/(\tau^2+4\pi^2n^2)$ by relative error at most
$2/(h\tau)=4/\lambda$, uniformly in $n$.

### All-location estimate for the joint law

To control both the position and the step pointwise, take instead

$$
q_n=Z^{-1}\mathrm{sinc}^6(\pi hn/3).
$$

Its characteristic function is supported on $[-h,h]$. Indeed, periodize six
convolutions of the indicator of $[-h/6,h/6]$ and normalize the value at zero
to one. The support condition gives $\chi(l/(2K))=0$ for $1\le l<2K$,
so $W$ is exactly uniform modulo $2K$. Since $Z\asymp K$ and
$q_n\ll K^{-1}(1+|n|/K)^{-6}$, one has, for $0\le j\le4$ and all residues $c$,

$$
\sum_{n\equiv c\bmod 2K} q_n|n/(2K)|^j\ll K^{-1}.
$$

Let $r_\lambda(x)=2\lambda/(\lambda^2+4\pi^2x^2)$ for real $x$ and
$x_\pm=(a\pm Kd)/(2K)$. The joint mass satisfies

$$
\Pr(A=a,D=d)
=\frac{1+O(\lambda^{-1})}{2K}r_\lambda(x_+)r_\lambda(x_-)
$$

uniformly over **all** integers $a,d$ and $K\ge1$. Given $W=n$, the only
possible preimages are $X=x_+-n/(2K)$ and $Y=x_--n/(2K)$. They are integral
exactly when $n\equiv a-Kd\bmod 2K$. For this residue class,
$p_m/r_\lambda(m)$ differs from one by at most $e^{-\lambda/2}$. For real
$x,u$, the quadratic denominator gives

$$
\left|\frac{r_\lambda(x-u)}{r_\lambda(x)}-1\right|
\ll |u|/\lambda+u^2/\lambda^2 .
$$

Multiplying the two ratio estimates and summing against $q_n$ gives the claim
by the conditional moment estimates and the exact residue mass $1/(2K)$.
In particular the joint weights are bounded above and below by absolute
multiples of $1/(K\lambda^2)$ when $|a|\le K\lambda$ and $|d|\le\lambda$.
For bounded $1\le\lambda\le C$, the lower bound follows directly by taking
the residue representative $|n|\le K$, which has $q_n\gg1/K$.

For a set $S\subseteq\mathbb Z$, let $C_{K,\lambda}(S)$ be the number of
pairs $(a,d)$ in $|a|\le K\lambda,\ |d|\le\lambda$ with
$a+jd\in S$ for all $|j|\le K$. The preceding comparison shows

$$
\Pr\bigl(|A|\le K\lambda,\ |D|\le\lambda,\ A+jD\in S\text{ for all } |j|\le K\bigr)
\asymp \frac{C_{K,\lambda}(S)}{K\lambda^2}
$$

with absolute constants. Requiring $d\ne0$ on both sides gives the same
comparison for nonconstant progressions. The construction depends on $K$.
If a single pair $(A,D)$ had the same marginal law at all natural indices $j$,
then $D=0$ almost surely. For every fixed $R$, on $\{D\ne0\}$ the random
quantity $|A+jD|$ eventually exceeds $R$. Dominated convergence would give
$\Pr(|A|\le R)=\Pr(D=0,|A|\le R)$; letting $R$ grow proves the claim.

Related continuous constructions exploit the fact that every convex combination
of independent standard Cauchy variables has their common law. That property is
the continuous counterpart of the equality of characteristic functions on
$[-h,h]$ above. [Cauchy, Normal and Correlations Versus Heavy Tails](https://people.orie.cornell.edu/gennady/techreports/CauchyNormal-final.pdf)

The use of characteristic-function zeros to obtain a uniform residue is
classical in the theory of randomized quantization. The present argument
requires a whole frequency interval of support to make all the integer
marginals agree. [Schuchman, Dither Signals and Their Effect on Quantization Noise](https://ieeexplore.ieee.org/abstract/document/1088973)

### Necessary tails of every stationary coupling

Suppose $(M-D,M,M+D)$ is any integer random progression whose coordinates all
have the same law $\mu$. For integers $z$ and $R\ge1$ consider the bounded
function $f(x)=\min(|x-z|,R)$. Its expected second difference is zero. If
both endpoints are within $R$ of $z$ the second difference equals
$2(|D|-|M-z|)_+$. If both are outside it is nonnegative. With exactly one
outside the negative part is at most $R$. Consequently

$$
R\,\mu\{x:|x-z|>R\}
\ge \mathbb E\!\left[(|D|-|M-z|)_+
\,1_{\{|M-D-z|\le R,\ |M+D-z|\le R\}}\right].
$$

For a nonconstant progression with positive probability there is an integer
$z$ with $\Pr(M=z,D\ne0)>0$. Monotone convergence gives a strictly positive
lower bound on $\liminf_{R\to\infty}R\,\mu\{x:|x-z|>R\}$. This rules out
any stationary marginal with tails $o(1/R)$.

For integers $R\ge S\ge1$, apply the inequality with cutoff $R+S$ and sum
over $|z|\le S$. When both endpoints lie in $[-S,S]$, the sum of the integer
tents $(|D|-|M-z|)_+$ over these $z$ equals $D^2$. It follows that

$$
(2S+1)(R+S)\mu\{x:|x|>R\}
\ge \mathbb E\!\left[D^2\,1_{\{|M-D|\le S,\ |M+D|\le S\}}\right].
$$

The same estimate applies to any three equally spaced positions in a longer
stationary progression, using the corresponding multiple of its step.

### A limitation of independent coordinate sampling

Fix $K,\lambda$ and use the triangular shift above. The stationary marginal
$\mu$ satisfies $\mu\{|x|>u\}\le B/u$ for $u\ge1$ and some fixed $B$.
For each $n$ there is a set $S_n\subseteq\mathbb Z^n$ of $\mu^n$-mass at
least a fixed $\alpha_0>0$ such that the probability that every position of
the progression of $n$ independent coordinate samples belongs to $S_n$ is
at most $e^{-cn}$ for a fixed $c>0$.

To see this, for $X_i\sim\mu$ independent, truncate $|X_i|$ at scale
$T=8(B+1)n$ by setting $H_i=|X_i|1_{\{|X_i|\le T\}}$. With probability at
least $7/8$ no truncation occurs. The tail bound gives
$\mathbb E H_i^2\le C(B+1)T$, by integration of $2u\Pr(|X_i|>u)$.
Chebyshev's inequality puts $\sum_i H_i$ in an interval of length $C_B n$
about its mean with probability at least $7/8$. Thus $\sum_i|X_i|$ lies in
the same interval with probability at least $3/4$.

In a single sampled progression write $L=A-KD,\ M=A,\ R=A+KD$. Its gap
$G=|L|+|R|-2|M|$ is nonnegative. The fixed probability $p=\Pr(G\ge2)$ is
positive, for instance by the event $W=0,\ X=1,\ Y=-1$ in the explicit
construction. Partition the concentration interval into at most
$\lceil 4C_B/p\rceil+1$ intervals of width at most $pn/4$. One band
$S_n=\{x:\sum_i|x_i|\in I_n\}$ has probability bounded below uniformly in $n$.
If the two extreme vectors and the midpoint all belong to $S_n$, the total
gap is at most $pn/2$. At most $pn/4$ coordinates can have gap at least two.
The number of those coordinates is binomial with parameters $n,p$, so the
probability of this event is at most $e^{-cn}$. The same argument works for
any equal-marginal integer triple with an arithmetic-progression relation,
a weak $1/u$ marginal tail and positive probability of strict crossing of
the origin after one fixed translation.

The sets in the band argument can contain progressions. Integer spheres give
actual progression-free examples of smaller mass. With the same truncation
one has $\Pr(\sum_i X_i^2\le C_B n^2)\ge1/2$, by Markov's inequality and the
bound on $\mathbb E H_i^2$. An integer level of the sum of squares therefore
has mass at least $c_B n^{-2}$. Strict convexity shows it contains no
nonconstant coordinatewise three-term progression.

The question of a dimension-independent lower bound for the probability that
all sampled positions belong to a fixed-density set is called *same-set
hitting* in work on correlated product spaces. The integer construction here
uses a countably infinite alphabet. Hązła, Holenstein and Mossel treat finite
alphabets. [Lower Bounds on Same-Set Inner Product in Correlated Spaces](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2016.34)

### A smooth extremal density for the original integers

For $k\ge3$ and $t>0$ let $B_k(t)$ be the supremum of $p_t(S)$ over all
$S\subseteq\mathbb Z$ with no nonconstant $k$-term progression, where
$\widehat p_t(\theta)=e^{-t\|\theta\|}$. Compactness of the closed set of
progression-free indicators in $\{0,1\}^{\mathbb Z}$ gives a maximizing $S$.
The objective is continuous in the product topology since $p_t$ is summable.
For $M=\lceil t\rceil$ and $t\ge1$, one has

$$
B_k(t)\asymp r_k(M)/M.
$$

Indeed, translate an extremal finite set to an interval of $M$ sites near
zero, where every mass is at least $c/M$. For the upper bound partition
$\mathbb Z$ into $M$-site intervals. Each meets $S$ in at most $r_k(M)$
sites, and the sum over intervals of their largest point masses is $O(1/M)$
by the explicit formula for $p_n$ above.

The convolution semigroup makes $B_k(t)$ decreasing. In fact it has a
strictly negative right derivative at every $t>0$. Write
$u_S(t,h)=p_t(S-h)$. Expanding $-\|\theta\|$ in a Fourier series shows that
the semigroup has jump rates $q_h=1/(\pi^2h^2)$ at odd integers $h$ and zero
at nonzero even integers. These jump rates are summable. Thus differentiation
of the convolution kernel holds in $\ell^1$, and Taylor expansion of
$u_S(t,0)$ to first order is uniform over all indicators. Compactness gives
the envelope formula

$$
-B'_{k,+}(t)=
 \min_{S:\,p_t(S)=B_k(t)}
 \sum_{h\ {\rm odd}}\frac{B_k(t)-u_S(t,h)}{\pi^2h^2}.
$$

For the right derivative, evaluating an old maximizer gives one inequality.
For the other, take convergent subsequences of maximizers at $t+\epsilon$.
Uniform first-order expansion and continuity identify each subsequential
limit as a maximizer at $t$ and bound its slope by the maximum slope there.

For each maximizing $S$ every summand is nonnegative. Furthermore,
$\sum_{i=0}^{M-1}u_S(t,2i+1)\le r_k(M)$ for each positive integer $M$,
since it is an average of counts on $M$-site progressions. Summation by parts
on the positive odd integers now gives

$$
-B'_{k,+}(t)\ \ge\ \frac1{\pi^2}
 \sum_{M\ge1}\bigl((2M-1)^{-2}-(2M+1)^{-2}\bigr)
 \bigl(MB_k(t)-r_k(M)\bigr)_+ .
$$

Szemerédi's theorem gives $r_k(M)/M\to0$, whereas $B_k(t)>0$ by testing a
singleton. A term is therefore strictly positive. The formula relates the
local decay of the smooth extremum to deficits at larger finite scales.
A matching asymptotic bound for $r_k$ remains open.

## Compatible translates at three different centers

Let \(Q_a\) be the joint law of \((2U+W,U+V,2V-W)\) from the first section, for coordinatewise parameters \(a\). The triples themselves form a convolution semigroup on the group of arithmetic progressions, since \(U,V,W\) have independent convolution-semigroup laws and the displayed map is additive.

Let \(A\) be any set in the underlying discrete abelian group, let \(0\le b\le a\) coordinatewise, and suppose \((P_a*1_A)(x)\ge\alpha>0\). Sample a center triple \(C\sim Q_{a-b}\). For \(j=0,1,2\) put \(f_j=(P_b*1_A)(x+C_j)\). Then \(\mathbb E f_j=(P_a*1_A)(x)\) for each \(j\). For any \(\varepsilon,\delta>0\), either some translate has fine density exceeding \((1+\varepsilon)\alpha\), or
\[
 \Pr\bigl(\min_j f_j\ge(1-\delta)\alpha\bigr)
 \ \ge\ 1-\frac{3\varepsilon}{\varepsilon+\delta}.
\]
Apply Markov's inequality to \((1+\varepsilon)\alpha-f_j\) and take a union bound. The centers form an exact arithmetic progression, and adding an independently sampled inner triple with law \(Q_b\) gives precisely \(Q_a\). Thus simultaneous density inheritance among compatible centers costs only a constant probability when \(\delta>2\varepsilon\). The argument selects three possibly different local subsets. A quantitative Roth increment from their progression count would also need to control how the three subsets correlate.

## A single finite-entropy marginal for arbitrarily long progressions

There exists a fixed law \(P\) on the integers, with finite Shannon entropy, such that every three-term-progression-free \(S\subseteq\mathbb Z^d\) satisfies, for each integer \(K\ge3\),
\[
 P^{\otimes d}(S)
 \ \le\ \frac{r_3(K)}{K}
       +\exp\!\left(-\frac{cd}{\log(2K)\,[\log\log(4K)]^2}\right). \tag{1}
\]
Here \(r_3(K)\) denotes the integer interval extremum and \(c>0\) is absolute. This estimate applies to actual progression-free sets. The construction uses different joint laws at different lengths with the same fixed marginal.

For \(m\ge1\), use the stationary progression of length \(2\cdot2^m+1\) above, with triangular shift, parameter \(2^m\) and \(\lambda=8\). Call its common marginal \(\mu_m\). Changing the particular endpoint chosen as the initial position preserves this marginal. The step is nonzero with probability \(1-(1-e^{-8})/8>7/8\). The stated all-location formula for the triangular marginal gives \(\mu_m(n)\le C2^{-m}(1+|n|/2^m)^{-2}\). This implies \(\sum_n\mu_m(n)^{3/4}\le C2^{m/4}\), hence \(H(\mu_m)\le m\log2+C\).

Give label \(m\) probability \(w_m=c_0/[(m+1)^2\log^2(m+2)]\), with \(c_0\) chosen to normalize, and let \(P=\sum_m w_m\mu_m\). Then \(H(P)\le H((w_m)_m)+\sum_m w_m H(\mu_m)<\infty\). To generate a \(K\)-term progression with marginal \(P\), draw the label \(m\). When \(2^m\ge K\), use \(K\) consecutive positions of the corresponding stationary progression. Otherwise draw a single \(\mu_m\)-sample and repeat it \(K\) times. The probability \(p_K\) of a nonzero integer step is at least \(c/[\log(2K)(\log\log(4K))^2]\). Indeed, the indices from \(\lceil\log_2 K\rceil\) to twice that number already give this lower bound.

Take \(d\) independent copies so each of the \(K\) vector positions has law \(P^{\otimes d}\). A nonconstant line meets \(S\) in at most \(r_3(K)\) positions. The probability of a constant line is \((1-p_K)^d\), giving (1). Combining (1) with the sixth-root integer upper bound \(r_3(K)/K\le C\exp(-c(\log K/\log\log K)^{1/6})\), and choosing \(\log K\asymp d^{6/7}/(\log d)^{11/7}\), gives
\[
 P^{\otimes d}(S)
 \ \le\ C\exp\!\left(-c\,\frac{d^{1/7}}{[\log(2d)]^{3/7}}\right).
\]
The integer bound is used at the smaller one-dimensional line scale. The conclusion concerns this fixed heavy-tailed product reference. [Local sixth-root interval theorem](Erdos142KMResultSix.lean) · [Raghavan, Improved Bounds for 3-Progressions](https://arxiv.org/abs/2603.27045)

### A lower bound for the constant-line probability

Let \(P\) now be any integer law with finite entropy \(H(P)\), and consider any random \(K\)-term integer progression having \(P\) as the marginal at every position. With \(p\) the probability of a nonconstant progression, \(p\log K\le H(P)\). Indeed, choose its position uniformly. Conditional on the whole progression, the entropy of the chosen value is \(p\log K\) on average.

For a vector progression with common marginal \(P^{\otimes d}\), the different coordinate steps may be arbitrarily dependent. For \(0<\beta<1\) put \(T=\{n:P(n)\ge K^{-\beta}\}\). Then \(|T|\le K^\beta\), and Markov's inequality applied to \(-\log P(n)\) gives \(P(T)\ge(1-H(P)/(\beta\log K))_+\). On any nonconstant vector progression a moving coordinate takes distinct values, so at most \(K^\beta\) positions can belong to \(T^d\). Averaging a uniform position gives
\[
 \Pr(\text{constant progression})\ge
 \left(1-\frac{H(P)}{\beta\log K}\right)_+^d-K^{\beta-1}.
\]
For any sequence of lengths with \(H(P)\) fixed, this obstruction remains of order \(\exp(-O(d/\log K))\) as long as \(\log K\) is large and \(d=o((\log K)^2)\). It applies to correlated joint laws of the steps as soon as the single-position law is a product.


## Finite chart families with many progression directions

There is also a finite, nearly uniform alternative to localized product boxes. For integers \(m,d\ge1\) use \(d\) independent copies of the preceding triangular construction with \(K=1,\lambda=8m\). Denote one position's marginal by \(\mu_m\) and the difference marginal by \(\nu_m\). There are absolute constants such that
\[
 \frac{c}{m(1+(n/m)^2)}\le\mu_m(n)\le\frac{C}{m(1+(n/m)^2)},
 \qquad \|\nu_m\|_\infty\le C/m .
\]
The first bounds follow from the pointwise triangular formula and its relative error at most \(4/\lambda\). For the second, \(\nu_m\) is the law of the difference of two independent variables with mass function \(p_n\) of supremum \(O(1/\lambda)\). Consequently \(H(\mu_m)=\log m+O(1)\) and \(\operatorname{Var}_{\mu_m}(-\log\mu_m(X))=O(1)\), uniformly in \(m\). Indeed, the variable \(-\log\mu_m(X)-\log m\) differs from \(\log(1+(X/m)^2)\) by a bounded amount, and \(\Pr(|X|>um)\le C/u\) for \(u\ge1\).

Partition \(\mathbb Z^d\) into finite shells \(S_j=\{x:j\le-\log\mu_m^{\otimes d}(x)<j+1\}\). A uniform sample on a nonempty shell and the conditional \(\mu_m^{\otimes d}\) law there have pointwise density ratios between \(e^{-1}\) and \(e\). Let \(J_0,J_1,J_2\) be the three shell labels of the sampled vector progression. Chebyshev's inequality and a union bound put all three in \(|J_i-dH(\mu_m)|\le C\sqrt d\) with probability at least \(0.99\). There are \(O(d^{3/2})\) possible triples of labels in this range. Thus there exist labels \(j_i\) with joint probability \(\gamma\ge c d^{-3/2}\).

Conditional on this label triple, the three coordinates form an exact progression in \(S_{j_0},S_{j_1},S_{j_2}\). Each marginal density relative to its uniform chart is at most \(e/\gamma\). Each direction atom has mass at most \((C/m)^d/\gamma\), since its unconditioned law is \(\nu_m^{\otimes d}\). In particular any set carrying half of the direction distribution has at least \(\gamma(m/C)^d/2\) elements. The selected shells have \(m^d e^{-Cd}\le |S_{j_i}|\le m^d e^{Cd}\), using \(\mu_m^{\otimes d}(S_{j_i})\ge\gamma\) for the lower bound. Hence the typical direction count is at least \(e^{-Cd}\) times each chart size. This is compatible with marginal relative entropies \(O(\log(2d))\).

Each pair has sumset and difference-set sizes bounded by \((Cm)^d\). To see this, put \(W(x)=\prod_{i=1}^d(1+|x_i|/m)\). On the selected shells \(W(x)\le e^{Cd}\) by the marginal estimates and the upper bound on \(j_i\). Now \(W(x\pm y)\le W(x)W(y)\) and \(\sum_{x\in\mathbb Z^d} W(x)^{-2}\le(Cm)^d\). This gives the claimed cardinality by multiplying the sum by \(e^{Cd}\).

If a set \(A\) has \(\mu_m^{\otimes d}\)-density at least \(\alpha\), the same selection allows all three chosen charts to have conditional \(\mu_m^{\otimes d}\)-density at least \((1-\delta)\alpha\), provided no shell has conditional density above \((1+\varepsilon)\alpha\) and \(3\varepsilon/(\varepsilon+\delta)\le1/2\). The preceding marginal deficit argument applies to the labels, leaving mass at least \(0.49\) for the final pigeonhole. For densities relative to uniform charts to within a prescribed factor \(e^\kappa\), use shells of width \(\kappa\in(0,1]\) instead of one. The label-triple probability is then \(\gg\kappa^3d^{-3/2}\).

These charts have relative doubling \(e^{O(d)}\), including when \(m\) is large. A sampling argument using \(s\) independent translates and charging the full logarithm of this doubling for each can still cost \(O(sd)\). The chart selection proves the direction-volume estimate and density inheritance. An increment with the sixth-root integer bound and no logarithmic correction would require further control of such sampling costs.


### Sampling common offsets for many centers

Let \(\pi,\mu\) be probability laws on a discrete abelian group. Put \(\alpha_t=\mu(A-t)\), and suppose \(\sum_t\pi(t)\alpha_t\ge\alpha>0\). For \(\alpha_t>0\) write \(\mu_t\) for \(\mu\) conditioned on \(A-t\). Let \(f\) be bounded, \(p\ge2\), \(0<\eta\le1\), and for each \(t\) choose any probability law \(\sigma_t\) on test points. There is an absolute \(C\) such that for \(s\ge Cp/\eta^2\), there are fixed offsets \(v_1,\ldots,v_s\) and a set \(T\) of \(\pi\)-mass at least \(\alpha^s/2\) satisfying, simultaneously for all \(t\in T\),
\[
 t+v_i\in A\quad(1\le i\le s),\qquad
 \left\|z\mapsto\frac1s\sum_i f(z+v_i)-\mathbb E_{v\sim\mu_t}f(z+v)\right\|_{L^p(\sigma_t)}
 \le\eta\|f\|_\infty .
\]

Draw the offsets independently from \(\mu\). At fixed \(t\), the event that all \(t+v_i\) belong to \(A\) has probability \(\alpha_t^s\). Conditional on it, the offsets are independent with law \(\mu_t\). For each test point \(z\), Hoeffding's inequality bounds the \(p\)-th moment of the empirical error by \((C\sqrt{p/s}\,\|f\|_\infty)^p\), by integration of its tail. Integrating over \(\sigma_t\) and using Markov's inequality makes the probability of violating the norm bound at most \(1/2\) after increasing \(C\). The expected \(\pi\)-mass of valid centers is at least \(\frac12\sum_t\pi(t)\alpha_t^s\ge\alpha^s/2\). Some offsets attain this mass.

The same empirical function approximates all the local convolutions on \(T\), with separate test laws allowed. The target convolution still depends on the center \(t\). Deducing translation invariance of a single shared convolution, as required in the usual almost-periodicity increment, would need another argument.


### Transfer from product caps to prime cyclic groups

For an integer law \(P\), let \(C_d(P)\) be the supremum of \(P^{\otimes d}(S)\) over three-term-progression-free \(S\subseteq\mathbb Z^d\). Suppose \(0<H(P)<\infty\) and \(P(|x|>u)=o(1/\log u)\). For some \(c=c(P)>0\) and every sufficiently large prime \(q\),
\[
 \sup_{\substack{A\subseteq\mathbb Z/q\mathbb Z\\A\ {\rm progression\text{-}free}}}\frac{|A|}{q}
 \le 3 C_{\lfloor c\log q\rfloor}(P). \tag{2}
\]
Indeed, take \(d=\lfloor c\log q\rfloor\). For \(X\sim P^{\otimes d}\), Markov's inequality gives \(-\log P^{\otimes d}(X)\le2dH(P)\) with probability at least \(1/2\). The probability that some \(|X_i|\ge q/2\) is \(o(1)\) by the tail hypothesis. The intersection \(T\) of the two good sets has mass at least \(1/3\) and at most \(e^{2dH(P)}\) elements. Its reduction modulo \(q\) is injective. Choose \(c\) with \(4cH(P)<1\). A uniformly random linear map from \((\mathbb Z/q\mathbb Z)^d\) to \(\mathbb Z/q\mathbb Z\) collides on a given distinct pair of elements of \(T\) with probability \(1/q\). A union bound gives a map \(\phi\) injective on \(T\). For a uniform shift \(b\), the expected \(P^{\otimes d}\)-mass of \(T\cap\phi^{-1}(A-b)\) is at least \(|A|/(3q)\). Each such intersection is an integer cap because \(\phi\) preserves midpoint relations and is injective on \(T\). This proves (2).

The mixture law preceding (1) satisfies the tail hypothesis. With \(l=\lfloor\log_2 u\rfloor\), the components with \(m\ge l/2\) have combined weight \(O(1/[l\log^2 l])\). Those with \(m<l/2\) each have tail \(O(2^m/u)=O(u^{-1/2})\) by the Cauchy upper bound. An interval cap in \([N]\) embeds into any prime cyclic group of order between \(2N\) and \(4N\). Thus a bound \(C_d(P)\le\exp(-c_1d^{1/6})\) for this specific product law would remove the logarithmic correction in the unrestricted integer upper bound. The proved estimate (1) gives a weaker exponent.


### Independent coordinate positions give a stronger product bound

For the fixed finite-entropy law used in (1), one actually has
\[
 C_d(P)\le C\exp\!\left(-c\frac{d^{1/6}}{\sqrt{\log(2d)}}\right). \tag{3}
\]
Draw the \(d\) coordinate \(K\)-term progressions used to prove (1). This time, after drawing the progressions, choose a position uniformly and independently in each coordinate. The resulting vector still has law \(P^{\otimes d}\). Let \(J\) be the number of moving coordinates. Conditional on the progressions, the sampled vector is uniform on a proper integer grid with \(J\) axes of length \(K\). The conditional density of any cap is at most
\[
 2^J\,\frac{r_3((2K)^J)}{(2K)^J}.
\]
Indeed its pullback to \(\{0,\ldots,K-1\}^J\) contains no nonconstant midpoint relation. Packing this grid in radix \(2K\) creates no additional midpoint relations, by successively reducing each signed digit modulo \(2K\).

Put \(t=d^{1/6}/\sqrt{\log d}\) for large \(d\), and take a small fixed \(\eta>0\). Choose \(K=2^l\) so that \(\mathbb EJ\sim\eta t\). This can be done because \(p_{2^l}=(1-(1-e^{-8})/8)\sum_{m\ge l} w_m\asymp1/[l(\log l)^2]\), and consecutive tails have ratio tending to one. Then \(\log K\asymp d/[\eta t(\log d)^2]\). The implicit comparison constants can be taken independent of fixed \(\eta\) as \(d\) tends to infinity. A binomial Chernoff bound places \(J\) between \(\eta t/2\) and \(2\eta t\) outside an event of probability \(O(e^{-c\eta t})\). Throughout that range \(\log((2K)^J)\asymp d/(\log d)^2\). The sixth-root interval theorem bounds the interval density by \(Ce^{-c_1t}\) for an absolute \(c_1>0\). Taking \(2\eta\log2<c_1/2\) absorbs the radix factor and proves (3). This use of all active axes improves the single-line exponent in (1).

A dimension-dependent model can preserve the same logarithmic factor as the interval theorem in both directions. Put \(t=(d/\log d)^{1/6}\), \(p=\eta t/d\), \(K=\lfloor\exp(1/p)\rfloor\), and \(P_d=(1-p)\delta_0+p\,\mathrm{Unif}(\{1,\ldots,K\})\), for \(d\) sufficiently large. Then \(H(P_d)=O(1)\). The preceding independent-position argument now has \(J\sim\mathrm{Binom}(d,p)\), and for \(J\) between \(\eta t/2\) and \(2\eta t\), \(\log((2K)^J)\asymp d\). It yields \(C_d(P_d)\le Ce^{-ct}\). Conversely the proof of (2) applies with \(d=\lfloor c_0\log q\rfloor\) for sufficiently small absolute \(c_0\), since the single-site entropies are bounded uniformly and \(K<q/2\). A stronger cap estimate for this family would therefore have an unrestricted integer consequence.

In this latter model the conditional grid problem can also be seen directly. If \(\rho_j(K)\) is the maximum cap density in the \(j\)-dimensional positive integer \(K\)-grid, then
\[
 \max_{0\le j\le d}\Pr(J=j)\rho_j(K)
 \ \le\ C_d(P_d)\ \le\ \mathbb E\rho_J(K).
\]
The upper bound follows by conditioning on the active coordinate set. For the lower bound, keep exactly \(j\) active coordinates and choose an optimal grid cap separately on each support. In an arithmetic progression of nonnegative vectors, the midpoint support is the union of the endpoint supports. When the three supports have equal size, they must coincide. Hence the union of the chosen caps is progression-free. This identifies which finite-dimensional extremal estimate would still need improvement.

