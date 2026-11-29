# How much density gain can the original spectrum see?

For an odd prime $P$, let $r(P)$ be the maximum size in the integer interval $[0,P)$, and put $L=\log(P/r(P))$. There are three-term-progression-free subsets of the cyclic group $\mathbb Z/P$ with density $\exp(-(1+o(1))L)$ for which every bounded-rank Bohr set of radius $L^{-O(1)}$, including its translates, has density at most $1+o(1)$ times the global density. The construction gives explicit size and scale tradeoffs. The comparison with a true maximum is on the logarithm of the density.

## Independent translates

Let $0<\tau\le1/4$ and take an integer $R\ge2$ with $w=\lfloor\tau P/(1000R^2)\rfloor\ge2$. Fix a family $\mathcal W$ of $H\ge1$ nonempty subsets of $\mathbb Z/P$. There is a cyclic progression-free $A$ with
\[
 |A|\ge c\frac{\tau}{R} r(P)
\]
such that every $W\in\mathcal W$ of density
\[
 \mu(W)\ge\frac{3\log(8H)}{R\tau^2}
\]
satisfies $|A\cap W|\le(1+3\tau)|A|\mu(W)$. The positive constant $c$ is absolute.

Take an interval maximum $B\subset[0,w)$. Choose $R$ independent uniform centers $c_i\in\mathbb Z/P$. For each ordered triple $(i,j,k)$ whose entries are not all equal, mark a conflict when $c_i+c_j-2c_k$ has a representative in $[-2w,2w]$. The defining linear form is uniform even if two indices coincide, since $P$ is odd. The expected number of conflicts is at most $R^3(4w+1)/P\le\tau R/200$. Mark the indices appearing in any conflict. With probability at least $0.9$ at most $\tau R$ indices are marked.

For each fixed $W$, the independent variables $X_i=|(c_i+B)\cap W|/|B|$ belong to $[0,1]$ and have mean $\mu(W)$. The scalar Chernoff bound gives
\[
 \Pr\bigl[\textstyle\sum_i X_i>(1+\tau)R\mu(W)\bigr]
 \le \exp(-R\mu(W)\tau^2/3).
\]
A union bound over the tested sets leaves a common realization satisfying the intersection bounds and the previous conflict bound. Retain the translates with unmarked labels. They are pairwise disjoint because an equality between two bands produces a conflict with a repeated label, and their union $A$ has no nonconstant progression. Within one translate this follows from $2w<P$ and the choice of $B$. Across translates a midpoint equation gives a marked conflict. Thus $|A|\ge (1-\tau)Rr(w)$. Partitioning $[0,P)$ into $\lceil P/w\rceil$ pieces gives $r(P)\le\lceil P/w\rceil r(w)$. The intersection bound follows since $(1+\tau)/(1-\tau)\le1+3\tau$ for $\tau\le1/4$.

All translates of origin-centered Bohr boxes of rank at most $d\le P$, even with individual widths, form a family of cardinality at most $P^{O(d+1)}$. Choose the center, the frequencies and integer thresholds for the centered residues. A box with widths at least $\rho\in(0,1]$ contains a translate of the common-radius box of density at least $(\rho/4)^d$. Consequently a fixed relative gain implies
\[
 d\log(4/\rho)\ge \log R-O\bigl(\log((d+1)\log P/\tau)\bigr).
\]
This holds simultaneously for the ranks under consideration by applying the union bound to each rank with failure probability at most $1/(8P)$, adding $\log P$ inside the Chernoff threshold. One can take $R=\lfloor\exp(L/\log L)\rfloor$ and $\tau=1/\log L$. Raghavan's Theorem 1.4 gives $r(P)\le P\exp(-c(\log P/\log\log P)^{1/6})$, which implies $\log\log P=O(\log L)$, and Behrend's lower bound ensures $L=O(\sqrt{\log P})$. These choices keep the loss in $\log(P/|A|)$ at $o(L)$. For fixed positive gain and a fixed lower bound on the box radius, a successful test requires rank $\Omega(L/\log L)$. [Raghavan, Theorem 1.4](https://arxiv.org/abs/2603.27045) · [Behrend](https://doi.org/10.1073/pnas.32.12.331)

A variant controls all individual Fourier coefficients quantitatively. For fixed $\tau$ replace the width with $\lfloor P/(100R^3)\rfloor$. With probability greater than $0.9$ there are no conflicts at all. For each nonzero frequency $k$ the complex numbers $e^{2\pi i k c_j/P}$ have mean zero. Hoeffding's inequality for their real and imaginary parts and a union bound over $k$ give a realization with no conflicts and
\[
 \max_{k\ne0}|\widehat{\mu_A}(k)|\ll \sqrt{\log P/R}.
\]
Indeed the normalized coefficient of the union is the normalized coefficient of $B$ times the average of these phases. Now $|A|\gg r(P)/R^2$, which again has logarithmic deficit $(1+o(1))L$ for the same $R$. The same Chernoff argument for test sets can be imposed simultaneously.

## Frequency energy and gain

Here the Fourier transform uses normalized Haar measure. Let $A$ be a nonempty subset of any finite abelian group and let $\Lambda$ be a dissociated set of characters. Suppose $K$ is a nonempty averaging set for which $|1-\chi(k)|\le1/2$ for every $k\in K,\chi\in\Lambda$. Then
\[
 \log\|\mu_A*\mu_K\|_\infty
 \ge \frac{1}{16}\sum_{\chi\in\Lambda}|\widehat{\mu_A}(\chi)|^2.
\]
Write $F=\mu_A*\mu_K$. Choose complex $c_\chi$ of size $|\widehat F(\chi)|$ with $\mathbb E F\operatorname{Re}(c_\chi\chi)=|\widehat F(\chi)|^2$. The product $R=\prod_{\chi\in\Lambda}(1+\operatorname{Re}(c_\chi\chi)/2)$ is positive and has mean one by dissociation. Jensen's inequality gives $\log\|F\|_\infty\ge\log\mathbb E FR\ge\mathbb E F\log R$. Apply $\log(1+x)\ge x-x^2$ for $|x|\le1/2$ to each factor. The resulting lower bound is $\sum|\widehat F(\chi)|^2/4$. The phase condition gives $|\widehat{\mu_K}(\chi)|\ge1/2$. This is the entropy argument behind Chang's lemma, applied after smoothing.

In Raghavan's Proposition 4.2, relative density $\alpha$ increases by a factor $\sigma$, rank grows by $O(\log^4(2/\alpha))$, and the logarithmic radius loss is $O((1+\log\sigma)\log(2d\log(2/\alpha)))$ at rank $d$. If rank growth could instead be bounded cumulatively by $O(\log(1/\alpha_0))$ starting from density $\alpha_0$, the same radius accounting and Bohr cardinality bound would give $\log P=O(\log^2(2/\alpha_0)\log\log(4/\alpha_0))$ for caps. The energy inequality explains how a positive fraction of new frequencies with large normalized coefficients of $A$ could pay for their rank. The Fourier-uniform construction above has vanishing total energy on every list of polynomially many nonzero frequencies. The example still has a large gain on a narrow interval around one surviving band, so a strategy crediting the full logarithm of a large gain remains possible. Raghavan's proof uses the spectrum of an auxiliary almost-period set. Connecting that spectrum to density gains of the original cap at the required rate remains open. Even the conditional bound just described would concern the logarithmic exponent and would leave the requested relative asymptotic equivalent open. [Raghavan, Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4)

## A sharp cost for sifting an arbitrary autocorrelation

The product of the two logarithmic density losses in sifting can be of order $h^4$ when the input has logarithmic density loss of order $h$ and a large $h$-th autocorrelation moment. The following example is in the Boolean cube and concerns a general analytic implication. It leaves open how much smaller this cost can be for integer progression-free inputs. The product is the quantity that occurs in the Croot–Sisask rank estimate after controlling self-energies. [Raghavan, Lemma 4.5 and Theorem 4.9](https://arxiv.org/html/2603.27045v3#S4)

Let $h$ run through large even integers, $m=h^3$, $w=(m-h^2)/2$, and $A=\{x\in\mathbb F_2^m:|x|\in\{w,w+1\}\}$, where $|x|$ is Hamming weight. Write $\alpha=\mathbb P(A)$ and $F(d)=\mathbb P(x,x+d\in A)/\alpha^2$ for uniform $x$. Then
\[
 \log(1/\alpha)=h/2+O(\log h),\qquad
 (\mathbb E F^h)^{1/h}\ge e^{1/2-o(1)}.
\]
If nonempty $Y,Z\subseteq\mathbb F_2^m$ satisfy $\mathbb P_{Y\times Z}(F(y-z)\ge 17/16)\ge 1/2$, then
\[
 \log(1/\mathbb P(Y))\log(1/\mathbb P(Z))\ge c h^4
\]
with an absolute $c>0$. The conclusion allows the two densities to be arbitrarily different.

To compute $F$, put $M=m+1$, $s=m-2w-1=h^2-1$, and let $p_n(s)$ denote the probability that $n$ independent unbiased signs sum to $s$. Pascal's identity gives $\alpha=2p_M(s)$. For an even distance $t=2i$, the intersection size is
\[
 \binom{2i}{i}\binom{m-2i+1}{w+1-i}.
\]
At the preceding odd distance $2i-1$, counting the two possible changes of weight gives the same number. Consequently at either distance the normalized autocorrelation is $p_t(0)p_{M-t}(s)/(2p_M(s)^2)$. The intersection sizes decrease with the distance. Indeed wherever the numerator for the next even distance is nonzero, its ratio to the current numerator is
\[
 \frac{t+1}{t+2}\frac{(M-t)^2-s^2}{(M-t)(M-t-1)}\le1.
\]
The last inequality follows from $(t+1)s^2\ge(t+2)M$, since $s^2\ge2M$ for large $h$. Once $M-t<s$ all later intersection sizes vanish.

For $n\asymp m$ of admissible parity and $|s'|=O(h^2)$, Stirling's formula gives
\[
 p_n(s')=\sqrt{2/(\pi n)}\exp(-{s'}^2/(2n))\bigl(1+O(1/h)\bigr).
\]
The error follows by expanding the even Bernoulli entropy through second order; the logarithmic remainder is $O(n^{-1}+{s'}^2/n^2+{s'}^4/n^3)$. For any fixed $a$, take the nearest even $t$ to $m(1-a/h)/2$. The expression for $F$ has prefactor $M/(2\sqrt{t(M-t)})=1+O(h^{-2})$ and logarithmic exponential factor $s^2/M-s^2/(2(M-t))=a+O(h^{-1})$. Thus $F(t)\to e^a$. At $a=1$, the uniform probability of this one distance is $\exp(-h/2+O(\log h))$, proving the asserted moment bound. At $a=1/32$, $e^a<17/16$. Monotonicity now gives, for all sufficiently large $h$,
\[
 F(y-z)\ge17/16\ \Longrightarrow\
 D(y,z):=\sum_{i=1}^m(-1)^{y_i+z_i}\ge c_0m/h,\qquad c_0=1/64.
\]

Write $b_Y=\log(1/\mathbb P(Y))$ and $b_Z=\log(1/\mathbb P(Z))$. For $\lambda>0$ let $\rho=\tanh\lambda$. Weighting a uniform pair by $e^{\lambda D}/(\cosh\lambda)^m$ gives exactly the $\rho$-correlated product of unbiased bit pairs. Two-function hypercontractivity, applied with exponents $1+u,1+v$ and $uv=\rho^2$, gives
\[
 \mathbb E_{Y\times Z} e^{\lambda D}
 \le (\cosh\lambda)^m
 \exp\bigl(u b_Y+v b_Z\bigr)
 \le (\cosh\lambda)^m\exp\bigl(2\rho\sqrt{b_Yb_Z}\bigr),
\]
where the second bound uses the optimal choice of $u,v$, with a limit for zero entropy. [Bonami](https://aif.centre-mersenne.org/articles/10.5802/aif.357/) · [Full real hypercontractivity range](https://par.nsf.gov/servlets/purl/10239555)

If at least half the pairs have $F\ge17/16$, this expectation is at least $e^{\lambda c_0m/h}/2$. Using $\log\cosh \lambda\le\lambda^2/2$, $\tanh\lambda\le\lambda$ and $\lambda=c_0/h$ yields
\[
 2\sqrt{b_Yb_Z}\ge\frac{c_0m}{2h}-\frac{h\log 2}{c_0}.
\]
The right-hand side is of order $h^2$, proving the product bound.

## Selecting a low-rank increment from many weak biases

Let $A$ be any nonempty subset of a finite abelian group with density $\alpha$. Suppose $m$ dissociated characters $\chi_i$ have average $r>0$ of $|\widehat{\mu_A}(\chi_i)|$. For every integer $1\le k\le mr/16$ there is a sublist $I$ of $k$ characters such that, for the Bohr set $K_I=\{z:|1-\chi_i(z)|\le r/16\ (i\in I)\}$,
\[
 \max_x \frac{|(x+K_I)\cap A|}{|K_I|}
 \ \ge\ (1+r/4)^k\alpha .
\]
In particular, a pool of $m\gg r^{-2}$ weakly biased independent coordinates gives a constant gain using $O(1/r)$ coordinates. The conclusion applies to arbitrary finite abelian groups.

Choose unit phases $c_i$ so $w_i(x)=1+\operatorname{Re}(c_i\chi_i(x))/2$ has $\mu_A$-mean $1+|\widehat{\mu_A}(\chi_i)|/2$. All these functions lie in $[1/2,3/2]$. Choose $k$ indices without replacement. For fixed $x$, the conditional expected next factor is at least
\[
 b(x)=\max\left(0,m^{-1}\sum_i w_i(x)-3k/(2m)\right).
\]
This follows by excluding at most $k$ terms of size $3/2$ and dividing by at most $m$. The factors are nonnegative. Iterated conditional expectation gives $\mathbb E_I\prod_{i\in I}w_i(x)\ge b(x)^k$. Jensen's inequality now gives some $I$ with
\[
 \mathbb E_{x\in A} R_I(x)\ge(1+r/2-3k/(2m))^k,
 \qquad R_I=\prod_{i\in I}w_i .
\]
The Haar mean of $R_I$ is one by dissociation. If $z\in K_I$, then $w_i(x+z)\ge(1-r/16)w_i(x)$ since $w_i(x)\ge1/2$. Average $R_I(x+z)$ over $A\times K_I$. Bounding this average above by the largest translated density on $K_I$ divided by $\alpha$, and below by $(1-r/16)^k\mathbb E_A R_I$, proves the result: $(1-r/16)(1+13r/32)\ge1+r/4$ for $0<r\le1$.

For the two adjacent Hamming layers above, the $m$ coordinate characters have bias $(1+o(1))/h$. A constant density gain exists on a translate of a subgroup of codimension $O(h)$ despite the $\Omega(h^4)$ entropy product for arbitrary rectangles targeting the high autocorrelation level. A general route to an improved integer bound would have to derive a similarly economical increment from the progression-free hypothesis, or recognize another structure when the original Fourier biases are tiny.

## Restrictions on the Fourier transform of a relative extremizer

Fix $k\ge3$. Suppose $A\subset\{0,\ldots,N-1\}$ is progression-free and
$|A|\ge c r_k(N)$, and embed the interval in a prime group of order
$2N<p\le4N$. Write $\mu$ for the probability measure uniform on $A$.
In particular $\widehat\mu(0)=1$.

For every $B\subset A$, the finite compression theorem gives
\[
 |B|\le 2r_k(32|B+B|).
\]
The sumset has the same cardinality in the integers and in the prime group.
To prove compression, multiply all elements by a random residue modulo a
larger prime, round into $32|B+B|$ bins, and delete a center $y$ if a
sum other than $2y$ rounds close enough to create a new midpoint at $y$.
At least half the centers survive for a suitable residue. Every progression
of bin indices then lifts to an integer progression in either orientation.
The finite compression and all-$k$ transfer are kernel-checked in
[Erdos142SumsetModel.lean](Erdos142SumsetModel.lean).

Let $\nu=1/\lceil\log_2 k\rceil$. The padded product construction with
the usual Rankin lower bound shows that for $1\le m\le N$,
\[
 \frac{r_k(m)}{r_k(N)}
 \le C_k\frac mN\exp\!\big(C_k(\log(2N/m))^\nu\big).
 \tag{1}
\]
Indeed, in base $2m$ one may use a progression-free low-digit set in
$\{0,\ldots,m-1\}$ and a progression-free high-digit set of size
$r_k(\lfloor N/(2m)\rfloor)$. The first is an interval of length half
the base, so two possible signed low-digit steps cannot differ by the base.
For $m>N/2$, monotonicity suffices. Even without Rankin, the elementary
inequality $2^j r_k(m)\le r_k(3^jm)$ shows that for any fixed
$b>0$, every $B\subset A$ of size at least $b|A|$ has
$|B+B|\ge\delta_{b,c}p$. This holds uniformly over the whole interval
sequence.

**The spectrum above $2/\pi$.** Fix $\tau>2/\pi$. There are at most
$O_{k,c,\tau}(1)$ frequencies with $|\widehat\mu(\lambda)|\ge\tau$.
Here the bound controls the entire number of frequencies. It also applies
to a list of distinct frequencies whose average absolute coefficient is at
least $\tau$.

To see this, take $m$ distinct frequencies $\lambda_i$ with average bias
at least $\tau$. Choose unit phases so that the average over $A$ of
\[
 H(x)=m^{-1}\sum_i\cos(2\pi(\lambda_i x/p-\phi_i))
\]
is at least $\tau$. Fix $2/\pi<\tau'<\tau$. Since $H\le1$,
the set $B=\{x\in A:H(x)\ge\tau'\}$ has relative size at least
$(\tau-\tau')/(1-\tau')$. For every $s=x+z\in B+B$, the addition formula
for two cosines gives
\[
 \tau'\le\tfrac12(H(x)+H(z))
 \le Q(s):=m^{-1}\sum_i
 |\cos(\pi(\lambda_i s/p-2\phi_i))|.
\]
The constant Fourier coefficient of $u\mapsto|\cos(\pi u)|$ on the circle
is $2/\pi$, and its cosine coefficients have absolute values
$4/(\pi(4n^2-1))$ for $n\ge1$, with sum $2/\pi$.
For $p\nmid n$, the functions with frequencies $n\lambda_i$ are
orthogonal on the prime group. Thus the $L^2$ norm of their
phase-weighted average is $m^{-1/2}$. The sum of the absolute coefficients
with $p\mid n$ is $O(p^{-2})$. The triangle inequality gives
\[
 \|Q-2/\pi\|_2\le 2/(\pi\sqrt m)+O(p^{-2}).
\]
Combining this with the uniform positive lower bound on $|B+B|/p$
bounds $m$ in terms of $k,c,\tau$ alone. Finitely many intermediate
small primes can be absorbed into the same bound. For the particular
sumset test used here, the threshold has a geometric explanation.
Uniform measure on a half-circle has first Fourier bias $2/\pi$ and
its support added to itself has full circle measure.

**Energy along a doubling orbit.** For every nonzero $\lambda\in\mathbb Z/p$
and $2^J\le p$,
\[
 \sum_{j=0}^{J-1}|\widehat\mu(2^j\lambda)|^2
 \ll_k \log(2/c)+(1+J)^\nu.
 \tag{2}
\]
More generally, when $1\le U\le p$, any dissociated subset of
$\{j\lambda:|j|\le U\}$ has total squared bias bounded by
$O_k(\log(2/c)+(\log(2U))^\nu)$. Use
$K=\{x:\|\lambda x/p\|\le1/(16U)\}$. Each tested character differs
from 1 by at most $2\pi/16<1/2$ on $K$. Furthermore
$|K|\asymp p/U$, even when the rounding leaves a single point.
For any translate of $K$, the sumset of its intersection with $A$ has
size $O(p/U)$, by doubling the interval of residues. Compression and (1)
bound $\|\mu_A*\mu_K\|_\infty$ relative to Haar measure by
$C_kc^{-1}\exp(C_k(\log(2U))^\nu)$. The smoothed Chang inequality above
proves the claim. Binary expansions show that $\{2^j\lambda:0\le j<J\}$
is dissociated when $2^J\le p$.

**Isolated pairs can carry the entire signed deficit.** There are
nonnegative mean-one functions on prime groups having normalized
three-term progression count tending to zero, for which every nonzero
doubling orbit has at most two consecutive nonzero Fourier coefficients.
For a direct calculation take $p>16^{d+2}$, frequencies $16^j$,
$0\le j<d$, and set
\[
 f(t)=1+2a\cos(2\pi t)-2a\cos(4\pi t),\qquad
 F(x)=\prod_{j<d}f(16^j x/p),\quad 0<a\le1/8.
\]
All values of $f$ are positive. The Fourier support of $F$ consists
of signed base-16 sums with digits in $\{-2,-1,0,1,2\}$. These
representations are unique, and both the doubling and quadrupling
comparisons among represented sums have no carries or modular wrap.
Thus if $v,2v,4v$ all belong to the support, then $v=0$. The
signed Fourier formula factors coordinatewise,
\[
 \mathbb E_{x,t}F(x)F(x+t)F(x+2t)
  =\sum_v\widehat F(v)^2\widehat F(-2v)=(1-2a^3)^d.
\]
With $a=d^{-1/4}$ for large $d$, the signed sum away from zero is
$-1+o(1)$, and every individual nonzero normalized Fourier coefficient
is at most $a=o(1)$. All the Fourier positive-definiteness identities
of a nonnegative function hold in this example. The diagonal contribution
for an actual progression-free subset is much smaller than the count
provided by this model.

The same obstruction can also retain a uniform lower bound on the sumset of
*every* subset of positive mass. Use the cyclic group given by the Chinese
remainder theorem,
\[
 G=\prod_{i=1}^d\mathbb Z/p_i,\qquad
 F(x)=\prod_{i=1}^d f(x_i/p_i),\qquad d\mu=F\,dm_G ,
\]
where the primes are distinct and greater than \(\max(d^3,11)\), and \(m_G\)
denotes Haar probability. Independence gives the same value
\((1-2a^3)^d\) and the same bound of two consecutive nonzero coefficients.
In addition, simultaneously for all \(B\subset G\),
\[
             m_G(B+B)\ge \mu(B)-\sum_{i=1}^d 1/p_i .             \tag{3}
\]
In fact (3) works for any product measure whose one-coordinate densities
with respect to Haar measure are at most 2.

Here is a fiber-compression proof. Begin with an input \(B\) and an output
\(W=B+B\). Process one finite cyclic coordinate of order \(p_i\) at a time.
For each fiber \(U\) of the input replace it by the real interval
\([0,(\mu_i(U)-1/p_i)_+)\), and for each output fiber \(W_s\) use
\([0,|W_s|/p_i)\). Arithmetic in each processed real coordinate means
taking the average of the two inputs. Arithmetic in the remaining residue
coordinates means taking their sum. Suppose two input fibers \(U,V\)
correspond to the output fiber \(W_s\) under those operations on the other
coordinates. The previous inclusion implies \(U+V\subset W_s\).
If both new input intervals are nonempty, Cauchy–Davenport gives
\[
 \frac{|W_s|}{p_i}\ \ge\
 \min\!\left(1,\frac{|U|+|V|-1}{p_i}\right)
 \ \ge\ \frac{\mu_i(U)+\mu_i(V)}2-\frac1{p_i}.
\]
The second inequality uses the coordinate density bound and
\(\mu_i(U),\mu_i(V)\le1\). Consequently the average of the two new
intervals is contained in the new output interval. Empty input intervals
contribute no pair. Fubini's theorem shows that this operation preserves
the output measure and loses at most \(1/p_i\) in input measure, using the
remaining product densities for the input and Haar measure for the output.
After all coordinates have been processed the output contains every
midpoint of two input points. In particular it contains the input, proving
(3). For a product of circles the same proof has zero error, since
\(|U+V|\ge\min(1,|U|+|V|)\) for measurable positive-measure fibers
(with outer measure if necessary).

This cyclic model has composite order. The preceding base-16 example
gives the exact isolated-frequency property at prime order. In the
cyclic model, (3) also bounds the cardinality of the ordinary integer
sumset after choosing the representatives in \([0,|G|)\).

The prime example can be sampled as an actual set of exactly the interval
extremal cardinality at every sufficiently large prime. Put
\(\alpha=r_3(p)/p\), \(h=\log(1/\alpha)\), fix \(0<a\le1/8\), and take
\[
 d=\left\lfloor\frac{h}{2\log(1+4a)}\right\rfloor .
\]
Roth gives \(h\to\infty\), and Behrend gives \(h=O(\sqrt{\log p})\),
so \(p>16^{d+2}\). Independently include each \(x\) with probability
\(\alpha F(x)\le\sqrt\alpha\). Hoeffding and a union bound over the \(p\)
frequencies give, with probability tending to one,
\[
 \max_\xi\left|p^{-1}\sum_x
 (1_{S}(x)-\alpha F(x))e^{-2\pi i\xi x/p}\right|
 \le C\sqrt{\log p/p}.
\]
The expected number of ordered nonconstant progressions in \(S\) is
at most \(p^2\alpha^3(1-2a^3)^d\), since their three sites are distinct.
Markov's inequality gives a realization satisfying the displayed Fourier
bound and at most twice the expected-count upper bound. The zero Fourier
mode shows that \(\big||S|-r_3(p)\big|=O(\sqrt{p\log p})\).
Add or delete this many sites to obtain exact cardinality \(r_3(p)\).
Each site affects at most \(3p\) ordered progressions and changes each
unnormalized Fourier sum by at most one. Consequently for some fixed
\(c_a>0\) the resulting set has at most \(p^2\alpha^{3+c_a}\) nonconstant
ordered progressions. Every nonzero doubling triple of normalized
Fourier coefficients has at least one member of size
\(O(\alpha^{-1}\sqrt{\log p/p})=p^{-1/2+o(1)}\). These two properties
therefore coexist at exactly the extremal cardinality. The example leaves
a gap between this count and the zero nonconstant progressions of an
actual maximizer. Indeed in an odd prime cycle, any nonempty proper
indicator has nonzero Fourier coefficients at every nonzero frequency by
the irreducibility of the \(p\)-th cyclotomic polynomial; the numerical
noise floor is essential when passing from the positive model to a set.

**Angular interval concentration.** Fix \(0<a<1/2\) and \(\delta>0\).
For a \(c\)-relative extremizer as above, only
\(O_{k,c,a,\delta}(1)\) frequencies \(\lambda\) admit any arc
\(I_\lambda\subset\mathbb T\) of length \(a\) with
\[
         \mu\{x:\lambda x/p\in I_\lambda\}\ge 2a+\delta .
\]
The bound allows a separate arc center at each frequency. If
\(2a+\delta>1\), the assertion is immediate.

Write \(\beta=2a+\delta/4<1\). There is a nonnegative trigonometric
polynomial of some fixed degree \(K\) majorizing the indicator of an arc
of width \(2a\) and having integral at most \(\beta\). For example,
first choose a continuous majorant supported in a slightly larger arc,
then uniformly approximate it by a real trigonometric polynomial and
add the uniform error. Translation gives the same degree and integral
for every arc center.

For \(p>K\), if a family of frequencies is unbounded in size, it admits
arbitrarily many members \(\lambda_1,\ldots,\lambda_m\) with no nonzero
relation \(\sum b_i\lambda_i=0\) for \(|b_i|\le K\). Indeed every frequency
excluded by a maximal such list satisfies a relation with a nonzero
coefficient of magnitude at most \(K\) on that frequency, so the entire
family has size at most \(m+2K(2K+1)^m\). Every choice of \(q\) distinct
frequencies from the list has the property that the Haar measure of the
simultaneous doubled-arc constraints is at most \(\beta^q\). Multiply
the majorants. Only their constant term survives integration.

Choose \(q\) labels independently with replacement. The expected
\(\mu\)-mass of the joint original constraints is at least
\((2a+\delta)^q\), by Jensen applied to the fraction of labels hit by
each point. A repeated label has probability at most \(q(q-1)/(2m)\).
For \(m\) sufficiently large in terms of \(q,a,\delta\), a distinct
choice therefore captures mass at least \((2a+\delta/2)^q\). Call that
portion \(B\). Its sumset is contained in the joint doubled constraints.
By compression, monotonicity and (1),
\[
 (2a+\delta/2)^q\le \mu(B)
 \le C_{k,c}\,\beta^q\exp(C_{k,a,\delta}(1+q)^\nu),
\]
when \(p\) is sufficiently large for this fixed \(q\). Taking \(q\)
large gives a contradiction, and bounded \(p\) only contributes boundedly
many frequencies. The proof also works for a fixed shape \(I\) which is
a finite union of arcs, with \(2a\) replaced by the measure of \(I+I\)
and a strict positive excess over that measure required.

A finite first-harmonic version of the large-spectrum calculation is
kernel-checked in [Erdos142ExtremalSpectrum.lean](Erdos142ExtremalSpectrum.lean).
If \(10r_k(N)<2^j|A|\) and a collection of frequencies has average
normalized bias at least \(4/5\), its cardinality is less than
\(8192\cdot3^j\) for any cyclic modulus \(2N\le p\le4N\).
