# Rectifying modular polynomial trajectories in dense masks

For each fixed degree $D\ge1$ and $0<\varepsilon<1/2$, there exist an integer $M$,
a finite union $T\subset[0,1)$ of intervals with total length at least
$1-\varepsilon$, and a threshold $K$ with the following property. If $k\ge K$
and $\{P(j)\}\in T$ for $1\le j\le k$, where $P$ is any real polynomial of degree
at most $D$, the sequence $\{MP(j)\}$ on the entire interval agrees with one
ordinary real polynomial of degree at most $D$. The same $M$ and $T$ work for
every trajectory and every coordinate. One may take
$K\le\exp(C_D\varepsilon^{-C_D})$ for some constant $C_D$ depending only on $D$.

There are also explicit quadratic masks. The table gives the raw intervals in
the circle, with the final endpoint $1/3$ excluded. In each case the folded
coordinate is $x$ on the lower band and $x-1/4$ on the upper band.

| Minimum length $k$ | Lower band | Upper band | Density |
|---|---|---|---|
| 11 | $[0,1853/18000]$ | $[3347/18000,1/3)$ | $751/3000$ |
| 12 | $[0,37/400]$ | $[209/1200,1/3)$ | $151/600$ |

Both densities exceed the $1/4$ from lifting a quadratic with the ordinary
third-difference stencil. Folding supplies an ordinary quadratic, so the next
squared radius has degree four with no alternating term. The degree-four
squaring step needs nine samples. At $k=11$ or $12$, introducing an alternating
constant at the quadratic stage would instead require sixteen samples at the
following degree-four stage in the flexible recurrence. [Recurrence and sample requirements](Erdos142FlexibleRadix.lean)

## Near-full masks for sufficiently long trajectories

Put $\delta=\varepsilon/2$ and $\eta=\varepsilon/4$. An orbit avoiding an interval
of length $\delta$ fails the $\delta^2/10$-equidistribution test. Indeed, the tent
function measuring distance to the complement of the omitted arc has Lipschitz
constant at most one, supremum at most $\delta/2$, and integral $\delta^2/4$.

Expand $P(j)=\sum_{r=0}^{D}\alpha_r\binom jr$. The quantitative Weyl theorem of
Green and Tao gives an integer $1\le q\le Q$, with $Q\le C_D\delta^{-C_D}$ chosen
uniformly in $P,k$, such that
$\|q\alpha_r\|_{\mathbb R/\mathbb Z}\le Q/k^r$ for $1\le r\le D$.
[Green and Tao, Proposition 4.3 and its proof](https://arxiv.org/html/0709.3562#S4)

Take $M$ to be the least common multiple of the positive integers up to $\lceil Q\rceil$.
For $r>0$ subtract from $M\alpha_r$ the integer obtained by multiplying a nearest
integer to $q\alpha_r$ by $M/q$. The residual $e_r$ has magnitude at most $MQ/k^r$.
It follows that $MP(j)$ modulo one is represented by the real polynomial
$R(j)=M\alpha_0+\sum_{r>0} e_r\binom jr$. For all $1\le j<k$,
\[
 |R(j+1)-R(j)|\le \frac{MQ}{k}\sum_{r=1}^D \frac1{(r-1)!}
 <\frac{3MQ}{k}.
\]
Define $T=[0,1-\delta]\cap\{x:\{Mx\}\in[\eta,1-\eta]\}$. Its measure is at least
$1-\delta-2\eta$. If $3MQ/k<2\eta$, the integer parts of consecutive $R(j)$ agree:
points in different integer translates of $[\eta,1-\eta]$ are separated by at
least $2\eta$. Thus $\{MP(j)\}=R(j)-\lfloor R(1)\rfloor$ on the entire window.
The bound for $K$ follows from $M\le\lceil Q\rceil!$, increasing $C_D$ to absorb
the logarithm. In particular, the loss of density tends to zero at least as a
negative power of $\log k$ when $D$ is fixed.

## Short-window quadratic certificates

Let $x_j=\{P(j)\}\in[0,1/3)$ for $0\le j<k$, $k\ge5$, where $P$ has degree
at most two. The stencil
\[
 (E-1)^3(E+1)=E^4-2E^3+2E-1
\]
has positive and negative coefficient sums equal to three. Its value on the
$x_j$ is an integer strictly between $-1$ and $1$, hence is zero. The recurrence
therefore gives $x_j=A+Bj+Cj^2+c(-1)^j$ on the whole window: the four displayed
basis sequences solve the monic recurrence and have independent first four values.
Because $\Delta^3 x_j=-8c(-1)^j$ is an integer of magnitude strictly below $4/3$,
one has $c\in\{-1/8,0,1/8\}$.

For each row of the table it is enough to check the initial window of the stated
length. In every window of that length, the quantity $c(-1)^j-h_j/4$ is then
constant over the window, where $h_j$ is the high-band indicator. Overlapping
windows propagate this equality.

To do the finite check, scale the raw phases by $3U$ where $U=6000$ for
the first row, $U=400$ for the second. Their two enclosing closed bands become
$[0,L],[H,U]$, with $(L,H)=(1853,3347)$ and $(111,209)$ respectively.
Subtract the alternating term $a(-1)^j$ where $a=3Uc\in\{-3U/8,0,3U/8\}$.
For any proposed binary band word the remaining values must lie on one quadratic.
For four indices $i_0<i_1<i_2<i_3$, use the integer weights
\[
 w_s=\frac{\prod_{t<u}(i_u-i_t)}{\prod_{t\ne s}(i_s-i_t)}.
\]
The sum of the four weighted quadratic values is zero by interpolation. The
allowed bands give integer lower and upper bounds on this sum. Reject the word
whenever these exclude zero. Enumerating prefixes and four-node tests gives
only the two constant words when $a=0$. At $a\ne0$ the only survivor has high
band exactly where $a(-1)^j>0$. Hence $c(-1)^j-h_j/4$ is constant in every
surviving case, proving the advertised ordinary quadratic lift. All tests use
integer arithmetic; feasibility of the surviving patterns is unnecessary.
[Exact certificate verifier](Erdos142QuadraticMask.py)

## An explicit density approaching one third

There is a short interpolation argument useful for lengths beyond the table.
For $L=4h+1$ with $h\ge4$, consider a window of $L$ positions and write
$x_j=P_2(j)+c(-1)^j$ as above. The values at $0,2h,4h$ contain the same
alternating offset. The last difference $P_2(4h)-P_2(4h-1)$ is a signed linear
combination of those three samples. Its coefficients sum to zero, the middle
coefficient is $-(4h-1)/(4h^2)$, and the other two are positive. The first
difference has the same coefficient bounds by time reversal. Every intermediate
difference is a convex combination of the first and last differences. The
width $1/3$ therefore gives
\[
 |\Delta P_2(j)| < b_h=\frac{4h-1}{12h^2}.
\]
Since $8c$ is integral, $4x_j$ modulo one agrees with $4P_2(j)$ plus a constant.
Delete from the raw interval the inverse image under multiplication by four of a
gap of width $4b_h$ centered at $2/3$. There is exactly one such preimage in
$[0,1/3)$, of width $b_h$. Consecutive lifted values differ by less than the
gap width, so the representative of $4x_j$ on the complementary arc has a
single polynomial lift across the window. One can choose the same branch cut
at its center in every window, hence the result holds for all $k\ge4h+1$ by
overlap. At $k=17$ this mask has density $1/3-5/64=49/192$. Taking
$h=\lfloor(k-1)/4\rfloor$ gives density $1/3-O(1/k)$.

## Use in a Rankin layer

Let $p_1,\ldots,p_n$ be distinct primes coprime to $M$ and lying between $b$
and $(1+\gamma)b$. By the Chinese remainder theorem the residues in different
coordinates are independent on a complete period of length $\prod p_i$. Retain
those residues $s_i$ for which $s_i/p_i\in T$. Each coordinate has
$\mu(T)p_i+O_T(1)$ choices, by counting lattice points in a fixed union of intervals.
For a trajectory $z_j$ given by an integer-valued real polynomial on the window,
the raw coordinates are phases of $z_j/p_i$. The folded digits
$p_i\{M z_j/p_i\}$ are ordinary integer samples of degree at most $D$ by the
rectification theorem. They lie in $[0,p_i)$ and determine the original residues,
since $p_i$ is coprime to $M$.

Consequently the sum of squared folded digits has degree at most $2D$ and takes
integer values in an interval of length $O(n b^2)$ for fixed $\gamma$. For the
explicit two-band fold one uses the integer digit $4s_i-p_i h_i+p_i$, which has
the same properties at odd moduli. Translating the admissible radii and averaging
preserves their share of this interval up to an absolute constant. If the
resulting radius sequence is constant and $k>2D$, the sum of squared real
polynomials is a constant polynomial by interpolation, so every coordinate is
constant. The Chinese remainder theorem then gives constancy on a complete
period. Cropping to a shorter interval and translating preserves ordinary
polynomial trajectories. This supplies effective radix loss $1/\mu(T)$, in
the limiting coefficient, at an unpolarized stage. One may use the prime
number theorem to get the requested $n$ coprime moduli in each fixed relative
interval when $b$ grows at least exponentially in $n$.

For example, holding the other two factors fixed in a three-stage construction
at length $11$, the quadratic factor changes from $4$ to $3000/751$. The
leading coefficient becomes
\[
 4\bigl(8\log(9/5)\log(3000/751)\log16\bigr)^{1/4}
\]
using the four-term outer mask. The eleven-term polynomial rectifier and its
CRT counting step have Lean proofs. The length-twelve two-band certificate uses
the integer verifier above. The quantitative Weyl argument is a paper proof.
[Eleven-term rectifier](Erdos142QuadraticMask.lean),
[quadratic CRT packing](Erdos142QuadraticPacking.lean),
[four-term construction](Erdos142Four.md)

## What an inverse theorem would have to detect

There is a uniform discrepancy estimate for near-maximizers on many lengths.
Write $r(N)=r_3(N)$ and let $A\subset[0,N)$ be progression-free with
$|A|\ge(1-\tau)r(N)$. If $m$ divides $N$, put
$t=N/m$ and $1+\eta=t r(m)/r(N)$. Subadditivity gives $\eta\ge0$.
Suppose a partition of the interval into $J$ ordinary arithmetic progressions
makes $S$ a union of pieces. Then
\[
 \left|\frac{|A\cap S|}{r(N)}-\frac{|S|}{N}\right|
 \le \tau+\eta+(1+\eta)\frac{J}{t}.
\]
Indeed, a piece of length $u$ contributes at most
$\lceil u/m\rceil r(m)$ points. Summing over the pieces of $S$ gives the
upper bound. Applying the same estimate to the complementary pieces and using
the lower bound on $|A|$ gives the lower bound.

For the preimage of a union of $L\ge1$ half-open circle arcs under
$x\mapsto\{x\theta+\beta\}$ one may take
$J\le C L(q+N\|q\theta\|)$ for every integer $1\le q\le N$, with an absolute
constant $C$. On each residue class modulo $q$, lift the rotation step to
$[-1/2,1/2]$. It advances monotonically along a real interval of length at most
$(N/q)\|q\theta\|$. Cutting at translates of all arc endpoints partitions this
chain into $O(L(1+(N/q)\|q\theta\|))$ monochromatic subprogressions.

In particular, write $N=2^j$, $w=\lfloor j^{1/4}\rfloor$, and $m=2^{j-w}$.
Outside $O(J^{7/8})$ indices in each interval $J\le j<2J$, one has
$\eta=O(J^{-1/8})$. In fact $D_i=\log(2^i/r(2^i))$ is nondecreasing and
$D_{2J}=O(\sqrt J)$ by Behrend. Each increment of $D$ is counted at most
$\lfloor(2J)^{1/4}\rfloor$ times in summing $D_j-D_{j-w}$ over the interval.
Markov's inequality gives the exceptional count, and $1+\eta=\exp(D_j-D_{j-w})$.
Consequently every $(1-o(1))$-maximizer simultaneously tracks ambient density in
all these charts with $L(q+N\|q\theta\|)=o(2^w)$. This also holds for any core
obtained by deleting $o(r(N))$ elements. It rules out concentration in
coarse major-arc masks omitting a positive fraction of the ambient interval.
Minor-arc charts and biases tending to zero require additional information.
[Growth estimates](Erdos142Doubling.md)

For a requirement containing the *entire* set there is a complementary
obstruction at every large length. Fix $0<\varepsilon<1$. Put
$\alpha=r(N)/N$ and $s=\lfloor\alpha^{-1/2}\rfloor$. For every prescribed
family of at most $\exp(\varepsilon s/16)$ subsets of $[0,N)$, all with
size at least $\varepsilon N$, there exists a progression-free $B$ with
$|B|=(1-o(1))r(N)$ meeting each member in at least $\varepsilon s/2$ points.
Take $s$ independent uniform anchors. Chernoff's inequality and a union bound
give the hitting property with probability $1-o(1)$. Behrend's lower bound
gives $s=N^{o(1)}$, so with probability $1-o(1)$ the anchors are distinct
and span no nonconstant progression, by a union bound costing $O(s^3/N)$.
Starting from a maximizer, keep the anchors and delete old non-anchor points
participating in mixed progressions. The expected old loss is
$O(sr(N)^2/N+s^2)=o(r(N))$. For progressions with one anchor, every old pair
specifies at most three positions for it. Every pair of anchors specifies at
most three positions for an old point. Markov's inequality completes the
construction.

For all real $\theta,\beta$ and all unions of $L$ arcs the family of distinct
preimages has size at most $(3N^2+1)(2N+1)^{2L+O(1)}$. The circular order of
the $N$ phases changes only when $\theta$ passes a rational of denominator at
most $N-1$, and ties at the boundaries can be counted as additional orders.
With one order fixed, each arc is specified by a pair of gaps. Thus for fixed
$L$ the hitting obstruction applies: the known logarithmic Roth bounds imply
$s/\log N\to\infty$. Here even $o(s)$ exceptional points cannot repair an
exact-chart classification, whereas discarding $o(r(N))$ allows discarding
all anchors. The discrepancy result above covers this latter tolerance on its
specified scales and frequencies.
[Raghavan, Improved Bounds for 3-Progressions](https://arxiv.org/abs/2603.27045)
