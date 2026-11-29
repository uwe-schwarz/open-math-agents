# How frequently can the progression-free density drop?

Fix $k\ge3$. Start at **any** integer $M\ge1$ and successively double the
interval length. For $0<\eta<1$, the number of the first $K$ doublings for
which
$$
r_k(2n)\le 2(1-\eta)r_k(n)
$$
is at most $C_k(1+K^\alpha)/[-\log(1-\eta)]$, where
$\alpha=1/\lceil\log_2 k\rceil$. The bound is uniform in $M$. In particular,
for three-term progressions at most $O_\eta(\sqrt K)$ of any $K$ consecutive
doublings lose a fraction $\eta$ of the density. This is a consequence of
known bounds, without a claim of priority.

## Finite estimate

Write $r=r_k$ and $n_j=2^jM$. Partitioning an interval into halves gives
$r(2n)\le2r(n)$. Thus the losses $\ell_j=\log(2r(n_j)/r(n_{j+1}))$ are
nonnegative. Their sum telescopes. Applying the product bound at the two
lengths $M$ and $2^{K-1}$, for $K\ge1$, gives
$$
\sum_{j=0}^{K-1}\ell_j
=\log\frac{2^K r(M)}{r(2^K M)}
\le\log\frac{2^K}{r(2^{K-1})}.
$$
The product bound uses two sets as the high and low digits of an integer.
The base is twice the low-digit range, so consecutive midpoint equations
split without carries. See [Fox and Pohoata, equation (2.2)](https://arxiv.org/html/1908.09905).

The Rankin construction in O'Bryant's bound gives
$r(x)\ge x\exp[-O_k(1+(\log x)^\alpha)]$. This bounds the last logarithm,
and each counted doubling costs at least $-\log(1-\eta)$. For $k=3$,
Mathlib's explicit Behrend bound yields
$\sum_j\ell_j\le\log 2+4\sqrt{(K-1)\log 2}$.
[O'Bryant's lower bound](https://arxiv.org/abs/0811.3057)

## What happens between those lengths?

Let $w\ge1$ be an integer and fix $K$ consecutive dyadic exponents beginning
at $J\ge2w$. Set $D_j=\log(2^j/r(2^j))$. For an exponent $j$ in this block
take $L=2^{j-2w}$ and $U=2^{j+2w}$. For every integer
$2^{j-w}\le n\le2^{j+w}$, partitions into blocks of length $L$ and $n$
give, with $\delta(x)=r(x)/x$,
$$
\frac{\delta(U)}{1+2^{-w}}
 \le \delta(n)\le (1+2^{-w})\delta(L).
$$
The center density $\delta(2^j)$ lies between $\delta(U)$ and $\delta(L)$.
Consequently the logarithmic error in replacing $r(n)$ with
$(n/2^j)r(2^j)$ is at most $D_{j+2w}-D_{j-2w}+\log(1+2^{-w})$.
When summed over all $K$ centers, each nonnegative difference $D_{i+1}-D_i$
occurs at most $4w$ times. The finite estimate bounds their total over the
enlarged block independently of $J$. Thus at most
$$
O_k\left(\frac{w(1+(K+4w)^\alpha)}{\varepsilon}\right)
$$
centers have error exceeding $\varepsilon+\log(1+2^{-w})$ anywhere in their
window. If $w\to\infty$ and $w=o(K^{1-\alpha})$, this gives relative error
tending to zero outside a vanishing fraction of every such block, by
choosing $\varepsilon$ tending to zero more slowly than $wK^{\alpha-1}$.

## Why the finite inequalities leave a gap

Here is an increasing real-valued comparison function with subadditivity,
the same product inequality, and sparse persistent doubling losses.
Put $\beta=1/3$. Linearly interpolate $h(j)=\lceil j^\beta\rceil$ on the
nonnegative integers to form $H(t)$. The sequence $h$ is subadditive since
$(i+j)^\beta\le i^\beta+j^\beta$. Its interpolation is subadditive as well.
To see this, round $s,t$ to their neighboring integers with their original
means, coupling their rounding so their sum rounds $s+t$ to one of its two
neighbors. Such a coupling takes the two round-up events to be disjoint
if their probabilities sum to at most one, and their complements disjoint
otherwise. Take expectations in the integer inequality.

For $0<c<\log 2$, define $F(x)=x\exp[-cH(\log_2 x)]$ for $x\ge1$.
Slopes of $H$ are zero or one, so $F$ increases and $F(x)/x$ decreases.
The latter gives $F(x+y)\le F(x)+F(y)$ by comparing both densities with
$F(x+y)/(x+y)$. Subadditivity of $H$ gives $F(2xy)\ge 2e^{-c}F(x)F(y)$.
Yet at every jump of $h$, of which there are infinitely many,
$F(2^{j+1})/(2F(2^j))=e^{-c}$. This comparison function is consistent
with the published three-term upper and lower envelopes. It illustrates
why the estimates above allow persistent exceptional scales. The periodic
density construction below gives an independent equivalent conditional on
eliminating those exceptions.
[Raghavan's upper bound](https://arxiv.org/abs/2603.27045) ·
[Elsholtz, Hunter, Proske and Sauermann's lower bound](https://arxiv.org/abs/2406.12290)

## Strict growth at every rational dilation above the golden ratio

Let $a,b$ be positive integers with $b^2>ab+a^2$. There is a constant $c>1$ such that $r_3(\lfloor bN/a\rfloor)\ge c\,r_3(N)$ for every sufficiently large $N$. For example, this gives strict relative growth at dilation $13/8$. The constant can depend on the dilation. [Lean theorem](Erdos142GoldenGrowth.lean)

Write $r=r_3$. Two intervals of lengths $u,v$ separated by a gap of length $\max(u,v)$ support independent progression-free subsets. An arithmetic progression crossing the gap would have a step longer than either interval and would need two points in one of them. Hence
$$
r(u)+r(v)\le r(u+v+\max(u,v)).
$$
Covering an interval by two adjacent intervals gives $r(u+v)\le r(u)+r(v)$. These inequalities transfer growth from one pair of lengths to another. Suppose $a=x+y$, $b=a+y$, and $0<x\le y$. Choose $K\ge2$, write $U=r(Kan)$, $V=r(Kbn)$, and set $D=V-U$. At any integer $i$ strictly inside the range $Kx$ to $Ky$ with $i+2\le Ky$, the two inequalities give
$$
r((i+1)n)+r((Ka-i)n)\le V,\qquad
r(in)+r((Ka-i)n)\ge U.
$$
Thus each interior increment is at most $D$. The increments at the two ends cost at most $r(n)$ each. Summing gives
$$
r(Kyn)\le r(Kxn)+(Ky)D+2r(n).
$$
[Finite transfer estimate](Erdos142GrowthTransfer.lean)

Keep an integer certificate that $(q+1)r(xtn)\le qr(ytn)$ for every $n$, at some fixed positive $q,t$. Choose $K$ divisible by $t$ and so large that $r(Kxn)\ge4q\,r(n)$ for all $n$. This follows from the product inequality $r(m)r(n)\le r(2mn)$ and the unboundedness of $r(m)$. Substituting the certificate into the transfer estimate gives $r(Kxn)\le2qKy D$. Since $U\le a\,r(Kxn)$ by covering, we obtain a certificate for $(a,b)$.

If $a<b<2a$ and $b^2>ab+a^2$, set $x=2a-b$ and $y=b-a$. Then $0<x<a$, $x<y$, and
$$
y^2-xy-x^2=b^2-ab-a^2>0.
$$
Induction on the smaller endpoint therefore reduces the assertion to a dilation of at least two, where the finite doubling certificate applies. Rounding a general interval length to a multiple of the certificate's scale costs at most a fixed additive error by subadditivity. Unboundedness of $r$ absorbs this error. The result gives one-sided growth and leaves the asymptotic equivalent of $r_3$ undetermined.

## Growth for every fixed progression length

Let $d=k-2$ for $k\ge3$. For every rational $\lambda>1$ satisfying $d\lambda(\lambda-1)>1$, there is a $c=c(k,\lambda)>1$ such that $r_k(\lfloor \lambda N\rfloor)\ge c\,r_k(N)$ eventually. This also gives the result for real dilations strictly above the same threshold by choosing a smaller rational dilation and using monotonicity. [All-length theorem](Erdos142GeneralGrowth.lean) · [Theorem for the upstream extremum](upstream/Erdos142GeneralBridge.lean)

Two intervals of lengths $u\le g$ and $v\le dg$ separated by a gap of length $g$ support independent $k$-progression-free sets. A progression crossing the gap would have step greater than $g$, hence at most one point in the first interval and at most $d$ points in the second. Thus $r_k(u)+r_k(v)\le r_k(u+v+g)$. [Packing inequality](Erdos142GeneralPacking.lean)

For a rational dilation $b/a$, write $y=b-a$ and, when positive, $x=a-dy$. The same comparing-and-summing argument as for $k=3$ applies over $Kx\le i\le Ky$. The first $d$ steps and the last step may now cost $r_k(n)$ each. The term $(d+1)r_k(n)$ is absorbed using $2^j r_k(n)\le r_k(3^jn)$, another consequence of the packing inequality. At $a=d$, $b=d+1$, the child interval starts at zero, so its entire mass contributes a positive parent increment. This gives the initial certificate for all larger dilations. Below that initial dilation the recursion replaces $(a,b)$ by $(x,y)$, which has smaller first entry and satisfies
$$
d y(y-x)-x^2 = db(b-a)-a^2.
$$
This proves the stated range by induction. For $k=4$ the threshold is $(1+\sqrt{3})/2$, and it tends to one as $k$ grows.

## Strict growth below the two-interval threshold

For every fixed $k\ge3$, some rational $\lambda>1$ satisfying $(k-2)\lambda(\lambda-1)<1$ and some $c>1$ satisfy $r_k(\lfloor\lambda N\rfloor)\ge c\,r_k(N)$ for all sufficiently large $N$. For $k=3$, the certified rational is about $4.96546\times10^{-76}$ below the golden ratio. This gives a uniform positive increase at that dilation. The limit of $r_3(\lfloor\lambda N\rfloor)/r_3(N)$ remains undetermined. [All-length theorem](Erdos142SubThreshold.lean) · [Explicit three-term dilation](Erdos142SubGolden.lean) · [Upstream extremum](upstream/Erdos142GeneralBridge.lean)

Write $d=k-2$. From child endpoints $x\le y$ form parent endpoints $a=x+dy$ and $b=a+y+1$. On the grid of spacing $n$, put $D=r_k(bn)-r_k(an)$. For every integer $x\le i<y$, covering $an$ by pieces of widths $in,(a-i)n$ gives a lower bound on the sum of their maxima. Enlarging the first width to $(i+1)n$ and inserting a gap $yn$ allows the two pieces to fit independently inside $bn$. Hence each increment $r_k((i+1)n)-r_k(in)$ is at most $D$. Also $r_k(an)\le r_k(xn)+d\,r_k(yn)$. Starting at $x=y=u$ and repeating $j$ times therefore gives
\[
 r_k(a_jn)\le(d+1)^j r_k(un)+C_j\big(r_k(b_jn)-r_k(a_jn)\big).
\]
Every two levels multiply the lower endpoint by at least $(d+1)^2+d$. At a sufficiently large even depth, a finite Behrend sphere at a length $m\le a_j/(2u)$ has more than $(d+1)^j$ points. The digit product $r_k(a_jn)\ge r_3(m)r_k(un)$ then forces strict relative growth. The shifted pair $(a_j+1,b_j)$ follows the matrix with rows $(1,d)$ and $(1,d+1)$, preserving $X^2+dXY-dY^2$. Taking $u$ sufficiently large at the chosen depth gives $d b_j(b_j-a_j)<a_j^2$. For three terms the certificate uses $u=10^{100}$, 90 levels and a sphere in 14 dimensions with 226 digits.

The finite transfer also gives a quantitative distance below the threshold for every $k$. Write $B=k-1$, $L=B^2+B-1$, $t=\lceil4096B^2\log B\rceil$ and $j=2(t+1)$. Take the pilot length $m=L^t$. Then $2m\le L^{t+1}$ and Behrend's explicit bound gives
\[
 \log r_3(m)\ge t\log L-4\sqrt{t\log L}>(t+1)\log(B^2).
\]
Indeed $\log(L/B^2)\ge1/(4B)$, $\log L\le3\log B$, and $4\sqrt{\log L/t}<1/(8B)$. For $u=4(d+3)^{j+1}+4$ the endpoint recurrence gives $a_j,b_j\le(d+3)^j(u+1)$. Its invariant gives
\[
 a_j^2-d b_j(b_j-a_j)=(u+1)^2+du-(2a_j+d b_j+1)\ge u^2/2 .
\]
Thus $b_j/a_j$ lies at least $1/[24d(d+3)^{2j}]$ below the positive root of $d\lambda(\lambda-1)=1$. This distance is at least $\exp[-Ck^2(\log k)^2]$ for an absolute $C$. These numerical parameter estimates are analytic deductions from the finite Lean theorem. Lean checks the all-$k$ existence claim directly and the separate explicit rational for $k=3$.

At $1<\lambda\le1+1/(k-1)$ these scalar inequalities admit a plateau. Set $F(t)=t$ on $[0,1]$, $F(t)=1$ on $[1,\lambda]$, and $F(t)=t/\lambda$ thereafter. Its density $F(t)/t$ decreases, giving subadditivity. For $u\le g$, $v\le(k-2)g$ one has $F(u+v+g)\ge(u+v+g)/\lambda\ge u+v\ge F(u)+F(v)$. For every positive integer $m$, $F(2mt)\ge mF(t)\ge r_3(m)F(t)$. Thus the packing and digit-product inequalities alone admit failure of strict growth at $3/2$ when $k=3$.

A second example for all $k$ allows a longer plateau. Put $H(s)=B^2s+B\lfloor s\rfloor+\lfloor Bs\rfloor$, and let $F$ be its generalized inverse. Its level $s>0$ occupies $[H(s-),H(s)]$. Superadditivity of $H$ gives subadditivity of $F$. For $L(s)=H(s-)$, a nonzero coefficient-$B$ defect in $L(s+t)-L(s)-L(t)$ requires $s+t>1$. Thus $s>1/B$ or $t>d/B$, giving $\max(L(s),L(t)/d)\ge H(1/B)=B+1$ by superadditivity. A unit defect alone requires $s+t>1/B$ and gives the same bound with $H(1/B^2)\ge1$. This proves the two-interval packing inequality. Also $B^2s\le H(s)\le(B^2+2B)s$ and $B\ge2$, so all padded pilot inequalities hold. The plateau at level one extends from $B^2+B-1$ to $B^2+2B$. For example, at $k=4$ these scalar inequalities allow failure of strict growth at $15/11$.

For three terms the same scalar inequalities even allow a plateau from $13$ to $21$. Define
\[
 H(s)=8s+5\lfloor s\rfloor+2\lfloor2s\rfloor+\lfloor4s\rfloor
\]
and let $F$ be its generalized inverse, so the interval of sites of height $s>0$ is $[H(s-),H(s)]$. Superadditivity of $H$ gives subadditivity of $F$. Write $L(s)=H(s-)$. Each strict floor $\lceil x\rceil-1$ has additive defect zero or one. If the coefficient-$5$ defect occurs in $L(s+t)-L(s)-L(t)$, then $\max(s,t)>1/2$, hence $L(\max(s,t))\ge8$, enough for all three defects. If the first nonzero defect has coefficient $2$ or $1$, the corresponding lower bounds are $3$ above $1/4$ or $1$ above $1/8$. Thus $L(s+t)\le L(s)+L(t)+\max(L(s),L(t))$, which gives the two-interval packing inequality for $F$.

Since $z/21\le F(z)\le z/8$, the pilot inequality $F(2mz)\ge r_3(m)F(z)$ follows whenever $r_3(m)/m\le16/21$. Partitioning into consecutive triples gives this for every $m\ge7$, and for $m=3,4,6$. For $m=1,2,5$ use monotonicity and the consequences $F(3z)\ge2F(z)$, $F(9z)\ge4F(z)$ of two-interval packing. Finally $H(1-)=13$ and $H(1)=21$. At a dilation of $21/13$ those inequalities alone therefore cannot force strict growth.

## Repacking subintervals of an extremizer

For some fixed $c>1$, every sufficiently large $N$ satisfies
\[
 r_3(\lfloor647N/400\rfloor)\ge c\,r_3(N).
\]
The dilation is $1.6175$, about $0.000534$ below the golden ratio. The finite inequality holds for every integer $n\ge0$ with $Q=80000000000000008000$.
\[
 (Q+1)r_3(32000000n)\le Q\,r_3(51760000n).
\]
In particular any $1<c<1+1/Q$ works after rounding. [Lean certificate](Erdos142LeafPacking.lean) · [Original extremum](upstream/Erdos142GeneralBridge.lean)

To see how a small increment restricts an actual extremizer, write $m=32n$ and measure interval lengths in units of $m$. Start with $(a,b)=(1000000,1617500)$ and repeat $(a,b)\mapsto (2a-b+1,b-a-1)$ three times. The successive pairs are $(382501,617499)$, $(147504,234997)$ and $(60012,87492)$. In each pair write $x,y$ for the child. The leftmost and rightmost subintervals of length $xm$ in an interval of length $am$ each discard at most $r_3(ym)$ points. Applying this three times gives eight subintervals of length $60012m$. If $X=r_3(1000000m)$ and $D=r_3(1617500m)-X$, every one contains at least $X-T$ points of a common extremizer, where
\[
 T=r_3(617499m)+r_3(234997m)+r_3(87492m),\qquad 8T\le7X+10^{16}D.
\]
The bound follows by the finite increment transfer and $2r_3(xm)\le r_3(bm)$ at each step.

The following eight selections from those subintervals use units of $n$. Each row translates all selected points by the destination start minus the source start. Every row has width $1920384n$.

| Source start divided by $n$ | Destination start divided by $n$ |
|---:|---:|
| 2799744 | 0 |
| 0 | 3840768 |
| 0 | 10481280 |
| 2799744 | 13281024 |
| 10319648 | 30600112 |
| 0 | 34449796 |
| 7519904 | 44069548 |
| 19759968 | 49839616 |

An independent extremizer of length $4000n$ fits at $42140477n$. The nine destination intervals are disjoint. For a progression that can fit across several rows, the destination starts have the same midpoint defect as the source starts. Undoing the translations would therefore produce a progression in the original extremizer. At least two source intervals involved in every such mixed progression are disjoint. The independent ninth interval has no mixed progression with the other eight. These statements are finite inequalities on the interval endpoints, which Lean checks for all 729 ordered triples of row labels.

The resulting cap has at least $8(X-T)+r_3(4000n)$ points. Covering the original interval by 8000 intervals of length $4000n$ gives $r_3(4000n)\ge X/8000$. This proves the finite inequality. This argument uses the joint progression exclusions among the original subintervals, including when it reuses a source interval at several destinations.

A different eight-row construction yields strict growth for **every real dilation $\lambda>21/13$**, with the constant $c>1$ depending on $\lambda$. Write $u=10000+t$ for any nonnegative integer $t$. In one unit of length the eight source intervals all have width $u$. Their starts, in increasing order, are
\[
 0,\quad u+48,\quad 3u+97,\quad 4u+145,\quad
 8u+243,\quad 9u+291,\quad 11u+340,\quad 12u+388.
\]
Move each exactly once to the respective starts
\[
 0,\quad u+48,\quad 5u+122,\quad 8u+195,\quad
 16u+343,\quad 17u+391,\quad 19u+440,\quad 20u+488.
\]
There is room for an independent interval of width one starting at $4u+96$. The source and destination lengths are $a_t=130388+13t$ and $b_t=210632+21t$. Each row and the independent interval may be scaled by any common integer $n$. The geometric inequalities hold simultaneously for every $t$ by checking the constant and linear coefficients in the same branch for each possible triple. The initial split, two further splits and the interval cover yield a $Q_t>0$ with $(Q_t+1)r_3(a_tn)\le Q_t r_3(b_tn)$ for all $n$. Since $b_t/a_t=21/13+68/(13a_t)$, choosing a sufficiently large $t$ and rounding proves the stated all-scale result. [Parametric certificate](Erdos142LeafFamily.lean) · [Theorem for the original extremum](upstream/Erdos142GeneralBridge.lean)

The two-interval and padded-pilot inequalities alone admit a plateau that includes the new dilation. Take the generalized inverse of
\[
 H(s)=16s+13\lfloor s\rfloor+5\lfloor2s\rfloor+2\lfloor4s\rfloor+\lfloor8s\rfloor.
\]
Its plateau at height one runs from 34 to 55, and $647/400<55/34$. Write $L(s)=H(s-)$ for $s>0$. For the two-interval packing inequality, the total strict-floor defect is at most $21$, $8$, $3$ or $1$, according to the first nonzero defect in descending coefficient order. In these four cases $\max(s,t)$ exceeds respectively $1/2$, $1/4$, $1/8$ or $1/16$, where the right-continuous $H$ has values $21,8,3,1$. This gives $L(s+t)\le L(s)+L(t)+\max(L(s),L(t))$ as above. Superadditivity of $H$ gives subadditivity of its inverse.

For the pilot condition, $16s\le L(s)\le55s$, so $r_3(m)/m\le32/55$ suffices. An interval of eight sites holds at most four points of a three-term-free set. This finite bound can be checked by deleting five-subsets containing an arithmetic triple. Blocks of eight and remainder bounds $(0,1,2,2,3,4,4,4)$ cover all $m$ except $1,2,3,4,5,6,10,12,13$. Their respective upper bounds $n$ on $r_3(m)$ are $1,2,2,3,4,4,6,7,8$. The needed inequality is $L(ns)\le2mL(s)$. For $n=1,\ldots,8$, the respective suprema of $L(ns)/L(s)$ are
\[
  1,\quad 3,\quad 6,\quad 8,\quad 105/8,\quad 63/4,\quad 147/8,\quad 21.
\]
These are finite rational calculations. On $0<s\le1$ the numerator and denominator are affine between the points $j/(8n)$, $1\le j\le8n$, where it suffices to evaluate both one-sided limits. As $s\downarrow0$ the ratio tends to $n$, and shifting $s$ by one adds $55n$ to the numerator and $55$ to the denominator. The displayed suprema are each small enough for the exceptional pilots. This scalar counterexample is an independent arithmetic argument. The strict growth of the actual extremum at $647/400$ is kernel-checked.

### The $3/2$ obstruction for periodic affine rearrangements

Let $M$ be any fixed positive integer. On each output residue class $r\bmod M$, select a finite union $U_r$ of intervals in $[0,L]$. Partition these intervals into finitely many pieces, with a nonconstant affine map $F(x)=ax+b$ from each piece into the source interval. Suppose that every open family of output progressions allowed by the three residue labels maps to source progressions. The source midpoint may be any of the three images. With normalized counting measure on the residues, the selected volume is $V=M^{-1}\sum_r|U_r|$. Then either all occupied pieces use one affine map, up to endpoints, or $V\le 2L/3$. The bound is sharp: two equal intervals separated by a gap of their own width allow different translations.

**Local density.** Partition the physical coordinate at every interval and affine-piece endpoint. On an open cell let $S\subset\mathbb Z/M$ be the occupied labels, and write $a_r,b_r$ for their slopes and intercepts. For an arithmetic triple of labels, vary the physical center and step in an open rectangle. Each of the three possible choices of source midpoint gives an affine equation in these two variables. A finite union of proper lines cannot cover the rectangle, so at least one of those equations is an identity. If the target midpoint has minimum absolute slope among $S$, it must also be the source midpoint: a switched identity would give it four times one endpoint's absolute slope. Its two endpoints then have the same signed slope as the midpoint and their intercepts average to its intercept. Two equal endpoint formulas likewise force the midpoint to use their formula. [Affine identities and finite reflection lemmas](Erdos142LaneRigidity.lean)

First take odd $M$. Choose a signed slope of minimum absolute value, then a maximum intercept among the lanes of that slope. Let $C$ be the entire class with this formula. For $r\in C$ and $s\in B=S\setminus C$, the reflection $2r-s$ must lie outside $S$ by the preceding midpoint identity. If $B$ is nonempty, apply Kneser's theorem to $2\cdot C-B$, where $2\cdot C=\{2r:r\in C\}$. Its stabilizer $H$ is proper since the sumset misses $S$. Doubling preserves cardinality and every proper subgroup of an odd cyclic group has size at most $M/3$. Consequently
\[
 M-|S|\ge |2\cdot C-B|\ge |C|+|B|-|H|\ge |S|-M/3 .
\]
Thus any cell of density greater than $2/3$ has just one formula. The case $M=1$ is immediate. [DeVos, *A short proof of Kneser's addition theorem*](https://arxiv.org/abs/1303.3539)

For even $M$, use induction on the exponent of two in $M$. If $|S|>2M/3$, one parity class has relative density greater than $2/3$. Reindex that class modulo $M/2$. Its modular arithmetic triples lift to triples in the original class, so induction gives one affine formula on it. Reflection about any occupied label in the other parity preserves the first parity class. Its occupied labels fill more than half that class, so two are symmetric about the chosen label. Their common endpoint formula forces the same formula there. This proves local purity for every $M$.

**Combining different cells.** Group consecutive nonempty cells carrying one identical formula into runs. A cell with multiple formulas separates runs and already has density at most $2/3$. A run may include empty gaps between its own cells. Let $l$ be its span. If another formula occurs, choose a neighboring such point $(y,b)$ with separating gap tending to $g$. Reflect the physical line if needed to place $y$ to its right. Choose $y$ away from any crossing of its formula with that of the run. If $C_r$ is the physical set of run points on residue $r$ and $m_r=|C_r|$, then $C_r$ and $(y+C_{2r-b})/2$ are disjoint up to endpoints. Indeed an overlap gives two run points in one progression with $(y,b)$, forcing the neighboring formula to agree. Both sets lie in a common interval of limiting length $H=l+g/2$. Therefore
\[
 m_r+\tfrac12 m_{2r-b}\le H\qquad(r\bmod M).
\]
Set $e_r=m_r-2H/3$. Whenever $e_r>0$, this inequality gives $2e_r\le-e_{2r-b}$. The map $r\mapsto2r-b$ has at most two preimages per residue. Summing over positive $e_r$ shows that their total is at most the total of the negative parts. Thus $3M^{-1}\sum_r m_r-2l\le g$. Charge each run to one neighboring separating gap. Each such gap is charged at most twice, which proves $V\le 2L/3$ after adding the cells of density at most $2/3$.

For a uniform source of length one, also uniform in each fixed residue system, the volume $V$ measures the mass retained by an integer rearrangement of this form. If a single affine inverse formula applies everywhere and has absolute slope at least one, its physical domain fits into length one. If its reduced slope has denominator $q\ge2$, integrality permits the formula on at most a $1/q$ fraction of all fixed output residues. Thus at $L\le3/2$ no such layout has mass greater than one. This includes selecting from several possible layouts based on source interval weights: the uniform profile satisfies each of their inequalities. At $L=3/2$ it also satisfies the equality of the two half masses forced by the elementary plateau argument. The full cylinder argument above is analytic. Its conclusion concerns this family of rearrangements and leaves open strict growth of the unrestricted extremum at $3/2$.

### Doubling at lengths five and six

For every $k\ge5$ and every integer $N\ge0$,
\[
32r_k(N)\le21r_k(2N).
\]
For all $k\ge6$ and $N\ge0$, three independent intervals give the explicit stronger bound $18r_k(N)\le11r_k(2N)$. The ratio $18/11$ lies between the golden ratio and the upper constraint $5/3$ from $k=6$, $N=3$. These uniform inequalities leave open whether the ratio tends to two. [Length-five bound](Erdos142LongDoubling.lean) · [Uniform improvement above the golden ratio](Erdos142StrictSixDoubling.lean)

For $k=6$ and $N=15n$, put $R_j=r_6(jn)$, $X=R_{15}$ and $Y=R_{30}$. The intervals $[0,5n)$, $[7n,11n)$ and $[15n,30n)$ permit three independent caps, giving $Y\ge R_5+R_4+X$. A six-term progression meeting all three bands has step greater than $4n$, hence at most two terms in the first band and one in the middle. If it has two in the first band then $3x_1=2x_0+x_3\ge15n$, contradicting $x_1<5n$. If it has one in the first band then $2x_5=5x_2-3x_0>60n$. The two-band cases also fail by their widths and gaps. Another packing gives $Y\ge X+R_{10}$. Splits give $X\le R_{10}+R_5$ and $R_5\le R_4+R_1$, while prime dilation gives $4R_1\le R_5$. Together the five inequalities yield $18X\le11Y$. For arbitrary $N$, use $a=\lfloor N/3\rfloor$, $v=a-\lfloor a/5\rfloor$ and $g=\lfloor (v-1)/2\rfloor$ with $g=0$ at $v=0$. The three intervals have widths $a,v,N$ and start at $0,a+g,N$, respectively. The proof checks the integer boundaries directly. [All-length three-band proof](Erdos142IndependentBands.lean)

The packing estimate for longer progressions allows widths $u\le i(g+1)$ and $v\le j(g+1)$ separated by $g$ empty integer sites whenever $i+j<k$. A progression crossing the gap has step at least $g+1$, so at most $i$ of its terms fit in the first interval and at most $j$ in the second. For $k=5$ put $b=\lfloor2N/5\rfloor$ and $d=\lfloor b/5\rfloor$. The widths $N-d,N-b$ fit inside $2N$ with $i=j=2$, provided $N\le2b+3d+2$. Subadditivity then gives $2r_5(N)\le r_5(2N)+r_5(b)+r_5(d)$. Prime dilation gives $4r_5(b)\le r_5(2N)$ and $4r_5(d)\le r_5(b)$, yielding the factor $32/21$. The seven exceptional widths $7,9,11,12,22,24,37$ satisfy the same bound using the one- or two-place prime-five sieve and $r_5(N)\le N-\lfloor N/5\rfloor$.

For $k\ge6$, write $R(N)=r_k(N)$, $a=\lfloor N/3\rfloor$ and $b=N-a$. Using $i=3,j=2$ gives $R(2N)\ge R(N)+R(b)$, since $b+N+a=2N$. Also $R(N)\le R(b)+R(a)$ and $b\ge2a$. If $R(2a)\ge cR(a)$ then $R(2N)\ge[1+c/(1+c)]R(N)$. Strong induction gives the fixed point $c=\varphi=(1+\sqrt5)/2$.

To get a uniform strict gain let $D(n)=R(2n)-\varphi R(n)\ge0$. At exact multiples of three the two inequalities give
\[
R(3n)\le(1+\varphi)R(n)+D(n),\qquad D(3n)\ge(2-\varphi)D(n).
\]
Iteration yields a constant $C_s$ with $R(3^s n)\le(1+\varphi)^sR(n)+C_sD(3^s n)$ for every $n$. A finite Behrend sphere supplies $m,t>0$ with $2m\le11^t$ and $r_3(m)>9^t$. Five independent padded digits of this type fit inside dilation $3^{11t}$ since $11^5\le3^{11}$. Their joint gain is at least $9^{5t}>(1+\varphi)^{11t}$. Comparison at $s=11t$ gives $D(3^s n)\ge\epsilon R(3^s n)$ with fixed $\epsilon>0$. Splitting off fewer than $3^s$ sites gives the eventual bound on all lengths. Irrationality of $\varphi$ makes the ratio strictly larger at every individual positive length. Taking a finite minimum handles the remaining lengths for $k=6$. The prime-seven bound $5/3$ handles every $k\ge7$. [Finite sphere construction](Erdos142SubThreshold.lean) · [Prime-seven comparison](Erdos142PrimeDilation.lean)

## Exact doubling inequalities

For every \(N\ge0\), the three-term extremum satisfies
\[
 13r_3(N)\le 11r_3(2N).
\]
The ratio \(13/11\) is about \(1.18182\). The construction uses two overlapping initial portions and one terminal portion of the same extremizer. [Lean proof of the all-integer bound](Erdos142ThreeBandGrowth.lean)

Here is the proof for \(N=10n\). Put \(R_j=r_3(jn)\), \(X=R_{10}\) and \(Y=R_{20}\). From a maximizer \(A\) copy the sites in \([0,2n)\), \([0,3n)\) and \([4n,10n)\). Translate these portions by \(0,5n,10n\), respectively. The output intervals are \([0,2n)\), \([5n,8n)\), \([14n,20n)\). Each intervening gap is at least as long as either of its two adjacent intervals. No progression can use exactly two intervals. A progression using all three translates back to a progression in \(A\). Its first and last source sites lie in disjoint intervals. The three omitted complements contain at most \(R_8,R_7,R_4\) sites respectively, so
\[
 3X\le Y+R_8+R_7+R_4.
\]
The ordinary splits give \(X\le R_2+R_8\) and \(X\le R_4+R_6\). Two-interval packings give \(2R_2\le R_6\), \(R_7+R_6\le Y\), and \(R_8+R_4\le Y\). Taking three copies of the first displayed inequality for \(3X\), two copies of each split and respectively one, three and five copies of the three two-interval bounds cancels all the intermediate values.

For arbitrary \(N\), round the three internal endpoints \(jN/10\), for \(j=2,3,4\), to the nearest integer with ties rounded up. Use the common translation step \(\lfloor N/2\rfloor\) and complementary lengths \(N-\lfloor jN/10+1/2\rfloor\) in the splits. A gap of \(t-1\) sites between two intervals of width at most \(t\) already forbids a three-term progression crossing the gap. This one-site allowance verifies the needed inequalities in each of the ten residue classes of \(N\).


For every integer $N\ge0$ and $k\ge3$,
\[
160r_k(N)\le137r_k(2N).
\]
For $k\ge4$, the stronger inequality $3r_k(N)\le2r_k(2N)$ holds at every integer length. [Lean certificates](Erdos142DilationBounds.lean)

Here is the argument for the first constant. Write $R_j=r_k(\lfloor jN/54+1/2\rfloor)$, $X=R_{54}$, $Y=R_{108}$ and $D=Y-X$. Complementary rounded lengths cover $N$, so $X\le R_i+R_{54-i}$. For $j\le i$ one also has $R_i+R_j\le R_{2i+j}$. Indeed, pieces of integer widths $v\le u$ can be separated by $u-1$ empty sites. A progression crossing that gap would have step at least $u$ and therefore at most one term in each piece. The two pieces use $2u+v-1$ sites when $u>0$. Writing $[x]=\lfloor x+1/2\rfloor$, the integer $2[x]+[y]-[2x+y]$ is strictly less than two, so the rounded target accommodates both pieces. The zero-width case is immediate.

If $u+(54-i)+\max(u,54-i)\le108$, packing $R_u$ together with $R_{54-i}$ and comparing with the complementary split gives $R_u\le R_i+D$. It follows that
\[
R_{2i}\le R_i+D\quad(0\le i\le18),\qquad
R_{27+i}\le R_i+2D\quad(9\le i\le18).
\]
In particular, $2R_{12}\le R_9+2D$ and $2R_{13}\le R_{12}+2D$. For $j=9,10,11$, packing the indices $14,j$ shows $R_{14}+R_j\le R_{j+1}+2D$. Summation gives $3R_{14}+R_9\le R_{12}+6D$. The split $28+26=54$ gives $X\le R_{14}+R_{13}+2D$. Together these yield $6X\le R_{12}+34D$. Two equal-piece packings give $4R_{12}\le R_{108}=X+D$, hence $23X\le137D$.

For $k\ge4$, take pieces of widths $\lceil N/2\rceil$ and $N$ with a gap of $\lfloor N/2\rfloor$. A crossing progression can have at most one term in the shorter piece and two in the longer one. Their widths and gap sum to $2N$. Finally, $2r_k(\lceil N/2\rceil)\ge r_k(N)$ by covering.

## Linear scaling as the progression length increases

Put $m=\lfloor k/2\rfloor$. For all $0\le u\le N$ with $N>0$,
\[
\left|r_k(u)-\frac{u}{N}r_k(N)\right|
 \le r_k\left(\left\lfloor\frac{2N}{k-1}\right\rfloor\right)
 \le \frac{2}{m}\,r_k(N).
\]
The estimate holds simultaneously at all integer sites and has no rounding error. In particular, for $1\le N'/N\le B$ and $m>2B$,
\[
\frac{N'/N}{1+2B/m}\le \frac{r_k(N')}{r_k(N)}
 \le\frac{N'/N}{1-2B/m}.
\]
Thus the relative discrepancy tends to zero uniformly over those pairs as $k\to\infty$. The same proof gives $2m\,r_k(N)\le(m+1)r_k(2N)$ for every $N$. [Finite profile bounds](Erdos142DilationBounds.lean)

For a split $a+b=L$, put $g=\lfloor L/(k-1)\rfloor$. Trimming $g$ sites from the first interval and leaving them empty between the pieces costs at most $r_k(g)$. If $a<g$, omitting the first piece costs at most the same amount. Every crossing progression has step at least $g+1$, whose span is too large for $L$ sites. Consequently
\[
0\le r_k(a)+r_k(b)-r_k(L)\le r_k(g).
\]
The interval of length $L$ accommodates $m$ copies of a length-$g$ extremizer, with gaps of $g$ sites, because $(2m-1)g\le L$. This bounds $mr_k(g)\le r_k(L)$.

To compare every site to the line joining the endpoints, write $F(i)=r_k(i)-i r_k(N)/N$ and $H=r_k(\lfloor 2N/(k-1)\rfloor)$. If $2i\le N$, the additive defect gives $|2F(i)-F(2i)|\le H$. If $2i>N$, compare the two splits $i+i=N+(2i-N)$. Each defect lies in $[0,H]$, giving $|2F(i)-F(2i-N)|\le H$. A site maximizing $|F|$ therefore satisfies $2\max|F|\le H+\max|F|$, proving the estimate.

## An independently computed approximation on most dyadic scales

For $D\ge1$, let $\rho_k(D)$ be the maximum density of a periodic binary sequence whose occupied sites have no $k$-term progression with step in $[1,D]$. This rational number can be evaluated solely from $k,D$. Use binary histories of length $(k-1)D$ as vertices, and join consecutive histories when the length-$(k-1)D+1$ word introduces no forbidden progression. Give an edge the weight of its appended bit. A closed walk reads a periodic admissible word. Conversely every periodic admissible word gives a closed walk. Splitting closed walks into cycles shows that the maximum cycle mean equals $\rho_k(D)$.

For every $n,D\ge1$, one has
\[
\frac{r_k(n)}{n+D}\le\rho_k(D)
 \le\frac{r_k((k-1)D+1)}{(k-1)D+1}.
\]
For the lower bound, repeat an extremal word of length $n$ with $D$ zeros between copies. A progression of step at most $D$ cannot cross a gap. For the upper bound, average the occupied count of windows of length $(k-1)D+1$ over a period. Every progression fitting in such a window has step at most $D$.

For a concrete choice at fixed $k$, take $w_j=\lfloor j^{1/4}\rfloor$ and $D_j=\lceil 2^{j-w_j}/(k-1)\rceil$. On a density-one set of positive integers $j$,
\[
\sup_{2^j\le n<2^{j+1}}
 \left|\frac{n\rho_k(D_j)}{r_k(n)}-1\right|\longrightarrow0.
\]
Indeed, apply the dyadic-window estimate above on $J\le j<2J$ with $w=\lceil (2J)^{1/4}\rceil+2$. Both $n$ and $(k-1)D_j+1$ lie inside the window for large $J$. Outside a proportion tending to zero, their densities differ by a factor $1+o(1)$ uniformly in $n$, while $D_j/n\to0$. The two bounds on $\rho_k(D_j)$ then give the assertion. Taking successive blocks $[2^t,2^{t+1})$ gives the density-one set. The calculation uses histories of length $o(n)$. Controlling the exceptional scales remains necessary for an asymptotic equivalent at all integers. Limitations of independent digit and finite-state constructions are treated separately. [Digit constructions](Erdos142DigitSymmetry.md)

The finite-window calculation also gives a certified approximation to $\rho_k(D)$ at arbitrary precision. Let $m_D(L)$ be the maximum occupied count of a length-$L$ word forbidding only steps at most $D$. Finite enumeration or dynamic programming computes this integer. The same repetition and window-averaging arguments give
\[
\frac{m_D(L)}{L+D}\le\rho_k(D)\le\frac{m_D(L)}{L}.
\]
The quotient of the two bounds is $1+D/L$ for $L\ge1$. In the density-one evaluation above one may therefore use a fully finite approximation with $D_j\ll L_j\ll 2^j$ and $D_j/L_j\to0$. [Finite-word certificates](Erdos142PeriodicDensity.lean)

The following finite estimate is uniform in the starting scale and allows the worst choice of interval in each dyadic band. Fix \(M,J\ge1\), \(t\ge0\), and put \(D_j=2^jM\), \(L_j=2^tD_j\), and \(E_j=m_{D_j}(L_j)/L_j\). For each \(j<J\) choose any \(2^{2t}D_j\le N_j\le 2^{2t+1}D_j\). For every \(k\ge3\),
\[
 \sum_{j<J}\left|\log\frac{N_j E_j}{r_k(N_j)}\right|
 \le \frac{2J}{2^t}+(3t+1)\!\left(\log2+4\sqrt{(J+3t+1)\log2}\right).
\]
For example, \(t=\lfloor J^{1/4}\rfloor\) gives mean logarithmic error \(O(J^{-1/4})\), while each trial word uses at most \(2^{-t}N_j\) sites. The proof sums the loss in normalized density over overlapping windows. A position belongs to at most \(3t+1\) windows, and the digit product with a Behrend set bounds the total loss independently of \(M\). [Periodic and finite-window estimates](Erdos142PeriodicWindows.lean)

There is also an all-scale criterion. Write $\delta(n)=r_k(n)/n$. For any $n\ge1$, averaging windows of length $n$ gives $\rho_k(n)\le\delta(n)$. If $\rho_k$ varies slowly on each bounded range of scale factors, then for any fixed positive integer $C$ the padded-word lower bound gives
\[
\delta(n)\le(1+1/C)\rho_k(\lfloor n/C\rfloor)
=(1+1/C)(1+o(1))\rho_k(n).
\]
Letting $C$ grow gives $r_k(n)\sim n\rho_k(n)$. Conversely if $\delta$ varies slowly, repeating a word of length $Cn$ with $n$ intervening zeros gives $\rho_k(n)\ge C\delta(Cn)/(C+1)$. Together with $\rho_k(n)\le\delta(n)$ this yields $\rho_k(n)\sim\delta(n)$ and transfers slow variation to $\rho_k$. Slow variation of the periodic density at every scale remains open.

In fact one numerical limit suffices for this independently specified equivalent. Suppose $r_k(2n)/(2r_k(n))\to1$ over all integers. For each fixed $j$, iterating gives $r_k(2^jn)/(2^jr_k(n))\to1$. Window averaging bounds $n\rho_k(n)/r_k(n)$ above by one. Repeating a word of length $2^j n$ with $n$ zeros between copies bounds the same ratio below by
\[
\frac{2^j}{2^j+1}\frac{r_k(2^j n)}{2^j r_k(n)}.
\]
Taking the lower limit in $n$ and then letting $j\to\infty$ gives $r_k(n)\sim n\rho_k(n)$. The proof needs convergence along all integer lengths. The bounds on the number of exceptional doublings established above allow infinitely many exceptions. [Conditional asymptotic equivalent](Erdos142PeriodicDensity.lean)

Conversely, every length-\(2N\) window of a periodic word with step cutoff \(N\) is \(k\)-progression-free when \(k\ge3\). Thus \(2N\rho_k(N)\le r_k(2N)\le2r_k(N)\). The equivalence \(N\rho_k(N)\sim r_k(N)\) forces the doubling ratio to tend to one. The same necessity applies to shorter cutoffs. Suppose an estimate at length \(2N\) has the form \(2NE(2N)\), where \(E(2N)\ge\rho_k(D(2N))\) and \(D(2N)=o(N)\). Repeating an extremizer of length \(N\) with \(D(2N)\) zeros between copies gives \(2NE(2N)\ge 2r_k(N)/(1+D(2N)/N)\). Along any subsequence with doubling ratio at most \(1-\eta\), such an estimate exceeds \(r_k(2N)\) by a factor of at least \((1-o(1))/(1-\eta)\). [Equivalence and finite obstruction](Erdos142PeriodicWindows.lean)

The same dyadic condition also implies uniform linear interpolation on any fixed range of relative lengths. More precisely, at every $N$ one has
\[
\max_{0\le u\le N}|r_k(u)-u r_k(N)/N|
\le E_N:=\max_{0\le v\le N}\bigl(2r_k(v)-r_k(2v)\bigr)
\quad(N\ge1).
\]
Write $F(u)=r_k(u)-u r_k(N)/N$. If $2u\le N$, the definition of $E_N$ gives $2F(u)\le F(2u)+E_N$. If $2u>N$, subadditivity at $2u=N+(2u-N)$ gives $2F(u)\le F(2u-N)+E_N$. Maximizing the signed function first yields $F(u)\le E_N$. Since $r_k(N)\le r_k(u)+r_k(N-u)$, one also has $-F(u)\le F(N-u)\le E_N$. Under the dyadic-limit hypothesis, split the maximum at a large fixed $v_0$. The bounded initial part is $o(r_k(N))$, and each remaining deficit is at most $o_{v_0\to\infty}(1)r_k(N)$ uniformly for $v\le N$. [Finite interpolation theorem](Erdos142DilationBounds.lean)

## A hereditary affine-invariant counterexample to automatic slow variation

There exists one family $\mathcal C$ of finite subsets of $\mathbb Z$, all
three-term-progression-free, closed under subsets and under applying or undoing
injective integer affine maps, whose extremum
\[
 R(n)=\max\{|A|:A\in\mathcal C,\ A\subset[0,n)\}
\]
satisfies, with an absolute constant $C$,
\[
 n\exp[-C\sqrt{\log n\,\log\log n}]\le R(n)\le r_3(n)
\]
for all sufficiently large $n$, yet $R(2N_j)\le 3R(N_j)/2$ at infinitely many
$N_j$. Thus the recurrence of a fixed relative loss is compatible with genuine
progression-freeness, full affine invariance, and a lower bound of Behrend
exponent $1/2+o(1)$. The example imposes extra forbidden configurations.
A separate construction satisfies the numerical no-carry product inequality at all sufficiently large product lengths, and permits arbitrary pairs of its members to be joined across a sufficiently large gap. [Countermodel with the numerical product inequality](Erdos142AffineCountermodel.md)

Begin with the family $\mathcal C_0$ of all genuine three-term-progression-free
sets. Given $\mathcal C_{j-1}$, choose a large $N_j$, and let $b_j$ be its
extremum on $[0,N_j)$. Impose one more condition to obtain $\mathcal C_j$: every
arithmetic progression of length $2N_j$ contains at most $\lfloor3b_j/2\rfloor$
members. Only nonzero common differences are used. These conditions are
hereditary and affine-invariant. In particular the intersection of an
arithmetic progression with the image lattice $a+d\mathbb Z$ pulls back to
an arithmetic progression of at most the original length. Write
$\mathcal C=\bigcap_j\mathcal C_j$.

Here is a size estimate, also ensuring that the $b_j$ can be chosen strictly
increasing. For $m\ge 3$ and $\log n\ge 16\log(2m)$, there is a subset of
$[0,n)$ of size at least
\[
 n\exp[-C_0\sqrt{\log(2m)\log n}]
\]
that contains at most two points of every length-$m$ arithmetic progression.
Use $d=\lfloor\sqrt{\log n/\log(2m)}\rfloor$ base-$q$ digits with
$q=\lfloor n^{1/d}\rfloor$ and restrict each digit to
$[0,\lfloor(q-1)/m\rfloor]$. Select a common sum of digit squares by
pigeonholing among at most $1+d q^2$ sums. Any three ordered points of a
length-$m$ progression satisfy $u x+v z=(u+v)y$ for positive integers
$u,v$ with $u+v<m$. Neither side carries, and strict convexity on the sphere
rules out distinct points. The number of words before selecting the sum is at
least $(q/m)^d$. Since $q\ge n^{1/d}/2$, the loss compared to $n$ has logarithm
at most $d\log(2m)+2\log q+\log(2d)$, as required. This same construction
is progression-free: it excludes every ordinary midpoint, independently of
its step.

Choose $N_j\ge\exp(2N_{j-1})$ large enough to guarantee
$b_j\ge\sqrt{N_j}$ and $b_j>2b_{j-1}$. The construction with $m=2N_{j-1}$
shows this is possible: it satisfies every previous cap, choosing $b_1\ge4$.
Every subsequent cap eventually imposed exceeds $b_j$, so an original
maximizer of size $b_j$ at $N_j$ satisfies all of them. It follows that
$R(N_j)=b_j$, and the cap at stage $j$ gives $R(2N_j)\le3b_j/2$.

For the global lower bound fix $N_j\le n<N_{j+1}$. The later caps are
automatic for any subset of $[0,n)$ in $\mathcal C_j$: its size is at most
$b_{j+1}$ by monotonicity. First take $n\le\exp(c b_j)$, with $c>0$ a
sufficiently small absolute constant. Take the weighted sphere above with
$m=2N_{j-1}$ and retain its points independently with probability $1/2$.
On any progression of length $2N_j$ the old set has at most $2b_j$ points,
by splitting it into two progressions of length $N_j$ and using affine
invariance. A Chernoff bound makes the probability of exceeding $3b_j/2$
at most $\exp(-c_0 b_j)$ for an absolute $c_0>0$. Progressions meeting the
ambient interval twice and capable of violating this cap have at most
$O(n^2(2N_j)^2)$ different traces: specify two distinct sites together with
their positions in the progression. This is $O(n^4)$ on the specified range.
The union bound and a further binomial lower-tail estimate leave a choice
retaining at least one third of the old set and satisfying the cap. Here
$\log(2N_{j-1})\le\log\log n$ by the choice of $N_j$.

For $n>\exp(c b_j)$ use the weighted sphere with $m=2N_j$ directly.
Since $b_j\ge\sqrt{N_j}$, one has $\log(2N_j)=O(\log\log n)$; the hypotheses
of the sphere estimate hold for all sufficiently large $j$. These two
ranges establish the stated uniform lower bound for $R$.

## Reflected extensions of actual extremizers

Write $[N]=\{0,\ldots,N-1\}$. For a progression-free $A\subset[\ell,N-1-\ell]$ and odd $t$ let $\nu_t(A)$ be the maximum number of pairwise disjoint supports $\{x,y,z\}$ for $x,y,z\in A$, $x\ne y$, $x+y+2z=t$. The set defining one support may have two or three vertices. For every odd $t$ in $[2N-2-2\ell,2N-1+2\ell]$ one has
\[
r_3(2N)\ge 2|A|-6\nu_t(A).
\] Delete the supports in a maximal matching, leaving $E\subset A$ of size at least $|A|-3\nu_t(A)$. The two sets $2E$ and $t-2E$ lie in $[2N]$ and have opposite parities. In a mixed three-term progression the endpoints belong to the same set. Either assignment of the two sets to endpoints and midpoint gives the equation $x+y+2z=t$ with distinct $x,y$. Its support would have survived the deletion, a contradiction.

In particular, suppose $r_3(2N)\le2(1-\varepsilon)r_3(N)$. Take any progression-free $B\subset[N]$ with $|B|\ge(1-\tau)r_3(N)$, fix $m\ge1$, and put $\ell=\lfloor N/(2m)\rfloor$. The no-carry product inequality gives $r_3(\ell)r_3(m)\le r_3(N)$, so trimming $\ell$ sites from each end leaves $A$ with
\[
 \nu_t(A)\ge (\varepsilon-\tau-2/r_3(m))r_3(N)/3
\]
for every odd $t$ in the displayed interval. A persistent doubling loss therefore forces linearly many disjoint representations at each of linearly many consecutive odd target values, uniformly for all sufficiently close maximizers.

### Simultaneous representations in genuine progression-free sets

There are absolute $c,c'>0$ and infinitely many $N$ for which some progression-free $A\subset[N]$ has $|A|\ge c r_3(N)$ and $\nu_t(A)\ge c r_3(N)$ for **every** integer $|t-2N|\le c'N$. This places a constraint on arguments for a sparse target that use only progression-freeness and a constant fraction of the maximum. The comparison constant here is bounded away from one.

Let $p$ be a large odd prime and $N=55p$. Choose an extremizer $S\subset[\lfloor p/2\rfloor]$ of size $r$. There is no modular wrap in its midpoint equation, so it also avoids nonconstant progressions in $\mathbb F_p$. Write $\alpha=r/p=p^{-o(1)}$, using Behrend's lower bound. For each of the six indices $i\in T=\{0,1,3,4,9,10\}$, independently choose a uniformly random invertible affine image $S_i$ of $S$ in $\mathbb F_p$, identifying its representatives with $[p]$. Form the union of $4p(1+i)+S_i$. Each summand is progression-free and $T$ is progression-free. A midpoint relation between the six summands forces an exact midpoint relation on their indices since the absolute low-coordinate defect is less than $2p$. The union is therefore progression-free. Its size $6r$ is at least a fixed positive multiple of $r_3(55p)$, by partitioning $[55p]$ into intervals of length $\lfloor p/2\rfloor$.

The disjoint triples of indices $(0,3,10)$ and $(1,4,9)$ both satisfy $i+j+2l=23$. For a chosen $t$ with $|t-2N|\le p/4$, their low coordinates must solve $x+y+2z=s=t-108p$ in $[p]^3$, where $7p/4\le s\le9p/4$. In the tripartite hypergraph of solutions there are $\gg p^2$ edges, maximum degree at most $p$, and every pair of vertices belongs to at most one edge. For the first bound one may independently take $x$ and $z$ within $p/24$ of $s/4$, setting $y=s-x-2z$.

For each index triple retain the vertices of its three independent masks. A given vertex survives with probability $\alpha$; in any one part the probability of retaining two distinct vertices is $r(r-1)/(p(p-1))\le\alpha^2$, by double transitivity. Thus the expected edge count is $\gg p^2\alpha^3$. Its variance is $O(p^2\alpha^3+p^3\alpha^5)$: disjoint edges have nonpositive covariance, while distinct intersecting edges meet in only one vertex. For each vertex $v$, conditional on retention, its retained degree $Y$ has mean at most $u=p\alpha^2$ and variance at most $u$. Indeed, distinct incident edges use distinct vertices of each other part and consequently have nonpositive conditional covariance. For $Y>2u$ one has $Y\le 2(Y-\mathbb EY)^2/u$. The expected number of edge incidences at retained vertices having degree above $2u$ is therefore $O(p\alpha)$. Chebyshev's and Markov's inequalities show, with failure probability $O(1/(p\alpha^2))$, that deleting those vertices leaves $\gg p^2\alpha^3$ edges. A maximal matching then contains $\gg p\alpha$ edges, since each of its edges meets at most $6p\alpha^2$ remaining edges.

The two index triples are independent. The probability neither furnishes this matching for a fixed $t$ is $O(1/(p\alpha^2)^2)$. Summing over all target values gives $O(1/(p\alpha^4))=o(1)$, proving the simultaneous assertion. Every matching counted uses distinct physical vertices, since the three bands of that matching are disjoint.

For odd targets there is a more efficient four-residue construction. At $N=12p$ it produces $|A|\ge r_3(N)/6$ and, for fixed $0<\delta<1$, 
\[
\nu_t(A)\ge (1-\delta-o(1))|A|/16\qquad(|t-2N|\le\delta N,\ t\text{ odd}).
\]
The residues $D=\{0,1,3,10\}\subset\mathbb Z/12\mathbb Z$ have only constant midpoint triples. Each odd residue has a representation $i+j+2l$ by three distinct residues of $D$: the ordered choices $(i,j,l)=(3,10,0),(3,10,1),(0,3,1),(0,1,3),(0,1,10),(1,10,0)$ cover $1,3,5,7,9,11$, respectively. Take four independent affine images $S_i$ modulo $p$ of a progression-free extremizer on $[(p+1)/2]$, now of size $m$. Its endpoints have sum at most $p-1$, so it remains progression-free modulo $p$. Set $A=\bigcup_{i\in D}(12S_i+i)$ using standard integer representatives. This is progression-free by reduction modulo $12$. The size comparison follows by partitioning $[12p]$ into at most $24$ intervals of length $(p+1)/2$.

For two different columns and $c\in\{1,2\}$ write $F(s)$ for their integer representation count $u+cv=s$, and $K_c(s)$ for the count using two full columns $[p]$. Its mean is $(m/p)^2K_c(s)$. Distinct pairs with the same sum use two distinct vertices in each column, giving nonpositive covariance and $\operatorname{Var}F(s)\le\mathbb E F(s)$. Thus one simultaneous choice of the four images has
\[
\sum_s |F(s)-(m/p)^2K_c(s)|^2=O(m^2)
\]
for each of the finitely many ordered column pairs and coefficients. This bound holds across the entire range of sums.

Choose residues $i,j,l$ representing $t$ and put $T=(t-i-j-2l)/12$, which lies between $(2-\delta)p-O(1)$ and $(2+\delta)p$. For every $x\in[p]$ one has $K_2(T-x)\ge (1-\delta)p/2-O(1)$. Summing over $x\in S_i$ and using Cauchy–Schwarz for the error gives at least $(1-\delta-o(1))m^3/(2p)$ solutions, since $p^2=o(m^3)$. For the two coefficient-one vertices the expected degree at a given vertex is at most $(1/2+O(1/p))m^2/p$, while the coefficient-two vertices have expected degree at most $m^2/p$. In each part remove vertices whose actual degree exceeds the corresponding upper bound by $h=\gamma m^2/p$. The argument of the appropriate error function is injective in that vertex, so the total number of incidences removed is $O((m^2/p)m^2/h^2+m^2/h)=O(p/\gamma^2)$ per part. Choose $\gamma\to0$ with $p^2/(\gamma^2m^3)\to0$. Each remaining edge meets at most $(2+o(1))m^2/p$ edges, giving a matching of size $(1-\delta-o(1))m/4$. Every estimate used the same four images for all $t$.

## Modular extensions and concentration on short arcs

Let $k\ge3$, let $A\subset[0,N)$ be $k$-AP-free, and take integers
$N\le P$ and $M\le(k-1)P$. Let $\nu_P(A)$ be the largest number of
vertex-disjoint supports of progressions of length $k$ and nonzero common
difference in $A\bmod P$. This definition allows a progression to revisit
a residue when $P$ is composite. Then
\[
 r_k(M)\ \ge\ \frac M P\bigl(|A|-k\nu_P(A)\bigr).
\]
Indeed, remove the vertices of a maximal matching. The remainder defines a
cyclic progression-free set $B$ of size at least the quantity in parentheses.
Every translate of its periodic lift to $[0,M)$ is progression-free. A
positive step of an integer progression of length $k$ there is strictly
less than $P$. Averaging the translate gives $M|B|/P$ points. In
particular, if $r_k(M)=(1+o(1))r_k(N)$ and $|A|=(1-o(1))r_k(N)$, then
every modulus $N\le P\le(1-c)M$ satisfies
$\nu_P(A)\ge(c-o(1))r_k(N)/k$ whenever $M\le(k-1)N$.

Here is a different extension available when many points of $A$ lie in a
short arc under the phase $a\mapsto\theta a\bmod1$. Write
$v=\|2\theta\|_{\mathbb R/\mathbb Z}>0$, $s=\lceil1/(3v)\rceil$, and
$A_0=\{a\in A:\|\theta a-b\|<1/24\}$. Then
\[
 2|A_0|\le r_k(N+s)\le r_k(N)+r_k(s).
\]
For $v\ge1/3$ one has $s=1$. For smaller $v$ one has
$1/3\le sv<2/3$. In both cases $\|2s\theta\|\ge1/3$ and
$\|s\theta\|\ge1/6$. Place $A_0$ and $A_0+s$ in $[0,N+s)$.
Their phase arcs are disjoint. Any three consecutive terms belonging to
both copies have a label second difference of $\pm s\theta$ or
$\pm2s\theta$, modulo one. The sum of the arc errors has absolute value
strictly below $4/24$. The second difference cannot vanish. Consequently
a $k$-term progression must stay inside one copy.

There is also a consequence at every fixed angular resolution. Suppose
$N\to\infty$ and $N\|j\theta_N\|\to\infty$ for every fixed positive
integer $j$. Then for fixed $m\ge1$, every $A_N\subset[0,N)$ attaining
$r_k(N)$ satisfies
\[
 \sup_b\frac{|\{a\in A_N:\|\theta_Na-b\|<1/(40m)\}|}{|A_N|}
 \ \le\ \frac{1+o(1)}{r_k(m)}.
\]
To prove it, choose $H_N=o(N)$ tending to infinity so slowly relative
to $N$ that $H_N\|j\theta_N\|\to\infty$ for each fixed $j$.
Such a choice follows by diagonalizing over finite lists of frequencies.
The finite geometric-sum formula and Weyl's criterion give
equidistribution of $s\theta_N$ for $0\le s\le H_N$. For a
$k$-AP-free $J\subset[0,m)$ of size $r_k(m)$, choose $s_j\le H_N$
with $\|s_j\theta_N-j/(4m)\|<1/(40m)$.
Translate the part of $A_N$ in the given arc by every $s_j$.
The resulting sets have disjoint phase arcs of radii $1/(20m)$.
In any arithmetic progression, the label second differences, divided by
$4m$, have circle distance from zero less than $1/(5m)$. Each is an
integer multiple of $1/(4m)$ with absolute value less than $1/2$, so
every label second difference is zero. The labels must therefore form an
ordinary progression in $J$ and be constant. The resulting union is
$k$-AP-free in $[0,N+H_N)$. Its size is at most $r_k(N)+r_k(H_N)$.
The product inequality gives
$r_k(H_N)r_k(\lfloor N/(2H_N)\rfloor)\le r_k(N)$, so the second term
is $o(r_k(N))$. All error bounds are uniform in the center $b$.

In particular, every weak limit of the corresponding phase probability
measures has Hausdorff dimension one. The displayed bound passes to
open arcs by the portmanteau theorem, and Behrend's bound
$r_k(m)\ge r_3(m)=m^{1-o(1)}$ gives the mass-distribution estimate at
every exponent smaller than one. This controls concentration on arcs and
leaves the relative growth at exceptional interval lengths open.

### Several phases and the cost of the cell boundaries

For a vector of $d$ phases and a dense torus orbit, the same argument
using a product of label sets gives a denominator $r_k(m)^d$.
A Euclidean sphere in $\{0,\ldots,m-1\}^d$ gives a second bound.
There are only $d(m-1)^2+1$ possible squared norms, and on each sphere
a midpoint relation forces equality. A single sphere therefore supplies
at least $m^d/(d(m-1)^2+1)$ labels. For fixed phases, $m$ and $d$,
there exists a finite $H$ such that for every center and every $N$,
\[
 m^d\,|A\cap Q|\le \bigl(d(m-1)^2+1\bigr)(r_k(N)+r_k(H)),
\]
where $Q$ specifies circular radius $1/(40m)$ in each coordinate.
[Lean proof](Erdos142PhasePacking.lean)

There is an explicit alternative when the finite orbit of length $H$
misses a target box of open coordinate radius $\delta$. Consider the
lattice
\[
 \Lambda=\{(2n/H,(n\theta-z)/\delta):n\in\mathbb Z,\ z\in\mathbb Z^d\}.
\]
The point $(1,w/\delta)$ above the missed center $w$ has Euclidean
distance at least one from $\Lambda$. The Euclidean covering-radius
transference bound gives a nonzero vector of $\Lambda^*$ with norm at
most $(d+1)/2$. The vectors of $\Lambda^*$ are
$(H(\ell-h\cdot\theta)/2,\delta h)$ for integral $\ell,h$. Thus when
$H>d+1$ there is $h\ne0$ satisfying
\[
 \|h\|_2\le(d+1)/(2\delta),\qquad
 \|h\cdot\theta\|_{\mathbb R/\mathbb Z}\le(d+1)/H.
\]
Consequently a violation of the sphere bound with $r_k(N+H)$ in place
of $r_k(N)+r_k(H)$ forces a short approximate relation between the
phases. The deduction uses the classical covering-radius theorem in
addition to the finite packing proof. [Transference bound](https://arxiv.org/abs/1907.09020)

There remains a cost exponential in the number of independent phases.
Suppose the occupied region of the torus consists of cells of coordinate
width less than $1/2$, and the cells exclude every mixed progression of
length $k$ on geometric grounds. Two different points of one coset of
$(\tfrac12\mathbb Z/\mathbb Z)^d$ would have to lie in different cells.
Alternating between these points would be a mixed progression of length
$k$. Hence at most one of the $2^d$ points in any such coset is occupied.
Translation invariance gives occupied volume at most $2^{-d}$.
The same argument on a finite group is formalized by
`two_torsion_limit`. Improving this rank dependence requires additional
information about which points of the integer set occupy each cell.

## Near-progressions forced by exact extremality

Let $r(N)=r_3(N)$ on $[0,N)$. For $A\subseteq[0,N)$ with no nonconstant three-term progression, and $t\ge1$, write $m_t(A)$ for the largest number of disjoint supports of triples $(x,y,z)\in A^3$ with $|x+z-2y|=t$. Repetition within a triple is allowed, so some edges have only two vertices. For every positive integer $d$,
\[
 m_d(A)+m_{2d}(A)\ge \frac{2|A|-r(N+d)}6 .
\]
Choose maximal matchings for each offset and delete their supports from $A$, leaving $E$. The deletion removes at most $3(m_d+m_{2d})$ points and kills every triple of both offsets. The two translates $E$ and $E+d$ are disjoint, since two elements at distance $d$ yield an offset-$d$ triple with a repeated entry. Their union is progression-free. Indeed, an equality
\[
 (x+i d)+(z+k d)=2(y+j d),\qquad i,j,k\in\{0,1\},
\]
forces $i+k-2j=0$ by the two forbidden offsets. Then $x=y=z$ by the defining property of $A$, and $i=j=k$ because the two-bit alphabet has only constant progressions. The union fits in $[0,N+d)$ and therefore $2|E|\le r(N+d)$.

Consequently, if $|A|\ge(1-\varepsilon)r(N)$, then
\[
 m_d(A)+m_{2d}(A)\ge ((1-2\varepsilon)r(N)-r(d))/6 .
\]
This is uniform for all $d=o(N)$ when $N\to\infty$: product packing gives $r(d)r(\lfloor N/(2d)\rfloor)\le r(N)$ and $r(m)\to\infty$. At each such pair of offsets at least one carries a matching of size $(1-2\varepsilon-o(1))r(N)/12$. If a sequence of sets is extremal only on the logarithm of the density, its relative size may be far too small for this conclusion.

For comparison, a single odd offset controls a doubling construction:
\[
 r(2N+d)\ge2(|A|-3m_d(A)).
\]
After deleting an offset-$d$ maximal matching, take $2E$ and $2E+d$. The sets are disjoint by parity. In any midpoint equation their endpoints must come from the same translate, so a mixed progression would give exactly $|x+z-2y|=d$. In particular some sublinear odd offset with $m_d(A)=o(r(N))$ for $(1-o(1))$-maximizers would suffice for $r(2N)\sim2r(N)$, by subadditivity. The two-offset estimate alone allows every odd offset to have a large matching.

A cut in the original interval also gives a lower bound on a single offset. For any integer $c\ge0$ and $d\ge1$,
\[
 |A|+|A\cap[c,c+d)|\le r(N+d)+6m_d(A).
\]
Remove the supports of an offset-$d$ maximal matching and denote the remainder by $E$. Take the union of $\{x\in E:x<c+d\}$ and $\{x+d:x\in E,\ x\ge c\}$. These two pieces occupy disjoint successive intervals. They count every element of $E$ once and those in $[c,c+d)$ twice. If a progression has both endpoints in one piece, its midpoint must be in that piece. If its endpoints belong to different pieces, the original three coordinates give a defect of magnitude exactly $d$. Thus the union is progression-free, and deleting the matching cost at most $6m_d(A)$ across the two cardinality terms. In particular a set attaining $r(N)$ and avoiding offset $d$ has at most $r(N+d)-r(N)$ points in every interval of width $d$. The finite inequality and both preceding constructions have Lean proofs. [Near-offset covering bounds](Erdos142NearOffsets.lean)

## Arbitrary erasures and disjoint near-maximizers

For every set of erased sites $X\subset[0,N)$, with $m=|X|$, one has
\[
r_k([0,N)\setminus X)\ \ge\ r_k(N)-2r_k(m).
\]
Indeed, for any $1\le h\le N$ translate an extremizer on $[0,N-h)$ by a uniformly chosen integer from $0$ through $h-1$. Each specified site belongs to the translate with probability at most $r_k(h)/h$. The offsets that cover it form a progression-free subset of $[0,h)$ by reflection. The translated set therefore loses at most $m r_k(h)/h$ sites on average. Use $h=m$ and $r_k(N-h)\ge r_k(N)-r_k(h)$. The case $m=0$ is immediate. [Finite erasure and packing theorems](Erdos142Erasure.lean)

The erasure costs $o(r_k(N))$ for every $m=o(N)$, uniformly in the locations of the erased sites. Quantitatively, $3^j m\le N$ implies $2^j r_k(m)\le r_k(N)$ by repeated two-copy packing. The interval thus admits $t$ pairwise disjoint progression-free sets, each of size at least $r_k(N)-2r_k(t r_k(N))$. Construct them successively, erasing all prior choices. In particular, any $t=o(N/r_k(N))$ is possible with relative size tending to one for every member. This abundance holds at the exceptional doubling scales too.

## Midpoints of shorter progressions at a bad doubling

Set $\ell=\lceil k/2\rceil$. For a progression-free $A\subset[0,N)$, let $T$ meet the gap midpoints of every odd-step length-$\ell$ progression in $A$. Index a half-integer midpoint $u+1/2$ by the integer $u$. Then
\[
2|A|\le r_k(2N)+4r_k(|T|+1).
\]
For $k=3$ one may take $|T|$ to be the number of odd integers in $A+A$. Hence if $r_k(2N)\le2(1-\varepsilon)r_k(N)$, every $A$ of size at least $(1-\varepsilon/2)r_k(N)$ has every such transversal of size at least $c_{k,\varepsilon}N$ for all sufficiently large $N$. For $k=3$, finding near-maximizers with $o(N)$ odd pair sums would suffice to eliminate the exceptional scales. Whether such near-maximizers exist remains open. [Finite midpoint-cover inequality](Erdos142MidpointCover.lean)

To prove the inequality take the two copies $2A$ and $2(A+t)+1$. For the even copy remove $2a$ if $a=u+t+1$ with $u\in T$. For the odd copy remove $2(a+t)+1$ if $a+t\in T$. An even-step progression stays in one copy. An odd-step progression alternates, and the terms in the parity of its starting point project to an odd-step length-$\ell$ progression in $A$. At one of its marked gaps the intervening site has been removed. For $0\le t<h$, each marker costs at most $r_k(h)$ removals from each copy across all choices of $t$, because the eligible original sites lie in an interval of length $h$. Some $t$ therefore costs at most $2|T|r_k(h)/h$ removals. The two copies fit in $[0,2N+2h)$. Take $h=|T|+1$ and apply subadditivity twice. This proof uses the extremal number at a scale determined by the transversal's size.

There is also a directional test for smaller dilations. Let $A\subset[0,N)$ and $B\subset[N+\lceil h/2\rceil,N+h)$ both exclude $k$-term progressions. Every mixed progression taking points from the two sets has just its last point in $B$, since its step exceeds the diameter of $B$. If $\nu$ is the largest number of vertex-disjoint such progressions, deleting the vertices of a maximal matching gives
\[
 k\nu\ge |A|+|B|-r_k(N+h).
\]
For $h\sim\eta N$ and a prescribed positive-density subset $U$ of that outer half-interval, one can select $B\subset U$ of size $\gg_{k,\eta,|U|/N}r_k(N)$. For example, cyclically translate an interval extremizer inside a group of order at least $2(N+h)$, and intersect with $U$. The original extremizer is progression-free modulo this order: a consecutive second difference has magnitude less than the modulus, so modular vanishing implies integer vanishing. The expected intersection is $|U|r_k(N)$ divided by the group order. Thus a relative plateau from $N$ to $N+h$ requires every near-maximizer to contain linearly many disjoint length-$(k-1)$ progressions extrapolating into each such prescribed $U$. Reflection gives the same test at the left endpoint.

## Avoiding prescribed positive differences

Let \(r_{k,F}(N)\) impose the additional condition \(x+f\notin A\) for
\(x\in A,\ f\in F\), where \(F\) is a finite set of positive integers.
For \(1\le H\le q\) the following inequality holds at every scale:
\[
 q\,r_{k,F}(N)\ \ge\
 r_k(qN)-r_k(HN)-|F|\,r_k(qN)\frac{r_k(H)}H.                    \tag{6}
\]
Indeed, take an extremizer \(A\) at \(qN\) and average the dilation \(d\)
over \(q-H+1,\ldots,q\). For each \(x\in A\) and \(f\in F\), the
dilations with \(x+fd\in A\) form a \(k\)-AP-free subset of these \(H\)
successive values. For one \(d\), deleting all such \(x\) therefore costs
at most the last term in (6). The tail after the first \(dN\) positions
costs at most \(r_k(HN)\). The \(d\) residue classes in the remainder
give \(d\) progression-free sets on \([0,N)\) after division by \(d\),
each avoiding \(F\). The largest proves (6). [Kernel-checked finite
inequality](Erdos142FixedDifferences.lean)

Choose \(H\to\infty\) with \(H=o(q)\). The elementary ternary packing
inequality gives \(r_k(HN)=o(r_k(qN))\), uniformly in \(N\), and
Szemerédi gives \(r_k(H)/H\to0\). Thus
\[
 r_{k,F}(N)\ge(1-o_q(1))\,r_k(qN)/q .
\]
This also allows a growing \(F\) whenever \(|F|r_k(H)/H=o(1)\).
In particular all gaps from 1 through a slowly growing threshold can be
excluded while retaining relative size \(1-o(1)\) at scales where the
normalized density remains within \(1+o(1)\) over a growing forward
window. The uniform dyadic-window theorem at the start of this note
gives such windows on a set of dyadic exponents of density one.

There is a complementary estimate for every cyclic modulus, including
composite moduli. If \(S\subset\mathbb Z/M\) has density \(\alpha\),
a random invertible dilation creates at most
\[
 |S|\alpha^{1/3}\sum_{f\in F}(6f)^{1/3}                         \tag{7}
\]
forbidden ordered pairs in expectation. Use normalized Fourier
transforms with respect to Haar probability and let \(U\) denote the
probability measure uniform on the units. On a prime power \(p^a\),
the normalized Fourier transform of \(U\) is 1 at zero,
\(-1/(p-1)\) at the \(p-1\) nonzero frequencies divisible by
\(p^{a-1}\), and zero elsewhere, by subtracting the multiples of \(p\)
from the full geometric sum. The Chinese remainder theorem gives
\[
 \sum_\xi|\widehat U(\xi)|^3
 =\prod_{p\mid M}\left(1+\frac1{(p-1)^2}\right)
 \le\exp(\pi^2/6)<6 .
\]
Replacing \(U\) by its image under multiplication by \(f\) increases the
sum by at most \(\gcd(f,M)\le f\). Since
\(\sum_\xi|\widehat{1_S}(\xi)|^3\le\alpha^2\) by Parseval,
Hölder gives
\(\mathbb E_{x,u}1_S(x)1_S(x+fu)\le(6f)^{1/3}\alpha^{4/3}\).
Inverting the unit multiplier preserves its law, so summing over \(f\)
proves (7). In particular, for cyclic caps of density tending to zero,
arbitrary prescribed finitely many differences can be removed with
relative loss tending to zero after dilation.

For an interval cap \(A\subset[0,N)\) and \(M\ge N\), let
\(\nu_M(A)\) be the modular progression matching number defined above.
Delete the supports of a maximal matching, dilate by a unit, then apply
an independent random translation before restricting to \([0,N)\).
The three costs just calculated give
\[
 r_{k,F}(N)\ge |A|-k\nu_M(A)
   -|A|\left[\frac{M-N}M+
    \left(\frac{|A|}{M}\right)^{1/3}\sum_{f\in F}(6f)^{1/3}\right].
\]
Hence if gap avoidance costs a fixed fraction \(\epsilon\) of the
interval extremum for a fixed \(F\), every \((1-\epsilon/4)\)-maximizer
at those scales has \(\gg_k\epsilon r_k(N)\) disjoint wrapping
progressions for *every integer* \(N\le M\le(1+\epsilon/4)N\), for all
sufficiently large \(N\). For \(k=3\) these are signed integer
midpoint defects \(x+z-2y=\pm M\).

Avoidance of fixed pair differences alone is compatible with many
disjoint triples at every small odd midpoint defect, even at a fixed
fraction of the true extremal cardinality. For every finite \(F\),
\(0<\delta<1\), and all sufficiently large primes \(p\), there is a
three-term-progression-free \(A\subset[0,10p)\) avoiding \(F\), with
\[
 |A|\ge (1/5-o(1))\,r_3(10p),
 \qquad
 m_d(A)\ge (1-\delta-o(1))\,|A|/16
 \quad(1\le d\le 10\delta p,\ d\ \text{odd}).
\]
Here the matching may be taken entirely in the *signed* equation
\(x+z-2y=d\), and the same estimate holds for negative odd \(d\) in
this range. Use \(D=\{0,1,3,4\}\subset\mathbb Z/10\), a set with only
constant midpoint triples. The distinct tag triples \((i,j,l)\)
\[
 (0,3,1),\ (0,1,4),\ (0,1,3),\ (3,4,0),\ (1,4,3)
\]
give \(i+j-2l\) congruent to \(1,3,5,7,9\), respectively. With
\(m=r_3((p+1)/2)\), take four independent random invertible affine
images \(S_i\) in \(\mathbb Z/p\) of a fixed extremizer on
\([0,(p+1)/2)\). The union of \(10 S_i+i\) is progression-free and has
size \(4m\), at least \(r_3(10p)/5\) by interval partition.

For each pair of distinct columns impose the same simultaneous \(O(m^2)\)
squared-error bounds used for the four-residue convolution argument
above, also allowing reflection \(u\mapsto p-1-u\) in either column.
Their expectations are \(O(m^2)\). Meanwhile the expected number of
pairs at gaps in \(F\) in the entire union is \(O_F(m^2/p)=o(m)\).
This follows by independence for distinct columns and by two-transitivity
in one column. Markov's inequality gives a common choice satisfying all
squared-error bounds and having \(o(m)\) forbidden pairs. Delete one
endpoint per forbidden pair.

For any admissible signed \(d\), the tagged low coordinates satisfy
\(x+z-2y=(d-i-j+2l)/10\). Reflecting \(y\) transforms this to
\(x+z+2y'=2p-2+(d-i-j+2l)/10\), which lies in
\([ (2-\delta)p-O(1),(2+\delta)p+O(1)]\).
The convolution and maximum-degree estimates already proved above now
supply at least \((1-\delta-o(1))m/4\) disjoint triples, for every
target at once. Deleting \(o(m)\) sites costs at most \(o(m)\) edges
of each matching. This gives the claimed bound.

## Short words at every interval length

Fix a progression length \(k\ge3\). For \(N\ge1\), take a pilot interval of length \(m=1+\lfloor\log_2 N\rfloor\). Set
\[
 t=\min\{\lfloor\log_4 N\rfloor,\lfloor\log_2\lfloor m/r_k(m)\rfloor\rfloor\},
 \qquad D=\lfloor N/4^t\rfloor,\qquad L=2^t D .
\]
Let \(E_k(N)=m_D(L)/L\), where \(m_D(L)\) is the finite maximum on a word of length \(L\) testing only steps up to \(D\). Szemerédi's theorem on the pilot interval gives \(t\to\infty\), hence \(L/N\le2^{-t}\to0\). Both the pilot and the trial word use \(o(N)\) sites. At every sufficiently large integer \(N\),
\[
 \left|\log(1/E_k(N))-\log(N/r_k(N))\right|\le11\sqrt{t},
 \qquad \log(N/r_k(N))\ge t\log2-1.
\]
Therefore the two logarithms have ratio tending to one over all lengths. This permits a factor \(\exp(O(\sqrt t))\) between the corresponding cardinalities. Proving relative error tending to zero for the cardinalities requires tighter control. [Construction and convergence](Erdos142LogDensity.lean)

The first estimate uses the digit product with Behrend's construction across a single band of \(3t+1\) doublings around \(N\). Periodic repetition with padding bounds the error at both ends. The resulting pointwise bound is \(2^{1-t}+\log 2+4\sqrt{(3t+1)\log 2}\). For the second estimate, a test at cutoff \(m\) has periodic density at most \(r_k(m)/m\), and repeating an unrestricted length-\(N\) word costs at most \(m/N\) on the logarithmic scale. [Pointwise and mean error bounds](Erdos142PeriodicWindows.lean)

## Prime divisibility and common differences

Let \(p\le k\) be prime. Given any finite \(A\), delete the least populated class of \(\lfloor x/q\rfloor\bmod p\) for a positive integer \(q\). At least \((1-1/p)|A|\) points remain. If a retained progression has step divisible by \(q\), its quotient step must be zero modulo \(p\), since any nonzero quotient step visits all \(p\) residues in its first \(p\) terms. For \(q=p^h\), let \(R\) be the sum of the maxima in the \(q\) residue rows of \([0,N)\). The row lengths are \(\lfloor N/q\rfloor\) or \(\lceil N/q\rceil\). Applying the deletion at places \(1,p,\ldots,p^{h-1}\) to the union of independent row maximizers gives
\[
 (1-1/p)^hR\le r_k(N)\le R.
\]
At prime dilation the exact inequality is \((p-1)r_k(N)\le r_k(pN)\). For example, the prime seven gives \(5r_k(N)\le3r_k(2N)\) for every \(k\ge7\). [Prime row and dilation bounds](Erdos142PrimeDilation.lean)

The longer period \(M=p^e\le k\) improves the retained fraction at each digit place. Omit the least populated class of \(\lfloor x/q\rfloor\bmod M\). If a surviving progression has step \(qd\) and \(p\nmid d\), its quotient visits all \(M\) residues in its first \(M\) terms, since \(d\) is a unit modulo \(M\). Taking \(q=1,p,\ldots,p^{h-1}\) in succession therefore gives
\[
 (1-1/M)^h R\le r_k(N),\qquad
 p^h(1-1/M)^h r_k(n)\le r_k(p^h n).
\]
Both bounds hold at every integer length. The second uses equal residue rows. In particular \(r_8(2n)\ge 7r_8(n)/4\), improving the coefficient \(5/3\) available from prime seven. If \(k\) is a power of two then \(r_k(2n)\ge(2-2/k)r_k(n)\). More generally, when \(k=p^e\) with \(e\ge1\), the coefficient \(p(1-1/k)\) is sharp over all integer lengths. At \(n=k/p\), the two maxima are \(n\) and \(k-1\). For a fixed \(k\) the estimate still permits a constant loss from linear scaling. [Prime-power period and row estimates](Erdos142PowerDilation.lean) · [Upstream theorem](upstream/Erdos142GeneralBridge.lean)

For a prime $p$, suppose $t p^e\le k$ and let $U\subseteq\mathbb Z/p\mathbb Z$ contain no nonconstant $t$-term progression. All integer lengths satisfy
\[
r_k(pN)\ \ge\ p\left(1-\frac{p-|U|}{p^{e+1}}\right)r_k(N).
\]
Choose a least populated residue class modulo $p^e$. In this class keep the sites whose next digit belongs to a suitable translate of $U$. Averaging the translate costs at most the fraction $(p-|U|)/p$ of that class. Every progression with step prime to $p$ visits the chosen class at least $t$ times. Its next digits at those visits form a nonconstant progression in $\mathbb Z/p\mathbb Z$. This proves the bound on the full residue-row construction. In particular, taking $p=3$, $e=1$ and a singleton $U$ gives $r_k(3N)\ge 7r_k(N)/3$ for every $k\ge6$. [Partial-period theorem and tripling](Erdos142PowerDilation.lean)

### Low digits depending on source parity

For every integer $N\ge0$ and every $k\ge3$ the parity construction gives
\[
2r_k(13N)\ge 9r_k(N),\qquad r_k(15N)\ge5r_k(N),\qquad
2r_k(17N)\ge11r_k(N).
\]
For radix $M$, place the digits in $E$ over every even member of a source extremizer and those in $O$ over every odd member. Exchanging the two digit sets gives two packings whose total size is $(|E|+|O|)r_k(N)$. The following pairs work. [Finite packing theorem](Erdos142ParityDigits.lean)

| $M$ | $E$ | $O$ |
|---|---|---|
| 13 | $1,2,5,7,10,11$ | $1,3,11$ |
| 15 | $0,3,4,10,11,14$ | $0,6,8,14$ |
| 17 | $1,6,10,12,15,16$ | $8,10,11,15,16$ |

Each digit set is three-term-progression-free. In an output midpoint equation, the source defect $x_0+x_2-2x_1$ is at most one in absolute value. If its absolute value is one, the two endpoints have opposite source parity. The three digits would satisfy $e+o=2b\pm M$ with $e\in E$, $o\in O$, and $b\in E\cup O$. Finite checking excludes these equalities for every row. Hence every output progression projects to an ordinary progression in the source. The source property forces a single fiber, and the digit property gives zero step inside it. [Upstream extrema](upstream/Erdos142GeneralBridge.lean)

### Adding odd sites while retaining the entire even copy

For a three-term cap \(A\subset[0,N)\), let \(G=\{b\in A:2b+1\notin A+A\}\). Form a graph on \(G\) with an edge between \(x\) and \(z\) when \(x+z+1=2a\) for some \(a\in A\). Each edge joins an even site and an odd site. If \(\nu\) is the size of a maximum matching, the largest cap of the form \(2\cdot A\cup(2\cdot B+1)\) with \(B\subseteq A\) has exactly
\[
 |A|+|G|-\nu
\]
sites. An even-step progression stays inside one copy and projects to a progression in \(A\). For an odd step, an odd midpoint \(2b+1\) occurs exactly when \(2b+1\in A+A\), so all candidates must come from \(G\). An even midpoint \(2a\) occurs exactly when two retained members of \(G\) form a graph edge. The allowed sets \(B\) are therefore precisely the independent sets of this bipartite graph. König's matching theorem gives the formula.

For a classical Behrend sphere, \(G=A\) and the graph has no edges. Write each site using digits \(u_i\in\{0,\ldots,b-1\}\) in base \(L=2b\), with \(\sum_i u_i^2=R\) fixed. Every digit vector has \(\sum_i u_i\equiv R\pmod 2\). In either possible equation \(x+z=2y+L^j\) or \(x+z+L^j=2y\), addition is carry-free since every doubled-digit sum is at most \(2b-2\) before the extra unit in coordinate \(j\). Comparing total digit sums modulo two rules out both equations for every digit position \(j\). Taking \(j=0\) therefore gives a cap \(2\cdot A\cup(2\cdot A+1)\) of size exactly \(2|A|\) in \([0,2N)\). At the other extreme, the ternary alphabet \(P_j=\{\sum_{i<j}b_i3^i:b_i\in\{0,1\}\}\) has \(P_j+P_j=[0,3^j-1]\) in integer sites. Only its largest site belongs to \(G\). Whether near-maximizers permit a large independent set of these candidates at every length remains open.

A list of test directions can contain many integers and still involve few distinct digit places. Suppose every nonzero listed direction \(d\) has \(q\mid d\) and \(qp\nmid d\) for some \(q\) in a set of \(s\) positive places. Taking \(A=[0,N)\) shows that the restricted maximum is at least \((1-1/p)^sN\). For \(k=p=3\), a successful test within a factor \(C\) must therefore satisfy, at all sufficiently large lengths,
\[
 s\log(3/2)+\log C\ \ge\ \frac1{2\cdot10^{172}}
 \left(\frac{\log N}{1+\log\log N}\right)^{1/6}.
\]
If at most \(m\ge1\) listed directions escape all chosen places, the more general lower bound is \((1-1/p)^s N r_k(m)/(4m)\). [Direction sieve and necessary number of places](Erdos142DirectionSieve.lean)

## All-scale deletion of a prescribed pair difference

Write \(b(N)\) for the maximum size of a 3-AP-free subset of \([0,N)\)
in which consecutive integers never both occur. For every positive integer
\(H\),
\[
  2H r_3(N)\le 3H\bigl(b(N)+H\bigr)+r_3(N)r_3(H).
\]
In particular, \(\liminf_{N\to\infty} b(N)/r_3(N)\ge 2/3\).
Both assertions are kernel-checked in [the unit gap module](Erdos142UnitGap.lean).

For an extremizer \(A\), let \(q_d=|\{a\in A:a+d\in A\}|\).
Summing over \(1\le d\le H\) gives at most \(|A|r_3(H)\), by fixing the
left endpoint and counting on the interval of possible right endpoints.
Choose \(d\) with \(Hq_d\le |A|r_3(H)\). At phase \(t\in\mathbb Z/3\), retain
\(x\in A\) with \(x\equiv t\), and also \(a+d-1\) for \(a\in A\) with
\(a+d\equiv t\) and \(a+d\notin A\). Every progression lies in a single
residue and thus translates to a progression in \(A\). The deleted
\(q_d\) pairs account for every possible unit gap. The three outputs have
total size \(2|A|-q_d\). Truncating each at \(N\) loses at most \(H\).
For the limit, first choose \(H\) so that \(r_3(H)/H\) is small, then use
\(r_3(N)\to\infty\).

A two-scale form retains both complete copies of an extremizer at the
shorter length. Put the first copy at \(3A\) and the second at
\(3(A+d-1)+2\), omitting the latter site whenever \(a+d\in A\).
The identical collision count now gives
\[
 2H r_3(N)\le H\bigl(b(3N)+3H\bigr)+r_3(N)r_3(H),
 \qquad b(3N)\ge(2-o(1))r_3(N).
\]
In particular, along any sequence with
\(b(3N)/r_3(3N)\to2/3\), one has
\(r_3(3N)/(3r_3(N))\to1\) by interval partition in the opposite
direction. [Finite and asymptotic interleaving](Erdos142UnitGap.lean)

The same phase argument on paper treats every finite family \(F\) of positive
pair differences at every fixed progression length \(k\ge3\). Choose an odd
prime \(q\) not dividing any element of \(F\), and put
\(D=\{0,\ldots,(q-1)/2\}\). At phase \(t\), retain \(y\) if its label
\(r=(y+t)\bmod q\) lies in \(D\) and \(y-qur\in A\), with
\(1\le u\le H\). Every modular midpoint triple in \(D\) is an ordinary
integer midpoint triple, since the endpoint sum and twice the midpoint both
belong to \([0,q-1]\). Thus the labels of an integer progression in the
output are themselves an integer arithmetic progression. Subtracting
\(qur\) at the corresponding sites preserves the progression. If the image
is constant, reducing modulo \(q\) shows that every label agrees, so the
original progression was constant too. A decreasing image can be reversed.

If two retained sites differ by \(f\in F\), their labels \(r,s\) are
distinct and their source sites have difference \(f-qu(s-r)\). For each
fixed \(f,r,s\) and each fixed first source site, the second source is a
nonconstant arithmetic progression as \(u\) varies. At most \(r_k(H)\)
indices hit \(A\), since their preimage is \(k\)-AP-free (reverse order
for negative step). Summing and averaging over \(u,t\) makes the loss from
discarding one endpoint of every collision \(O_{q,F}(|A|r_k(H)/H)\).
Before deletions the expected size is \(|D||A|/q\), and cropping costs
\(O(q^2H)\). The relative lower bound is therefore
\((q+1)/(2q)-o(1)\) at every scale. If some prime \(p\le k\) divides
none of the forbidden differences, take \(q=p\), omit only one residue
and use the same shifts. A progression of length \(k\) avoiding one
residue has step zero modulo \(p\), giving the stronger lower fraction
\(1-1/p-o(1)\).

There is a ceiling for transfer by fixed residue translations. In an odd
cyclic group \(G\), suppose \(h:D\to\mathbb R\) is nonconstant and preserves
midpoint equations on \(D\). Write \(\alpha=|D|/|G|\), and let \(S,T\) be
its minimum and maximum level sets. Reflection about an extreme label shows
that each level has size at least \((2\alpha-1)|G|\). Since the levels
are disjoint, \(\alpha\le2/3\).

In fact, if \(\alpha>8/13\), all of \(D\) lies in two cosets of the
index-three subgroup and \(h\) is constant on each occupied coset.
Indeed, \(2\cdot T-S\) is disjoint from \(D\), where \(2\cdot T\) denotes
the dilate. Kneser's theorem applied to this sumset gives its stabilizer
\(H\) size at least \((5\alpha-3)|G|\). The odd index \(n=[G:H]\) is
strictly below 13 and is greater than one. In the quotient the sumset takes
at least \(2\lceil n(2\alpha-1)\rceil-1\) cosets, whereas its complement
bound allows at most \(n(1-\alpha)\). These are incompatible for
\(n=5,7,9,11\). Hence \(n=3\) and an entire coset misses \(D\). Each of
the other two cosets has relative density at least \(3\alpha-1>2/3\),
so the preceding extreme-level argument forces a constant there. At
density \(2/3\), this classifies all nonconstant examples. In particular,
a transfer that requires distinct phase values at every retained pair
separated by a multiple of three cannot exceed density \(8/13\) on an
odd cyclic group. At higher density either occupied coset has relative
density above one half, which ensures such a pair with equal phase value.

A related direct doubling construction would compress a site \(y\) to
\((y-h(y\bmod q))/2\). Integral compression requires an even modulus and
\(h(r)\equiv r\pmod2\). Every midpoint-preserving mask with this property
has density at most \(7/12\). At a maximum \(y\), the opposite parity
class contains at most \(q/4\) occupied labels, since reflection about
\(y\) pairs each such label with an unoccupied label. At density above
\(7/12\), the parity class of \(y\) then has more than \(q/3\) occupied
sites, or relative density above \(2/3\). Its occupied sites all have
the same \(h\)-value by the extreme-level bound. If any site of the
opposite parity is occupied, it is the midpoint of two of these
majority-parity sites, since more than half the parity coset is occupied.
Its \(h\)-value must equal theirs, contradicting parity. Thus this type
of compression cannot improve the verified all-scale doubling constant
\(160/137>7/6\).

These bounds on pair deletion leave open both the relative limit for
\(r_k(N)\) and whether the unit-gap deletion proportion tends to zero at
every scale.

## Detecting cyclic matchings by finitely many ordinary folds

Write \(\nu_q(A)\) for the modular matching number above and \(\nu_{\rm int}(B)\) for the largest number of disjoint ordinary positive-step \(k\)-progressions in \(B\). Fix \(k\ge3\), let \(H=2(k-1)\), and choose \(q\ge N\) with \(q\equiv1\pmod{H!}\) and \(q-N<H!\). For \(q\) sufficiently large, every \(A\subseteq[0,N)\) satisfies

\[
 \nu_q(A)\le \sum_{j=1}^H\sum_{v\in\{0,\lfloor q/2\rfloor\}}
 \nu_{\rm int}\bigl(\{(jx+v)\bmod q:x\in A\}\bigr)\le 2H\nu_q(A).
\]

For a nonzero step \(d\bmod q\), two of the \(H+1\) circle points \(0,d/q,\dots,Hd/q\) have circular separation at most \(1/(H+1)\). Hence some \(1\le j\le H\) has \(0<\|jd/q\|\le1/(H+1)\). The strict inequality follows because each \(j\) is a unit. After multiplication by this \(j\), the entire modular progression travels monotonically along an arc of length at most \(q(k-1)/(2k-1)<q/2\) in integer units. One of the two opposite cuts at \(0\) and \(-\lfloor q/2\rfloor\) misses this arc. Using that cut turns the original ordered progression, or its reverse, into an ordinary one. Assign each member of a maximum modular matching to one such pair \((j,v)\). Each fixed fold is a bijection and thus preserves disjointness, giving the first inequality. The inverse of a fold takes an ordinary progression back to a modular progression, proving the second.

In particular a fixed relative deficit in \(r_k(\lfloor\lambda N\rfloor)/(\lambda r_k(N))\), for any fixed \(1<\lambda\le k-1\), forces a positive proportion of disjoint ordinary progressions on one of these \(2H\) folds of **every** near-maximizer. Indeed, removing the support of a maximum modular matching leaves a cyclic cap of size at least \(|A|-k\nu_q(A)\), and its periodic lift gives the earlier lower bound \(r_k(M)\ge(M/q)(|A|-k\nu_q(A))\) for \(M\le(k-1)q\). Conversely, finding near-maximizers whose finitely many folds have matching number \(o(r_k(N))\) would prove linear lower growth at all these dilations. A matching obstruction can therefore be tested using this fixed family at arbitrary interval lengths. The existence of a suitable near-maximizer remains open. The Lean development proves the finite matching comparison and integer-extremum transfer, and constructs an admissible modulus within \(H!+1\) of every interval length. [Verified fold and matching theorems](Erdos142FoldTransfer.lean)

### Pure binary rotations at three terms

There is a second detection result without translations or other multipliers for \(k=3\), \(q=2^m-1\). Write \(R_i x=2^ix\bmod q\), represented in \([0,q)\). For a modular triple \((a,b,c)\), put
\[
 t_i=(R_i a+R_i c-2R_i b)/q\in\{-1,0,1\}.
\]
If \(a_i,b_i,c_i\) are the respective leading bits of the rotated words, direct reduction modulo \(q\) gives \(t_{i+1}=2t_i-(a_i+c_i-2b_i)\). Thus \(t_i=1\) requires \(b_i=0\) and \(t_i=-1\) requires \(b_i=1\). Two adjacent nonzero \(t_i\)'s must have the same sign. It follows that the positions with \(t_i=0\), which give ordinary progressions, cover all transition edges in the cyclic binary word of the midpoint. Their number is at least the size of a maximum matching in that transition graph.

For all but \(2^m\exp(-c m^{3/5})\) midpoints this matching has size at least \(m/3-O(m^{4/5})\). For the expectation, scan a uniform independent bit string from the left. Match the first two bits if they differ and advance two places; otherwise advance one place. This greedy matching is maximum on the linear path. By conditioning on the comparison, its expected size \(E_n\) satisfies \(E_n=(1+E_{n-2}+E_{n-1})/2\), \(E_0=E_1=0\), since conditional on equality the remaining first bit is still fair. Induction gives \(E_n=n/3+O(1)\). Changing one bit changes the maximum matching size by at most one, by removing its incident matched edge. Bounded differences gives the claimed exceptional count after allowing the cyclic closure, which can only increase the matching size.

A modular matching has distinct midpoints. Average the number of its members unwrapped in each rotation to obtain
\[
 \frac1m\sum_{i=0}^{m-1}\nu_{\rm int}(R_i A)
 \ \ge\ (1/3-O(m^{-1/5}))
 \bigl(\nu_q(A)-2^m\exp(-c m^{3/5})\bigr).
\]
In particular the exception count is \(o(|A|)\) for sets of at least Behrend size \(2^m\exp(-O(\sqrt m))\). A fixed deficit in the doubled integer extremum at these lengths forces a linear-sized ordinary matching on a positive proportion of the binary rotations of each near-maximizer.

### A single generator on every odd modulus

For \(k=3\) a different estimate needs only the first few powers of the map \(T(x)=2x\bmod q\), without any translate. For every odd \(q\), every integer cap \(A\subset[0,q)\) and every positive integer \(B\),
\[
 \nu_q(A)\le \sum_{i=0}^{B-1}\nu_{\rm int}(T^i A)
                 +2r_3(\lceil q/2^B\rceil).
\]
Use the signs \(t_i\) of the preceding proof, now writing the leading digit as \(\lfloor 2T^i b/q\rfloor\) for an arbitrary odd modulus. If a matched triple stays wrapped for \(B\) successive iterates, its signs are all equal. The first \(B\) binary digits of \(b/q\) are therefore either all zero or all one. Such midpoints lie in two end intervals of at most \(\lceil q/2^B\rceil\) integer sites each. Since the midpoints are distinct and belong to the original cap, these account for at most the final error term. Every other matched triple is an ordinary progression on some indicated iterate, and doubling is a bijection modulo \(q\).

Choose the least odd \(q\ge N\). From \(160r_3(n)\le137r_3(2n)\) and the subadditivity bound \(r_3(n+s)\le r_3(n)+s\), one obtains for each fixed \(B\)
\[
 \limsup_{N\to\infty}\frac{r_3(\lceil q/2^B\rceil)}{r_3(N)}
 \le(137/160)^B .
\]
Indeed \(2^B\lceil q/2^B\rceil\le N+2^B\), and \(r_3(N)\to\infty\). A near-maximizer \(A_N\) for which each fixed \(T^iA_N\) can be made an integer cap by deleting \(o(r_3(N))\) points therefore has \(\nu_q(A_N)=o(r_3(N))\), by taking \(B\to\infty\) after the large-\(N\) limit. A sufficient condition is \(|A_N\triangle T A_N|=o(r_3(N))\): the symmetric difference from the \(i\)-th iterate is at most \(i\) times the one-step difference. The periodic-lift inequality then gives \(r_3(\lfloor\lambda N\rfloor)\ge(\lambda-o(1))r_3(N)\) for every fixed \(1\le\lambda\le2\). Thus a fixed relative deficiency at any such scale forces a genuinely ordinary matching in one of \(O(1+\log(1/\epsilon))\) pure doublings of every near-maximizer, with the constant chosen for the deficiency \(\epsilon\). [Finite doubling estimate](Erdos142DilationBounds.lean) · [Verified one-step transfer](Erdos142FoldRotation.lean) · [Exactly invariant cyclic construction](Erdos142OrbitCaps.md)

### What window entropies of an exact cyclic maximizer can detect

Let \(m\) tend to infinity through primes, \(q=2^m-1\), and let \(A\subseteq\mathbb Z/q\) be any set of density \(\alpha>0\). Suppose \(b_0=\lceil\log_2(1/\alpha)+2\log_2 m+(\log m)^2\rceil=o(m)\). An invertible affine image of \(A\) has the following property. For a uniform point of that image, after deleting **any circular window** of at least \(3b_0\) bits, the remaining bits have relative entropy \(o(1)\) from uniform. In particular the image is an exact cyclic maximizer if the input set is. Here and below entropy uses natural logarithms.

For fixed window width \(b\), put \(B=2^b\). Rotate to make it the least significant window and partition the \(q\) points by their remaining bits. This gives \(C=2^{m-b}\) interval bins of length \(B\), apart from the last of length \(B-1\). For a uniform unit multiplier and an independent uniform translation, let \(p_s\) denote the resulting proportion of points in bin \(s\). Then
\[
 \mathbb E\left[C\sum_s p_s^2-1\right]
 \ll \frac1{\alpha B}+\frac{\log m}{m}.
\]
Indeed two distinct source points with difference having gcd \(g\) with \(q\) are uniform on the \(q\varphi(q/g)\) ordered pairs in that gcd class. In a bin of size \(l\), at most \(l^2/g\) ordered distinct pairs have difference divisible by \(g\): in each residue class modulo \(g\), each point has at most \(\lceil l/g\rceil-1\le l/g\) partners. Summing \(l^2\le Bl\) bounds the probability of landing in one bin by \(B/(g\varphi(q/g))\le (B/q)(q/\varphi(q))\). The diagonal pairs give \(C/|A|\). Finally every prime divisor \(p\mid q\) has multiplicative order \(m\) for 2, hence \(p=2mj+1\) for prime \(m>2\). There are at most \(m\) such primes, and their positive \(j\)'s are distinct. Thus \(\sum_{p\mid q}1/p=O(\log(m)/m)\) by the harmonic sum, giving the same bound for \(q/\varphi(q)-1\). Rotating a uniformly random affine image preserves its law.

Choose the \(\lfloor m/b_0\rfloor\) disjoint consecutive windows of length \(b_0\) beginning at offsets \(0,b_0,2b_0,\ldots\), leaving a short terminal gap. Every cyclic window of length at least \(3b_0\) contains a chosen one. The sum of the displayed divergences on the chosen windows has expectation \(O((\log m)/b_0)=o(1)\), so some affine image has this sum \(o(1)\). Relative entropy is at most this chi-squared divergence. Projection down to any smaller set of surviving bits decreases relative entropy to uniform, proving the assertion for all windows simultaneously.

Therefore in every such \(b\)-window the conditional entropy of the bits given their complement equals
\[
 b\log2-\log(1/\alpha)+o(1)
\]
by the entropy chain rule and \(\log q=m\log2+o(1)\). An exact cyclic extremizer has \(\log(1/\alpha)=O(\sqrt m)\), by embedding an integer extremizer on the lower half of the residues, and \(\log(1/\alpha)\to\infty\) by Roth's theorem. Taking \(b=\lfloor m^{2/3}\rfloor\) therefore yields \(\asymp m^{1/3}\) disjoint windows, *each* incurring the entire global entropy deficit up to \(o(1)\). The angular rotations of an actual cyclic maximizer allow these losses to be shared across all positions. The three-point matching criterion above retains information these window entropies discard.

## Ordinary summation across interval lengths

Set \(S_k(N)=\sum_{n=1}^N r_k(n)\) and \(\Delta_k(N)=2r_k(N)-r_k(2N)\). For every \(m\le N\),
\[
  2m\Delta_k(N)\le4m r_k(m)+4S_k(N)-S_k(2N).
\]
This follows by pairing the summands at adjacent lengths and comparing the loss at \(N\) with its values at \(N-m+1,\ldots,N\). Taking \(m=\lfloor N/3^j\rfloor\) gives \(r_k(m)\le2^{-j}r_k(N)\). Consequently the pointwise ratio \(r_k(2N)/(2r_k(N))\) tends to one if and only if \(S_k(2N)/(4S_k(N))\) does. This equivalence holds along all positive integer lengths. [Summatory theorem](Erdos142Summatory.lean)

A fixed loss would also force signed probability distributions on triples in every sufficiently near-maximal set. The same distribution must satisfy a diffuse vertex-load bound and a uniform bound on the signed marginal discrepancy, and must give positive mass to defects of size one. [Inequalities and proof](Erdos142Deformation.md)

## What simple block constructions can retain

For a row width \(q\), an affine progression of residues \(v+iu\bmod q\) determines one site \(qi+(v+iu\bmod q)\) in each of \(J\) consecutive rows. At most \(2r_k(J)\) of those sites can lie in any \(k\)-term progression-free set. Split the residues into two semicircles and lift a modular midpoint equation in each semicircle to an integer one. The bound is uniform in the slope and intercept. For \(q>2J^2\), the quadratic choice \(qi+i^2\) instead gives an entire three-term progression-free track. [Track bounds and quadratic construction](Erdos142AffineRows.lean)

A three-term near-maximizer also cannot consist mostly of pairs at all the first 48 ternary spacings. If \(|A|\ge r_3(N)/2\), then for every \(q>0\) at least \(|A|/(2\cdot 3^{48})\) of its sites lack a partner at distance \(3^i q\) for some common \(0\le i<48\). Large translates of complete ternary digit cubes can be removed together at relative cost tending to zero. The pruning argument also allows the two branches to vary independently within the stated width bounds. [48-scale inequality](Erdos142DilatedCubes.lean) · [Pruning theorem](Erdos142CantorPruning.lean) · [Variable trees](Erdos142VariedTrees.lean) · [Details](Erdos142CantorOrder.md)

## Curvature across three lengths

Write $\ell_k(n)=\log(2r_k(n)/r_k(2n))$. The proposed all-length equivalent $r_k(n)\sim n\rho_k(n)$ holds if and only if, for every $\delta>0$, eventually $\ell_k(n)\le\ell_k(2n)+\delta$. In multiplicative form this asks whether $r_k(n)r_k(4n)\le(1+o(1))r_k(2n)^2$. The condition on three lengths remains open. [Equivalence](Erdos142ScaleCurvature.lean)

The product lower bound controls the total loss over every window of $J$ doublings by $\log 2+4\sqrt{J\log 2}$. When $\ell_k(2^i n)\le\ell_k(2^{i+1}n)+\delta$ for $0\le i<J$, summing gives
\[
 J\ell_k(n)\le \log 2+4\sqrt{J\log 2}+J^2\delta .
\]
Hence any fixed loss $\ell_k(n)\ge\varepsilon$ forces a drop of order $\varepsilon^3$ between consecutive losses within $O(\varepsilon^{-2})$ further doublings, for $0<\varepsilon\le1$. [Finite window inequality](Erdos142ScaleCurvature.lean)

For any fixed \(0\le c<1/(8\log 2)\), the same all-length equivalent follows from the weaker inequality
\[
 \ell_k(n)\le \ell_k(2n)+c\,\ell_k(n)^3+o(1).
\]
Conversely, the equivalent implies this inequality. Thus failure of the equivalent would force some fixed positive excess above the cubic decrease at infinitely many lengths, for each such \(c\). The additive error permits the loss to decrease at an arbitrary rate once it tends to zero. [Cubic curvature equivalence](Erdos142CubicCurvature.lean)

To prove sufficiency, choose \(b>2\sqrt{\log2}\) and \(d>c\) with \(2db^2<1\). If a doubling starts with loss at least \(\varepsilon>0\), compare the next losses with \(z_j=b/\sqrt{A+j}\). A sufficiently large \(A=A(\varepsilon,b,d)\) gives \(z_0\le\varepsilon\) and \(z_{j+1}\le z_j-dz_j^3\) for every \(j\). The function \(x-cx^3\) is increasing on the range of the losses. In any fixed window of \(J\) steps the error is eventually at most \((d-c)z_J^3\), so induction keeps its losses at least \(z_j\). Their sum is at least \(2b(\sqrt{A+J}-\sqrt A)\). For sufficiently large fixed \(J\) this exceeds the Behrend upper bound above. The hypothesis on curvature remains unproved for the unrestricted extremum.

For \(k\ge5\) the sum of the losses over \(J+1\) consecutive doublings is \(O_k(J^{1/m})\) for \(m=\lceil\log_2 k\rceil\), uniformly in the initial length. To transfer the interval lower bound to an arbitrary starting length \(n\), place a length-\(t\) cap in the low digit and a length-\(n\) cap in the high digit, using base \(2t-1\). Midpoint identities in these digits have no carry. The resulting product bound, applied with \(t=2^J\), gives
\[
 \sum_{i=0}^J\ell_k(2^in)\le\log 2-\log\bigl(r_k(2^J)/2^J\bigr).
\]
The Rankin lower bound on the right includes its logarithmic prefactor. [Product inequality and Rankin window bound](Erdos142RankinWindow.lean)

For any fixed \(C>0\) and \(k\ge5\), the proposed equivalent holds if and only if for each fixed real \(s\ge1\), every sufficiently large \(n\) satisfies
\[
 \ell_k(n)\ge s^{-1/2}\quad\Longrightarrow\quad
 \ell_k(2n)\ge(s+C)^{-1/2}.
\]
Indeed, an initial loss of fixed positive size would then propagate through any fixed number of doublings, with total loss growing at least as fast as \(\sqrt J\). This exceeds the uniform \(O_k(J^{1/3})\) estimate once the fixed window is long enough. Conversely the implication at each threshold follows once the doubling loss tends to zero. Establishing the implication for unrestricted interval maxima remains open. [Inverse-square criterion](Erdos142RankinWindow.lean)

## Convergence at one dilation

For fixed \(k\ge3\) and fixed real \(a>1\), suppose the numerical ratios
\(r_k(\lfloor an\rfloor)/r_k(n)\) converge to a finite real number \(b\).
Then \(b=a\) and \(r_k(n)\sim n\rho_k(n)\), where \(\rho_k(n)\) is the
periodic short-step density defined independently of the interval maxima.
The existence of such a limit, even for a single \(a>1\), remains open.
[Single-dilation theorem](Erdos142SingleDilation.lean) ·
[Original maximum](upstream/Erdos142GeneralBridge.lean)

Starting from \(n_0=n\), write \(n_{j+1}=\lfloor an_j\rfloor\). For fixed
\(j\), the size and length ratios along this sequence converge to \(b^j\)
and \(a^j\), respectively. Covering by length-\(n\) intervals gives
\(b^j\le\lceil a^j\rceil\), so \(b\le a\). If \(b<a\), choose \(s\) large
enough that \(q=\lceil b^s\rceil\) satisfies \(q+1<a^s\). The finite
Behrend digit construction gives \(j,m>0\) with \(2m\le(q+1)^j\) and
\(r_3(m)>q^j\). Placing a length-\(n\) cap in the high digit then gives
\(r_k(n_{sj})\ge r_3(m)r_k(n)\) for all large \(n\), contradicting
\(b^{sj}\le q^j\).

With \(b=a\), the cover of \([0,n_j)\) by length-\(2n\) intervals yields
\(a^j\le\lceil a^j/2\rceil\liminf_n r_k(2n)/r_k(n)\). Taking \(j\)
arbitrarily large proves doubling stabilization and hence the stated
equivalent. This argument accounts for every floor without any
distribution assumption on the fractional parts.

For \(k\ge5\), three separated blocks give \(84r_k(N)\le55r_k(2N)\) at every integer length. For \(k\ge6\), the stronger finite bound \(18r_k(N)\le11r_k(2N)\) applies. [Five-term doubling](Erdos142WideDilation.lean) · [Six-term doubling](Erdos142IndependentBands.lean)

## A uniform relative estimate when the progression length grows

For the periodic density \(\rho_k(D)\) with step cutoff \(D\), every \(k\ge3\) and \(N\ge1\) satisfy
\[
 0\le 1-\frac{N\rho_k(N)}{r_k(N)}\le\frac{4}{k+2}.
\]
In particular \(N\rho_k(N)\sim r_k(N)\) for every choice of positive \(N=N(k)\) as \(k\to\infty\). For a prime \(p\le k\), the upper bound improves to \(2/(p+1)\). Lift a cap in \([0,N)\) into \(p-1\) residue classes in \([0,pN)\). Repeat it with \(N\) empty sites between words. The periodic word has density at least \((p-1)r_k(N)/((p+1)N)\) and avoids all positive steps at most \(N\). Bertrand's postulate supplies \(p>k/2\). More generally, iterating the residue lift \(j\) times before padding gives \((p-1)^j r_k(N)\le(p^jN+D)\rho_k(D)\) for every cutoff \(D\). [Uniform bound and limit](Erdos142PrimeWindows.lean)

The uniform error has order at least \(1/k\). At \(N=1\), the periodic optimum has density \((k-1)/k\). A word with \(k-1\) consecutive ones and one zero attains this density, and every length-\(k\) window must miss a site. For fixed \(k\), the limit as \(N\to\infty\) remains open. [Cutoff-one identity](Erdos142PrimeWindows.lean)

## Overlapping binary digit restrictions

For every \(k\ge4\), \(h\ge0\), and \(N\ge0\), the Fibonacci numbers give the finite bound
\[
2r_k(2^hN)\ \ge\ F_{h+3}\,r_k(N).
\]
The factors at \(h=1,2,3,4\) are \(3/2,5/2,4,13/2\). To obtain these counts,
take binary words of length \(h+1\) with no two consecutive ones. There are
\(F_{h+3}\) such words, since each starts in its low positions with either a
zero or with a one followed by a zero. A progression whose step has 2-adic
valuation \(j<h\) visits each of the four patterns at positions \(j,j+1\) in
its first four terms. At least one term lies outside the selected mask,
and the same holds after translating the mask. Averaging its translate retains
the stated share of the independently maximal residue rows modulo \(2^h\).
For \(k\ge3\), a separate parity-dependent choice of digits gives
\(5r_k(N)\le2r_k(6N)\). [Binary and prime-power masks](Erdos142OverlappingDigits.lean) ·
[Sixfold dilation](Erdos142ParityDigits.lean)

## Quadrupling for four-term progressions and tripling for five-term progressions

For every \(k\ge4\) and \(N\ge0\), \(5r_k(4N)\ge13r_k(N)\).
At scale \(n\), place independent caps in the bands
\([0,6),[10,11),[12,14),[18,24)\), with each endpoint multiplied by \(n\).
Every four-term progression supported on their union stays in one band.
A second layout uses \([0,6),[10,14),[18,24)\).
Writing \(R_j=r_k(jn)\), these give \(R_{24}\ge2R_6+R_1+R_2\)
and \(R_{24}\ge2R_6+R_4\). Subadditivity gives
\(R_6\le R_4+R_2\) and \(R_6\le R_4+2R_1\).
Adding two copies of the first packing inequality and three of the second yields
\(5R_{24}\ge13R_6\).

For every \(k\ge5\) and \(N\ge0\), \(137r_k(3N)\ge300r_k(N)\).
Packing independent caps separated by \(36n\) or \(39n\)
gives \(R_{180}\ge2R_{72}\) and \(R_{180}\ge R_{117}+R_{24}\).
The five-residue construction gives \(R_{5j}\ge4R_j\). Combining these
with the three subadditive splits \(60=36+24\), \(75=72+3\) and
\(120=117+3\) gives \(137R_{180}\ge300R_{60}\).

To obtain the results at every integer length, let \(F(x)\) be the linear interpolation of \(r_k\) between consecutive integers. At a rational width \(n/q\),
\[
qF(n/q)=\sum_{b=0}^{q-1} r_k\!\left(\left\lfloor\frac{n+b}{q}\right\rfloor\right).
\]
Intersect an integer chart with each residue class modulo \(q\), then divide the spaced sites by \(q\). An arithmetic progression in a slice lifts to one in the chart. Summing the packing inequalities over the classes replaces the contribution of each width \(w\) by \(qF(w/q)\), because the starting coordinate permutes residues. Subadditivity transfers under the same operation. The prime row inequality, applied to every residue slice, gives \(F(px)\ge(p-1)F(x)\) for rational \(x\) and primes \(p\le k\). Evaluating the preceding two packing arguments on the denominator-six and denominator-sixty grids gives the displayed exact inequalities. The denominator-thirty grid likewise removes the remainder in the five-term doubling estimate. [Rational-grid transfer](Erdos142RationalGrid.lean) · [Finite proofs](Erdos142WideDilation.lean)

## Comparisons between progression lengths

For every prime \(p\le k\) and every \(N\),
\[
r_k(pN)\ge (p-1)r_k(N)+r_{\lfloor k/p\rfloor}(N).
\]
Fill all but one residue class with independently maximal \(k\)-free sets and the remaining class with a set free of progressions of length \(\lfloor k/p\rfloor\). Every positive-step progression either stays in its residue class or visits the last class at least \(\lfloor k/p\rfloor\) times. The quotient sites of these visits form a progression. Thus \(r_{\lfloor k/p\rfloor}(N)\sim r_k(N)\) would imply that \(r_k(pN)/r_k(N)\to p\). Convergence at this one dilation gives the periodic equivalent above.

The divisor structure yields a finite formula for composite \(m\le k\). For \(0\le b<m\), put \(s_b=\max\{t:t\mid m,\ (b+1)t\le m\}\). Then
\[
r_k(mN)\ge \sum_{b=0}^{m-1}r_{\lfloor k/s_b\rfloor}(N)
\ge \sum_{j=1}^m r_{\lfloor kj/m\rfloor}(N).
\]
For a step \(d\), put \(g=\gcd(d,m)\) and \(t=m/g\). Its orbit visits the representative \(b=a\bmod g\) at least \(\lfloor k/t\rfloor\) times. Since \(s_b\ge t\), the cap on row \(b\) forbids those sites. For \(m=p^h\), the counts of rows at successive lengths \(k,\lfloor k/p\rfloor,\ldots,\lfloor k/p^h\rfloor\) are \(p^h-p^{h-1},p^{h-1}-p^{h-2},\ldots,1\).

At arbitrarily small dilations, a persistent plateau forces a separation between adjacent progression lengths. For \(u>0\), append a \(k\)-free interval of width \(u\) to a \((k-1)\)-free interval of width \(N\), leaving \(u-1\) empty sites between them. A crossing progression has step at least \(u\), so it can contribute only its final site to the appended interval. Consequently, for \(N\le qu\),
\[
q\,r_k(N+2u-1) \ge q\,r_{k-1}(N)+r_k(N).
\]
With \(u=\lceil N/q\rceil\), lack of relative growth at this dilation therefore forces \(r_{k-1}(N)/r_k(N)\le 1-1/q+o(1)\) along the same sequence. The inequality constrains either outcome without establishing convergence at fixed \(k\). [Mixed-length packing and growth transfer](Erdos142MixedLengths.lean)
