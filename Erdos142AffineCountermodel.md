# An affine-invariant progression-free countermodel with a numerical product law

There is a single family $\mathcal A$ of finite three-term-progression-free
subsets of $\mathbb Z$, closed under taking subsets and under applying or
undoing injective integer affine maps, whose extremum $R(N)$ on $[0,N)$ has
all of the following properties.

- $R(N)=N\exp[-(\log N)^{1/2+o(1)}]$.
- For every pair of positive integers $m,n$ with $2mn$ sufficiently large,
  $R(2mn)\ge R(m)R(n)$. The threshold is absolute, independently of the
  smaller argument.
- Along an infinite sequence of dyadic $N$, the ratio $R(2N)/(2R(N))$
  tends to a fixed constant less than one.

This product inequality compares the numerical extrema. The proof does not
show that the padded digit product of two prescribed members is a member.
The family has additional forbidden configurations, so these are statements
about $\mathcal A$ rather than a disproof of regular variation for $r_3$.

## The target profile

Let $H$ be the polygonal interpolation of $H(j)=\lceil j^{1/3}\rceil$ at
nonnegative integers. Its slopes are zero or one and it is subadditive.
For the latter assertion the integer inequality follows from subadditivity
of the cube root and of rounding up. Round two nonnegative reals to neighboring
integers with their original means, using disjoint round-up events if their
probabilities sum to at most one, or disjoint round-down events otherwise.
Their sum then rounds to one of the two neighboring integers of the original
sum with the correct mean. Taking expectations proves the interpolated
inequality.

For a sufficiently large fixed $a$ put
\[
 G(t)=\sqrt{a+t}\log(a+t)-\sqrt a\log a,\qquad
 D(t)=G(t)+sH(t),
\]
where $0<s<(\log 2)/10$. The derivative of $G$ is $(\log(a+t)+2)/(2\sqrt{a+t})$;
its second derivative is $-\log(a+t)/(4(a+t)^{3/2})$. Choose $a$ so large
that $G'(0)<(\log2)/10$. Concavity, monotonicity, and $G(0)=0$ give
subadditivity. The increasing function $D$ is subadditive and has Lipschitz
constant below $(\log2)/5$.

For $x\ge1$ set $F(x)=C x\exp[-D(\log_2x)]$, where $C=\exp D(1)$. The
function $F$ is increasing, $F(x)/x$ is nonincreasing, and $F(2)=2$. Moreover
\[
 F(2xy)\ge 2\exp[-2D(1)]F(x)F(y)=(1+\kappa)F(x)F(y)
\]
for an absolute $\kappa>0$. At every integer $j$ where $H(j+1)-H(j)=1$,
the density ratio from $2^j$ to $2^{j+1}$ tends to $e^{-s}$, since $G'(j)\to0$.

## Realizing the profile by genuine progression-free sets

Let $\mathcal A$ consist of all finite three-term-progression-free sets
satisfying $|A\cap P|\le F(L)$ for every arithmetic progression $P$ with
$L\ge1$ sites and nonzero integer step. This condition is hereditary and
invariant under translation and reflection. To dilate a member, intersect a
test progression with its image lattice and pull back: the preimage sites are
a progression of length at most $L$. Conversely the image of a test progression
under an injective integer affine map is a progression of exactly the same
length. These observations also prove invariance under affine restrictions.

By definition $R(N)\le F(N)$. We prove $R(N)\ge(1-o(1))F(N)$.
Write $M=\lceil(\log N)^2\rceil$ and choose a prime $N<p<2N$ for large $N$.
There is a set $W\subset\mathbb Z/p\mathbb Z$ of density
\[
 \delta\ge\exp[-C_0\sqrt{\log N\,\log\log N}]
\]
meeting every cyclic progression of nonzero step and length $M$ at most twice.
To construct it, use a common squared-norm level among $d$-digit words with
base $q$, each digit in $[0,\lfloor(q-1)/M\rfloor]$. Pack into
$[0,\lfloor p/(2M)\rfloor)$, taking $d=\lfloor\sqrt{\log(p/(2M))/\log(2M)}\rfloor$
and $q=\lfloor\lfloor p/(2M)\rfloor^{1/d}\rfloor$.
For $u,v>0$ with $u+v<M$, an equation $ux+vz=(u+v)y$ modulo $p$
holds in the integers because each side is less than $p$. Both sides are
carry-free; strict convexity on the common sphere forces $x=y=z$.
Three locations in a progression of length $M$ would give just such an
equation. The number of allowed digit words is at least $(q/M)^d$, and there
are at most $1+dq^2$ squared-norm levels. These choices and the initial
factor $2M$ give the claimed density. In particular the reservoir is
three-term-progression-free in the cyclic group.

Randomly replace $W$ by $aW+b$ for independent uniform $a\ne0,b$ modulo $p$.
For any fixed set of $h$ distinct sites the expected intersection is $h\delta$
and the variance is at most $h\delta$: the affine group is doubly transitive
and the two distinct membership indicators have nonpositive covariance.

There is a realization of $W$ that has density $(1+O(1/\log N))\delta$
on every ordinary progression in $[0,N)$ of length at least $N^{9/10}$,
with both an upper and a lower bound. For each possible positive step
$d\le 2N^{1/10}$, partition each residue chain in the interval into full blocks
of length $h=\lfloor N^{4/5}\rfloor$ and a possible terminal remainder.
There are $O(N^{3/10})$ full blocks over all these steps. By Chebyshev,
the probability that one block deviates by $h\delta/\log N$ is at most
$(\log N)^2/(h\delta)=N^{-4/5+o(1)}$. The union bound handles all full blocks.
Any long test progression has at most two partial blocks costing $O(h)$
sites, which is $o(\delta N^{9/10}/\log N)$. This also handles the full
ambient interval.

Fix such a scrambled reservoir. Write $\alpha=F(N)/N$ and independently
retain each of its sites in $[0,N)$ with probability
$\pi=(1-(\log N)^{-1/3})\alpha/\delta$. For large $N$ this lies in
$(0,1)$ since $D(\log_2N)\sim\sqrt{\log_2 N}\log\log_2 N$.
The number retained is $(1-o(1))F(N)$ with probability $1-o(1)$ by binomial
concentration. The following bounds on the progression counts hold
simultaneously with probability $1-o(1)$.

- For $2\le L\le M$ the entire reservoir already gives at most two sites,
  and $F(L)\ge2$. The one-site condition is automatic. Test progressions
  within $[0,N)$ of length at least two have step nonzero modulo $p$.
- For $M<L<N^{9/10}$ a test progression has expected count at most $\pi L$.
  Uniformly over this range $F(L)/(\pi L)\to\infty$: evaluating the
  monotone density at $N^{9/10}$ gives a logarithmic gain
  $G(\log_2 N)-G((9/10)\log_2N)\gg\sqrt{\log N}\log\log N$, which dominates
  $\log(1/\delta)$. The monotone staircase $H$ can only increase this gain.
  A binomial upper-tail bound gives failure probability at most
  $\exp[-cF(L)]$, and $F(M)=(\log N)^{2-o(1)}\gg\log N$.
- For $L\ge N^{9/10}$ the scrambled count bound makes the expected retained
  count at most $(1-\tfrac12(\log N)^{-1/3})\alpha L$ for large $N$,
  while $F(L)\ge\alpha L$. The binomial upper-tail probability is at most
  $\exp[-c(\log N)^{-2/3}\alpha L]$, uniformly smaller than $N^{-4}$.

There are $O(N^3)$ progressions contained in the ambient interval. A test
progression extending beyond it meets it in a shorter progression, to which
the increasing cap applies. This proves $R(N)\sim F(N)$.

The uniform numerical product inequality now follows for all sufficiently
large $2mn$ from $R(2mn)\ge F(2mn)/(1+\kappa)$, the profile's strict
product margin, and the upper caps at $m,n$. The proof leaves at most finitely
many exceptional pairs for this inequality; it proves the doubling dips
for infinitely many lengths. A derivation of smooth doubling solely from
large-scale numerical product comparisons and hereditary affine independence
would apply to this same family and therefore cannot suffice.

There is even an **unpadded numerical product inequality** for factors at least
three: $R(mn)\ge R(m)R(n)$ for every sufficiently large $mn$ with $m,n\ge3$.
Indeed, if $u=\log_2 m\le v=\log_2 n$, concavity gives
$G(u)+G(v)-G(u+v)\ge2G(u)-G(2u)\to\infty$ as $u\to\infty$. Subadditivity of
$H$ then gives $F(mn)/(F(m)F(n))\to\infty$ uniformly as the smaller factor
tends to infinity. This handles all pairs above one fixed minimum-factor
threshold. For each remaining fixed $m\ge3$, the jumps of $H$ grow arbitrarily
far apart, so $H(t+\log_2m)-H(t)\le1$ eventually. Together with $G'(t)\to0$
this gives $\liminf_n R(mn)/R(n)\ge m e^{-s}>4m/5$. Every progression-free
subset of $[0,m)$ has size at most $4m/5$ for $m\ge3$, by splitting into
consecutive triples and at most two residual sites. This handles the finitely
many smaller choices uniformly. The factor two must be excluded from the
unpadded variant because $R(2)=2$ and its unpadded law is exactly the doubling
equality violated along the exhibited subsequence.


The family also permits the **actual gluing operation** for two disjoint
intervals of respective widths $m,n$ separated by at least $\max(m,n)$
empty integer sites. Take arbitrary members in those intervals. A three-term
progression crossing the gap would have step too large to visit either
interval twice. To check the additional caps, consider a test progression
of length $L$ meeting both intervals, and let $a,b$ count the available
sites of the test progression in the two intervals. Writing $t=\max(a,b)$,
the gap skips at least $t-1$ of its sites: the step times $t-1$ is smaller
than the width of the corresponding interval. Hence $L\ge a+b+t-1$.
For $t=1$ the cap permits both sites. Otherwise set $x=\min(a,b)/t$ and
$\beta=4/5$. The Lipschitz bound on $D$ gives $F(a)/F(L)\le(a/L)^\beta$.
As $t\ge2$,
\[
 \frac{F(a)+F(b)}{F(L)}
 \le\frac{1+x^\beta}{(3/2+x)^\beta}
 \le\frac{2}{(5/2)^\beta}<1.
\]
The middle expression is increasing for $0<x\le1$, since its derivative
has the sign of $(3/2)x^{\beta-1}-1$. Each test therefore satisfies its cap.
This closes the family under gluing at this gap for arbitrary prescribed
members. Allowing an adjacent near-extremal pair requires more information.

## Independent interval layouts with a growing number of bands

Fix \(k\ge3\). Consider pairwise disjoint integer intervals in \([0,N)\) of positive widths \(w_1,\ldots,w_m\), in their spatial order, with \(m\ge2\). Assume every \(k\)-term progression supported on their union stays in a single interval. Write \(g_i\) for the number of unoccupied sites between intervals \(i\) and \(i+1\). If \(w_i>(k-2)(g_i+1)\), the first site of interval \(i+1\) and its \(k-1\) predecessors at spacing \(g_i+1\) would form a crossing progression. Reflection gives the same restriction on \(w_{i+1}\). Summing the inequalities on adjacent pairs gives
\[
 \sum_i w_i\le \frac{2(k-2)}{2k-3}\,(N+m).
\]
For two equal intervals with gaps near this size, testing a progression with one site in the second interval and all its other sites in the first gives exactly the displayed restriction on that gap.

Choose the staircase height \(s>0\) in the profile above small enough that \(e^s\,2(k-2)/(2k-3)<1\). There is \(c_k>0\) such that for all sufficiently large \(N\) this profile satisfies
\[
 \sum_i F(w_i)\le F(N)
 \quad\text{whenever}\quad
 m\le \exp\!\left(c_k\frac{\sqrt{\log N}}{\log\log N}\right).
\]
In particular positions, widths and the number of intervals can all depend on \(N\). To prove the claim, put \(t=\log_2 N\), \(A=c_k\sqrt{\log N}/\log\log N\), and \(w_*=N\exp(-2A)\). For \(w\ge w_*\), the derivative bound for \(G\) gives
\(G(t)-G(\log_2 w)=O(c_k)\). Successive rising segments of \(H\) near \(t\) are separated by order \(t^{2/3}\), whereas \(A=o(t^{2/3})\). Thus \(F(w)/F(N)\le e^{s+O(c_k)}w/N\), uniformly over these widths. For smaller widths, monotonicity gives \(F(w)/F(N)\le e^{s+O(c_k)-2A}\); their total contribution is \(O(e^{-A})\). Apply the occupied-length bound and choose \(c_k\) small. This gives a positive margin uniform in the layout. Hence the same inequalities hold for the numerical extremum \(R\) of the hereditary affine-invariant family above, since \(R(w)\le F(w)\) for every \(w\) and \(R(N)\sim F(N)\). That family still has exceptional dyadic drops. The argument constrains deductions using numerical independent-band inequalities. Charts tying pieces of the same source extremizer can use information beyond these inequalities.

The arithmetic restriction controls the whole width distribution. If \(\widehat r_k\) denotes the linear interpolation of the integer maximum, every positive integer stride \(q\) satisfies
\[
 \sum_i\min(w_i,q)\le q\,\widehat r_k(N/q).
\]
In fact slice each band on every residue class modulo \(q\). The total of the progression-free maxima of the slices of a width-\(w_i\) band is at least \(\min(w_i,q)\), since each nonempty slice admits a single site. Independent packing of the sliced intervals gives the claimed bound. In particular, bands between \(q/2\) and \(q\) occupy total length at most \(q\,\widehat r_k(N/q)\). [Verified width distribution bound](Erdos142RationalGrid.lean)

For three-term progressions this strengthens the numerical obstruction to \(m\le e^{cV}\), where \(V=t^{3/5}/(\log t)^{7/5}\) and \(t=\log N\). To see this, group widths into dyadic layers \(w\in(q/2,q]\) and write \(v=\log(N/q)\). For \(v\) between a small positive multiple of \(\sqrt t/\log t\) and \(2cV\), the sixth-root Roth bound and the width distribution estimate give total layer width at most \(O(N\exp[-b(v/\log v)^{1/6}])\). This also holds for the interpolation between consecutive integer coarse lengths, by monotonicity and rounding up. On the same layer \(F(w)/F(N)\le (w/N)\exp[s+O((v+1)\log t/\sqrt t)]\). The interval of logarithms still meets at most one staircase rise because \(V=o(t^{2/3})\). With \(c\) small, the term in the \(O\)-bound is at most \((b/2)(v/\log v)^{1/6}\). Summing over the dyadic layers gives \(o(1)\). Widths below \(N\exp(-2cV)\) contribute at most \(e^{-cV+o(V)}\) in total. The larger widths satisfy the occupied-length estimate used above. This last deduction uses the verified finite cap upper bound and a paper estimate of its asymptotic rates. [Sixth-root Roth bound](Erdos142KMResultSix.lean)

Taking \(q=\lceil N/M\rceil\) for \(1\le M\le N\) shows that the total width of components with \(w_i\le N/M\), divided by \(N\), is at most \(2r_k(M)/M\). More generally, the verified theorem gives \(\sum_i\min(w_i,(k-1)q)\le q\,\widehat r_k(N/q)\): a slice of at most \(k-1\) sites can be used in full. Consequently the component sizes have uniformly bounded logarithmic moments,
\[
 \sum_i\frac{w_i}{N}\left(\log\frac{N}{w_i}\right)^a\le C_{k,a}
 \qquad(a>0).
\]
Indeed the dyadic tail bound reduces this claim to convergence of \(\sum_{j\ge1}(1+j)^{a-1}r_k(2^j)/2^j\). The family 159 estimate decays faster than every inverse power of \(j\). This implication uses its all-length quantitative bound. [All-length bound and verification status](Erdos142Family159.md)

There is also a consequence for extremal cardinality within the bands. A layer with widths in \((q/2,q]\) has at most \(2\widehat r_k(N/q)\) components. If the layout carries total extremal weight \(\sum_i r_k(w_i)\ge c\,r_k(N)\), at least one occupied dyadic layer therefore satisfies
\[
 2r_k(q)\,r_k(\lceil N/q\rceil)\ge \frac{c\,r_k(N)}{1+\lceil\log_2 N\rceil}.
\]
Here an extra terminal dyadic value up to \(2N\) is harmless. If every component width tends to infinity and the largest width is \(o(N)\), then both \(q\) and \(N/q\) tend to infinity. In particular, under an ansatz \(\log(N/r_k(N))\sim C(\log N)^\beta\) with \(C>0\), \(0<\beta<1\), no layout confined to widths \([N^\delta,N^{1-\delta}]\) can carry a fixed positive share of \(r_k(N)\), for fixed \(0<\delta<1/2\). On those layers the normalized logarithmic penalty \(\theta^\beta+(1-\theta)^\beta-1\), \(\theta=\log q/\log N\), has a positive lower bound. Its contribution times \(C(\log N)^\beta\) dominates the logarithm of the number of layers.
