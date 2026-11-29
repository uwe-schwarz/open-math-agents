# An all-length cyclic model for the logarithmic density deficit

Fix $k\ge3$. Write $R=r_k(N)$ for the maximum size of a set without a nonconstant $k$-term arithmetic progression in the first $N$ integers, and $L=\log(N/R)$. The limits below are for fixed $k$ and unrestricted $N\to\infty$.

## Formal statement

Let $E(N)$ be the shorter-word estimate from [LogDensity](Erdos142LogDensity.lean), for which $E(N)/L\to1$. Define $t=\lfloor\lfloor E(N)\rfloor^{1/12}\rfloor$, $m=t^{15}$, $b=\lfloor(N-1)^{1/m}\rfloor$, and $q=b^m+1$. For all sufficiently large $N$, there is a nonempty cyclic $k$-term-progression-free set $A\subseteq\mathbb Z/q\mathbb Z$ satisfying $bA=A$ and
$$
 q\le N,\qquad t(N-q)\le N,\qquad
 t\left|\log(q/|A|)-L\right|\le 4L .
$$
Also $t\to\infty$, $t^{12}\le2L\le16384t^{12}$, and multiplication by $b$ has order exactly $2m$. In particular $q/N\to1$, $L/m\to0$, $m^{2/3}/L\to0$, and the two logarithmic deficits have ratio tending to one. The genuine interval maxima at lengths $q$ and $N$ also have ratio tending to one. These results are proved in [NegacyclicProfile](Erdos142NegacyclicProfile.lean), with the order calculation in [NegacyclicApproximation](Erdos142NegacyclicApproximation.lean).

The packing proof starts with a cap on the half interval, uses a colored cover on the exponent group, and retains a portion that can be repeated through an entire multiplicative orbit. It pays an exponential factor in $m^{2/3}$. The resulting error in the logarithm can diverge as $N$ grows. A cardinality equivalent would require a logarithmic error tending to zero. [DyadicOrbit](Erdos142DyadicOrbit.lean)

## An output-sensitive algorithm for the logarithmic observable

The following ordinary mathematical argument analyzes an algorithm with no extremal-function input. The runtime and the adaptive stopping rule have not been formalized in Lean.

For a candidate $m$, compute $b=\lfloor(N-1)^{1/m}\rfloor$ and $q=b^m+1$. Partition the residues modulo $q$ into cycles of multiplication by $b$. Retain just the cycles of length $2m$. Compute $R_m$, the largest cardinality of a cyclic $k$-term-progression-free union of these cycles. Enumerate cycle subsets by increasing cardinality, checking progression-freeness by direct modular arithmetic. Stop once every subset of a given size fails. Downward closure makes this stopping rule exact.

Every proper cycle length divides $2m$. Its length is either $m$ or at most $2m/3$, because a proper divisor other than $m$ has quotient at least three. Multiplication by $b^m=-1$ fixes at most two points. For each $1\le j\le2m/3$, multiplication by $b^j$ fixes at most $b^j-1$ residues, since the kernel of multiplication by $b^j-1$ has size $\gcd(q,b^j-1)$. Hence at most $2+m q^{2/3}$ residues belong to proper cycles.

Start with the largest power of two $m_0$ such that $m_0^3\le\lfloor\log_2 N\rfloor^2$, and examine $m_0,m_0/2,\ldots,1$. For $m\le m_0$, the radix satisfies $b\ge\exp(\Omega((\log N)^{1/3}))$, so $q/N\to1$ uniformly. For all these $m$ above the fixed packing threshold, [DyadicOrbit](Erdos142DyadicOrbit.lean) supplies a cyclic cap of size at least $R\exp(-O(m^{2/3}))$ times a positive absolute constant. Indeed $N\le6\lfloor q/2\rfloor$ eventually and partitioning into six intervals gives $R\le6r_k(\lfloor q/2\rfloor)$. The Behrend lower bound $L=O(\sqrt{\log N})$ makes $2+m q^{2/3}$ smaller than half of this cap uniformly. Removing every proper cycle therefore gives
$$
 L-O(1)\le D_m:=\log(q/R_m)\le L+O(1+m^{2/3}).
$$
The lower inequality uses $R_m\le R$ and $q/N\to1$. All constants here are independent of $m,N$.

Stop at the first $m$ satisfying $\lfloor\log_2(q/R_m)\rfloor^5\ge m^4$, treating $R_m=0$ as a stopping condition. Small inputs for which no size succeeds can use exhaustive search. The displayed uniform comparison shows that for all large $N$ the algorithm reaches a stopping scale $m\asymp L^{5/4}$. In detail $m_0\gg L^{5/4}$ by the Behrend bound, and $D_m<m^{4/5}\log 2$ for all sufficiently large multiples of $L^{5/4}$. At a sufficiently small positive multiple of $L^{5/4}$, the lower inequality forces the test to succeed. Thus the whole search stays in the range where $R_m>0$. Returning $D_m$ gives the relative-error limit $D_m/L\to1$.

There are at most $q/(2m)$ full cycles and the largest admissible family uses $R_m/(2m)\le R/(2m)$ of them. The binomial bound $\binom ns\le(en/s)^s$, including the first unsuccessful layer, bounds the logarithm of the number of checks by $O((R/m)(1+L)+\log N)$. This uses the monotonicity of $u\log(en/u)$ for $0<u\le n$. Modular progression checks, cycle partitioning, and integer-root computations take polynomial time in $N$ at each node. There are $O(\log\log N)$ tested scales, all with $m\gg L^{5/4}$. The resulting total runtime is $2^{o(R)}$. Only the final logarithm requires real-number output; the stopping test uses integer comparisons of powers of two against $q/R_m$.

## Repeated witnesses at every dyadic order

There is an absolute integer $Q>0$ with the following property. For $v\ge16$, $m=2^v$, $b\ge8Q$, $q=b^m+1$ and $k\ge3$, some cyclic $k$-progression-free set $A$ satisfies $bA=A$ and
$$
 2m\, r_k(\lfloor q/2\rfloor)\le 2 Q^{\lfloor\sqrt{50mv}\rfloor}|A|.
$$
The proof uses $w=2^{1+\lfloor\log_2 v\rfloor}$ simultaneous witnesses for each unequal pair of exponents. In the exponent group modulo $m$, a distinguished set of entire fibers over residues modulo $n=m/w$ specifies at most $w(2(\lfloor\sqrt{n}\rfloor+1)+\log_2 w)$ digits. Distinct bottom residues use a colored pair cover modulo $n$. For two distinct exponents in the same bottom fiber, the lowest binary digit on which their vertical indices differ still differs after every common translation. One dedicated bottom residue reads each such digit. The second half of the full exponent group uses conjugate phases, since $b^m=-1$. [RepeatedPairs](Erdos142RepeatedPairs.lean)

Each inactive fiber needs just one digit outside a fixed finite union of forbidden arcs. With independent uniform choices from a fine circle grid, an individual digit misses those arcs with probability at least $1/2$. The chance that any of the at most $n$ inactive fibers fails is at most $n2^{-w}\le1/2$. The radix approximation carries the grid count to actual residues, and the colored witnesses exclude progressions mixing different copies of the source. In particular, $Q$ and the minimum allowed radix are independent of $m$. The resulting logarithmic error in $D_m$ is $O(1+\sqrt{m\log m})$ at every sufficiently large dyadic $m$ in the algorithm above. [RepeatedGuard](Erdos142RepeatedGuard.lean) [RepeatedPacking](Erdos142RepeatedPacking.lean)

This improves the precision available for a specified running time. For example, replace the algorithm's stopping test with $m\le d\lceil\log_2(d+2)\rceil$, where $d=\lfloor\log_2(q/R_m)\rfloor$. The uniform comparison $L-O(1)\le D_m\le L+O(1+\sqrt{m\log m})$ implies that the first successful dyadic scale is $m\asymp L\log L$. Indeed the test fails above a sufficiently large constant multiple of $L\log L$ because $(L+\sqrt{m\log m})\log(2+L+\sqrt{m\log m})=o(m)+O(L\log L)$ uniformly there. It succeeds below a sufficiently small constant multiple by the lower comparison. At that scale,
$$
 |D_m-L|=O(\sqrt L\log L),\qquad
 \log(\text{number of operations})=O(R/\log L+\log N+\log\log N).
$$
The argument uses the same full-cycle enumeration and proper-cycle estimate as above. The additive error still grows.

## Which correlations can the mask explain?

Let $G$ be a fixed set of representatives and $H$ the group of multiplicative rotations. Suppose the $hG$ are pairwise disjoint and every nonconstant progression in their union lies in a single $hG$. Over a prime field of size $p$, start with any fixed cyclic cap $S$ of density $\alpha$ and draw $u,t$ independently and uniformly from the field. For $u\ne0$ the set $B=\{x\in G:ux+t\in S\}$ packs to the invariant cap $HB$. Given any real test $|v|\le1$ on the output, set $w(x)=|H|^{-1}\sum_{h\in H}v(hx)$ on $G$. Then
$$
 |H|^{-1}\sum_{z\in HB}v(z)-\alpha\sum_{x\in G}w(x)
   =\sum_{x\in G}w(x)(1_S(ux+t)-\alpha).
$$
The mean is zero including all slopes. For $x\ne y$, the map $(u,t)\mapsto(ux+t,uy+t)$ is bijective on $\mathbb F_p^2$, so the variance is exactly $\alpha(1-\alpha)\sum_{x\in G}w(x)^2$. For any $J$ predetermined tests, including $v=1$, there is one nonzero slope for which all deviations are less than $\varepsilon\alpha |G|$ as soon as $J<(1-1/p)\varepsilon^2\alpha |G|$. This follows by summing their squared errors and excluding the event $u=0$. Thus the normalized profile of an actual near-expected-size extraction can agree with the profile of the guard for many specified statistics at once. The tests must be fixed before the affine parameters are drawn. Choosing a test after seeing the output changes this quantifier. [AffineComparison](Erdos142AffineComparison.lean)

In a composite cyclic group, there is an exact additional term indexed by the additive conductors of the source. Write $\widehat f(\xi)=q^{-1}\sum_x f(x)e^{-2\pi i\xi x/q}$ for $f=1_S-\alpha$. Extend $w$ by zero outside $G$, put $\gamma=|G|/q$, and let $u$ be a uniform unit, $t$ a uniform residue. Translation orthogonality and the fact that units act transitively on characters of each fixed conductor give
$$
 \mathbb E_{u,t}\left|q^{-1}\sum_x w(x)f(ux+t)\right|^2
 =
 \sum_{d\mid q,\ d>1}
 \frac{\sum_{\operatorname{ord}(\xi)=d}|\widehat f(\xi)|^2}{\varphi(d)}
 \sum_{\operatorname{ord}(\xi)=d}|\widehat w(\xi)|^2 .
$$
Indeed characters of conductor $d$ have frequency $(q/d)c$ with $c$ coprime to $d$, and reduction of units from $q$ to $d$ is surjective by the Chinese remainder theorem. Parseval bounds the contributions from $\varphi(d)\ge T$ by $\alpha\gamma/T$. On the complementary conductors, $|\widehat w(\xi)|\le\gamma$ bounds their total contribution by $\gamma^2\sum_{1<\operatorname{ord}(\xi),\,\varphi(\operatorname{ord}(\xi))<T}|\widehat f(\xi)|^2$. Consequently any test with mean square at least $\varepsilon^2\alpha^2\gamma^2$ requires at least $\varepsilon^2\alpha^2/2$ of source Fourier energy on these latter conductors if $T=2/(\varepsilon^2\alpha\gamma)$. They all satisfy $d<2T^2$ by $\varphi(d)\ge\sqrt{d/2}$, obtained by multiplication of the prime-power formulas. The energy conclusion locates a genuine source obstruction; it allows contributions from many divisors. It does not give a density increment on a single residue class of comparable size. This composite-group calculation and the revised runtime above are ordinary mathematical arguments.

Sampling the two affine parameters uniformly over *all* residues leads to a stronger conclusion about individual residue classes. For $g\mid q$ let $V_g$ denote the variance of the $g$ class densities of $S$ modulo $g$. Fix $x,y$ and put $g=\gcd(q,x-y)$. For uniform independent $u,t$ modulo $q$, $(ux+t,uy+t)$ is uniform on ordered pairs congruent modulo $g$. Indeed $u(y-x)$ is uniform on the multiples of $g$, and the first point is independently uniform. Thus
$$
 \operatorname{Cov}(1_S(ux+t),1_S(uy+t))=V_g\ge0.
$$
It follows that the variance of the total count in $G$ dominates that of every real test supported on $G$ and bounded in absolute value by one. The same conclusion for complex tests follows by taking the real part of the products of conjugate weights in the variance formula. [AffineGuardMoments](Erdos142AffineGuardMoments.lean)

Suppose one such test has variance greater than $\varepsilon^2\alpha^2|G|^2$. For each fixed $x\in G$, there are at most $\sum_{g\mid q,\,g>D}q/g\le q\tau(q)/D$ possible $y$ whose difference with $x$ has gcd greater than $D$, where $\tau(q)$ counts divisors. Each pair contributes at most $\alpha$ since each class density lies in $[0,1]$ and their mean is $\alpha$. With $D=2\tau(q)/(\varepsilon^2\alpha\gamma)$ those pairs contribute at most half the assumed variance. Some remaining pair has $V_g>\varepsilon^2\alpha^2/2$; $g=1$ has variance zero. Since $V_g+\alpha^2$ is at most the maximum class density times $\alpha$, a single residue class modulo some $1<g\le D$ has density greater than $(1+\varepsilon^2/2)\alpha$. When restricting the experiment to invertible slopes, an event certain under that restriction has probability at least $\varphi(q)/q$ over all slopes. The corresponding factor must be included when using failure of every invertible extraction to infer high variance. The finite-ring covariance, domination, and density-increment inequalities are formal; the divisor count uses the elementary gcd calculation above. [AffineGuardMoments](Erdos142AffineGuardMoments.lean)

The denominator bound improves when the radix can be chosen in a short interval. Let $m$ be dyadic, $X=(N-1)^{1/m}$, and suppose $m\le (\log N)^{2/3}$. For each sufficiently large $N$, some even $b\in[X-X^{3/4},X]$ has
$$
 \log\tau(b^m+1)=O(m+\log\log N),\qquad (b^m+1)/N=1-o(1),
$$
uniformly over these $m$. Here is the averaging argument. Write $Y=X^{1/3}$, let $q=b^m+1$, and sample the even radices in this interval uniformly. For each prime $p$, write $v=v_p(q)$ and $a_p=\lfloor\log Y/\log p\rfloor$. The elementary inequality
$$
 \log(v+1)\le\min(v,a_p)+v\log p/\log Y
$$
holds also for $a_p=0$. For $v>a_p$, use $\log(a_p+1)\le a_p$ and $\log((v+1)/(a_p+1))\le v/(a_p+1)$. The sum of the second terms is $O(m)$. Since $b$ is even, every prime divisor $p$ is odd, $b$ has order $2m$ modulo $p$, and $p\equiv1\pmod{2m}$. The polynomial $b^m+1$ has at most $m$ roots modulo $p^j$ for each such $p$: each root modulo $p$ lifts uniquely since the derivative is nonzero there. The expected first terms are therefore bounded by
$$
 m\sum_{p\le Y,\ p\equiv1\bmod 2m}\frac1{p-1}+O(mY/X^{3/4}).
$$
For $p\le(2m)^2$, direct comparison with all members of that residue class bounds the sum after multiplication by $m$ by $O(1+\log m)$. Above $(2m)^2$, the Brun–Titchmarsh inequality $\pi(t;2m,1)\le 2t/(m\log(t/(2m)))$ and partial summation give $O(1+\log\log Y)$. These bounds establish the claimed mean and hence give at least one usable radix. Also $(1-X^{-1/4})^m\to1$ throughout the stated range. This number-theoretic step is an ordinary mathematical derivation. [Montgomery and Vaughan, The large sieve, Theorem 2](https://doi.org/10.1112/S0025579300004708)

In this family the proportion of nonunits is at most $\sum_{p\mid q}1/p\le (1+\log(1+\log_2 q))/(2m)$: the $j$-th distinct prime divisor is at least $2mj+1$. For $k=3$ the proven bounds put $\log\log N=o(L)$ and $L=O(\sqrt{\log N})$. One may select dyadic $m\asymp L$, retaining a unit probability tending to one. The repeated-witness guard then has $\log(1/\gamma)=O(\sqrt{L\log L})$. For a fixed number of bounded tests at a fixed relative tolerance, failure for every unit slope yields a density increment in one actual source class with $g\le\exp(O(L))$. For a cap in the lower half-interval there is no wrap when this class is rescaled to an interval of length at most $\lceil q/(2g)\rceil$. Its density in that shorter interval increases by the same relative factor, up to the rounding error. This dichotomy allows a successful affine extraction as its other outcome; successful extraction controls only the specified tests.
