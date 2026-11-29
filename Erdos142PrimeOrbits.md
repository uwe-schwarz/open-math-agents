# Multiplicative symmetry and the interval maximum

Let $r_k(N)$ be the largest size of a $k$-term progression-free subset of $[0,N)$, with $k\ge3$. For a prime $p$, write
\[
 L=\log(p/r_k(\lfloor p/2\rfloor)).
\]
The factor of two in the interval length permits embedding a largest integer set into the cyclic group without adding progressions. Subadditivity gives $r_k(p)\le3r_k(\lfloor p/2\rfloor)$.

## Finite comparison in a prime field

There are absolute positive integers $M,C,D,H$ with the following property. If $h\ge H$ is prime, $g\in\mathbb F_p$ has multiplicative order $h$, and $p>(Dh^2)^h$, there is a cyclic $k$-term-progression-free set $A$ with $gA=A$ and
\[
 h\,r_k(\lfloor p/2\rfloor)\le M^s |A|,\qquad s^3\le Ch^2 .
\]
The constants and the field condition are uniform in $k$. [Finite transfer](Erdos142PrimePacking.lean)

To build the set, use a colored subset of $\mathbb Z/h\mathbb Z$ in which a joint translate of any three exponents is occupied and two specified unequal exponents have different colors. The cover uses $O(h^{2/3})$ sites. Assign the colors distinct points on the circle such that $u_i u_l=u_j^2$ forces all three colors equal. For each selected exponent $a$, bin the values $g^a x\bmod p$ of the interval extremizer. One joint bin retains at least $M^{-s}$ of its points. A single translation brings these points close to all the prescribed phases. If points in three rotated copies satisfy a midpoint equation, the colored cover and the fixed gap between the phases force the three rotation labels to agree. Disjointness and progression-freeness then follow from the original cap. [Colored cover](Erdos142ColoredOrbitCover.lean) · [Packing and phase separation](Erdos142ColoredPacking.lean) · [Simultaneous phase approximation](Erdos142OrbitApproximation.lean)

An improved comparison uses two colors. For $h\ge64$ prime and an absolute $D$, assume $p>(Dh^4)^h$. There is an exactly invariant cyclic cap satisfying
\[
 h\,r_k(\lfloor p/2\rfloor)\le 2(Dh^3)^d |A|,\qquad d^2\le16h.
\]
Its logarithmic loss is $O(\sqrt h\log h)$. A short interval of exponents and a set of multiples of its length supply a colored pair cover. In every mixed triple, one endpoint label differs from the middle label. Rotate those two indices into sites with different colors. Their phases determine the phase at the other endpoint, up to three times the arc width. If that endpoint is active, its prescribed color contradicts the relation. Otherwise its phase avoids the finite list of possible quotients. Weighted character orthogonality proves that enough translates meet all the restrictions. The same argument gives a composite version using base digits. [Pair cover](Erdos142ColoredPairCover.lean) · [Finite prime-field estimate](Erdos142PrimePairGuard.lean) · [Composite estimate](Erdos142NegacyclicGuard.lean)

## What a fixed choice of affine charts can retain

Let \(A\subset\mathbb F_p\) be the sites allowed by a proposed construction. At each site \(x\), choose one of \(h\) affine maps and read the corresponding input point \(s_i^{-1}x+t_i\). Suppose no nonconstant three-term progression lies among the inverse slopes \(s_i\). This holds for the powers of an element of order \(h\) when \(p>4^{\varphi(h)}\). Write \(b\) for the largest number of allowed sites assigned the same inverse slope.

If the construction takes every cyclic \(k\)-progression-free input to a \(k\)-progression-free output, then, for \(3\le k\le p\) and \(m\le p\),
\[
 mp|A|\le p^2r_k(m)+m^2\bigl(b|A|+h^3 k^3p\bigr).
\]
In particular \(|A|/p\to0\) at fixed \(k\) if \(b=o(p)\) and \(h^3=o(p)\). First fix \(m\) with \(r_k(m)/m\) small, then send \(p\) to infinity. The bound allows arbitrary cuts between charts. A progression can be read in a different order in the input. [Universal charts and root-of-unity specialization](Erdos142ChartShapes.lean)

Two facts give the estimate. Sampling the \(m\) sites of a random affine line makes each pair of distinct positions uniform on \(\mathbb F_p^2\). Discard the indices whose ordered pair with another index could start a progression. The surviving set has at most \(r_k(m)\) elements. For a fixed mixed chart triple, the map taking \(x,y,2y-x\) to the differences of their three readings is an affine bijection onto \(\mathbb F_p^2\). Its determinant is nonzero because \(s_i+s_l\ne2s_j\) when the first two inverse slopes differ. If an output progression must pull back to a \(k\)-term progression, the differences of its first three readings lie on at most \(k^3\) lines. [Short-interval sampling](Erdos142GuardDensity.lean) · [Difference map](Erdos142ChartShapes.lean)

For three terms, even a single source \(S\) imposes a restriction if the construction has to work for all its invertible affine placements. Let \(s=|S|\), \(\alpha=s/p\), and let \(L\) consist of ratios \(\lambda\) for which no distinct \(a,b\in S\) have \(a+(b-a)\lambda\in S\). Then
\[
 |L|\alpha^2s(s-1)\le ps,\qquad
 mp|A|\le p^2r_3(m)+m^2\bigl(b|A|+h^3p(1+|L|)\bigr).
\]
For a source with \(s=p^{1-o(1)}\), the template density again tends to zero if \(h=p^{o(1)}\) and \(b=o(p)\). To see the first inequality, condition an affine map \(x\mapsto ux+v\) on sending \(0,1\) to distinct points of \(S\). The centered evaluations at distinct \(x\) are orthogonal when all \(u,v\) are sampled. Bessel's inequality bounds the total squared change in the counts at the other positions. Any readout ratio outside \(L\) can be sent into \(S\) by an invertible affine map. [Affine shape variance](Erdos142ShapeSpectrum.lean) · [Single-source theorem](Erdos142AffineTemplates.lean)

## Moving a source using centers in one progression

Let \(S\subset\mathbb F_p\) be nonempty. Take a finite set \(G\) of multipliers different from zero and one. For \(1\le R\le p\) and any integer \(m\) satisfying
\[
 m^2 R\ge 8|G|\,|S|\,p,
\]
there is one arithmetic progression \(C\) of length \(R\) such that the following holds for every \(g\in G\). There is a permutation \(\sigma_g\) of \(S\) for which at most \(m\) sites fail
\[
 \sigma_g(x)=gx+(1-g)c_x,\qquad c_x\in C.
\]
Each site can use its own center in the common progression. Count the allowed partners on both sides of the bipartite graph. Taking a random affine image of an interval controls the total squared error of all these degrees at once. Hall's theorem, with \(m\) additional right vertices, gives the permutation. The estimate applies at full source cardinality and allows any preassigned multipliers. Additional constraints on how the permutations interact would be needed to deduce an asymptotic formula for \(r_k(N)\). [Simultaneous permutations](Erdos142ProgressionCenters.lean) · [Matching from degree errors](Erdos142BipartiteTransport.lean)

## Prime fields with small Fourier bias

For each $j\ge0$, take $p_j$ to be the least prime factor of $2^{2^{j+2}}+1$. These primes tend to infinity, and every power of two up to $\lfloor\log_2 p_j\rfloor$ divides $p_j-1$. For each fixed $k\ge3$ and every sufficiently large $j$, the following properties hold simultaneously for a single nonempty cyclic cap $A\subseteq\mathbb F_{p_j}$. Put $p=p_j$ and $t=2^{\lfloor\log_{4096}\lfloor L\rfloor\rfloor}$, so $t^{12}\le L<(2t)^{12}$.

- $A$ is exactly invariant under an element of order $2t^{15}$.
- $t\,|\log(p/|A|)-L|\le L$.
- For every nonzero $\xi\in\mathbb F_p$, the normalized Fourier coefficient satisfies $t^3|\widehat{\mu_A}(\xi)|^2\le16384$, where $\mu_A$ is uniform on $A$.

The lower construction of Behrend bounds $L\le\log3+4\sqrt{\log p}$, leaving room for the required order. The finite dyadic transfer uses $O(t^{10})$ sensors. Cyclotomic independence and Chang's inequality bound the energy at $t^{15}$ frequencies in an orbit. Exact symmetry makes their Fourier coefficients equal. As $t\to\infty$, the Fourier bias vanishes uniformly and the relative error in logarithmic density tends to zero. [Prime sequence](Erdos142FermatFields.lean) · [Parameter estimates](Erdos142OrbitProfile.lean) · [Simultaneous theorem](Erdos142FlatProfile.lean) · [Spectral estimates](Erdos142OrbitSpectrum.lean)

## Comparisons at every interval length

For any prescribed positive integer budget $b(N)\to\infty$, an independent rule selects a prime $q\in(2N,4N]$ and an order $h\mid q-1$ tending to infinity. Let $E_k(N)$ be the largest cyclic cap obtained as the inverse image of a subset of the $h$-th powers under $x\mapsto x^h$. For all sufficiently large $N$,
\[
 h r_k(N)\le b(N)E_k(N),\qquad E_k(N)\le4r_k(N).
\]
The representation uses at most $4N/h+1$ binary choices. The prime and order selection use only finite integer searches and the specified budget. The proof of eventual availability uses the prime number theorem in arithmetic progressions at each fixed order. [Prime selection](Erdos142OrbitWindows.lean) · [Orbit search and all-length comparison](Erdos142OrbitEstimator.lean)

A separate construction selects $q=b^m+1\le N$ by a finite calculation using the earlier short-word estimate. It gives $q/N\to1$, $m=t^{15}$, and an invariant cyclic cap with
\[
 t\,\left|\log(q/|A|)-\log(N/r_k(N))\right|\le4\log(N/r_k(N)),\qquad t\to\infty .
\]
The approximation of base-$b$ digit phases has error at most $\pi/(b-1)$ in every coordinate simultaneously. [Digit approximation](Erdos142NegacyclicApproximation.lean) · [Dyadic and composite packing](Erdos142DyadicOrbit.lean) · [All-length comparison](Erdos142NegacyclicProfile.lean)

A cardinality equivalent requires the difference of the two logarithms to tend to zero. The estimates above allow that difference to grow.
