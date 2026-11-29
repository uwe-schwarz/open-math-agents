# Progression counts for field charts on integer intervals

Fix \(k\ge3\), a prime \(p\), and \(B\subset[0,d)\cap\mathbb Z\). A chart \(f:B\to\mathbb F_p^s\) sends every ordinary \(k\)-term progression in \(B\) to an affine progression, possibly constant. Assume that each fiber of \(f\) contains no nonconstant ordinary \(k\)-term progression. Write \(m=|B|\), \(r_k(d)\) for the interval extremum and \(T_k(B)\) for the number of ordered ordinary progressions in \(B\) with nonzero signed step.

## A rank-independent obstruction on the actual base

If \(m>0\) and \(T_k(B)>0\), put \(v=\log(3m^2/T_k(B))\) and \(J=v\log(2v)\). There is an absolute constant \(C\) such that

\[
 \log\frac m{r_k(d)}\le C\bigl(J+\sqrt{J\log(2p)}\bigr).
\]

In particular, for any fixed \(c>0\), a chart retaining \(m\ge c r_k(pd)\) must satisfy, for sufficiently large \(p\),

\[
 T_k(B)\le m^2\exp\!\left(-c'\frac{\log p}{\log\log p}\right).
\]

Both statements hold for every image dimension and require no condition on how a scalar encoder would label the image. For a cyclic base they apply to its ordinary integer representatives. The finite-field polynomial method alone bounds the size of an abstract cap and gives no such count on the source.

**Proof.** Form the graph \(G=\{(x,f(x)):x\in B\}\subset\mathbb Z\times\mathbb F_p^s\). The first three terms of each counted progression give a progression in \(G\). They determine the original progression. If \(r(z)\) counts ordered representations of \(z\) as a sum of two graph vertices, then \(\sum_{z\in 2\cdot G}r(z)\ge T_k(B)\), where \(2\cdot G=\{2g:g\in G\}\). Cauchy–Schwarz gives additive energy \(E(G)\ge T_k(B)^2/m\). Balog–Szemerédi–Gowers therefore yields \(X\subset G\) of size at least \(e^{-O(v)}m\) and doubling at most \(e^{O(v)}\). [Balog–Szemerédi–Gowers quantitative theorem](https://doi.org/10.1007/s00493-024-00092-5)

The arbitrary-group Freiman–Ruzsa theorem of Raghavan covers \(X\) by \(e^{O(J)}\) translates of a convex coset progression of rank \(O(J)\) and size \(e^{O(J)}|X|\). One translate \(P\) meets \(X\) in \(W\) with \(|W|\ge e^{-O(J)} m\). The finite subgroup \(H\) in \(P\) has zero integer projection. Each \(H\)-coset contains at most one vertex of \(W\), since it has only one possible integer coordinate. Thus \(|H|\le |P|/|W|\le e^{O(J)}\). Its field dimension is at most \(O(J/\log p)\). The lattice in the convex progression has rank \(O(J)\), so the field coordinates of \(W\) lie in an affine space of dimension \(t=O(J)\). This argument allows nonproper parametrizations of the convex progression. [Raghavan, Theorem 1.4 and Question 1.2](https://arxiv.org/html/2512.11217v2)

There is a three-term cap in \(\mathbb F_p^t\) with relative size at least \(2^{-t}r_3(p^t)/p^t\). Indeed, take base-\(p\) digits of an interval extremizer and choose the largest of the \(2^t\) boxes obtained by independently bisecting the digits. On each coordinate box a midpoint congruence is a true integer midpoint equality because the diameter is at most \((p-1)/2\) for odd \(p\). The base-\(p\) readout is injective. The case \(p=2\) follows by taking a singleton, and \(t=0\) is immediate. The classical Behrend lower bound gives a cap of density \(\exp[-O(t+\sqrt{t\log(2p)}+1)]\). A random translate pulls back to at least that fraction of \(W\), even if the field coordinates repeat. Any source progression in this preimage has constant field coordinates, contradicting freeness of its fiber. The preimage has size at most \(r_k(d)\), which proves the first claim. The field transfer and interval lower bound are also available in `Erdos142FieldPaletteSize.lean` and Mathlib’s `Behrend.roth_lower_bound`.

For the second claim, take an extremal subset \(A\) of \([0,d)\) and a three-term cap \(C\subset[0,\lfloor p/2\rfloor)\). The set \(A+2dC\subset[0,pd)\) is \(k\)-term-free. Midpoint recurrences in the small digits have absolute value strictly less than \(2d\), so all digits progress affinely, and their freeness forces both steps to vanish. Thus \(r_k(pd)\ge r_k(d)r_3(\lfloor p/2\rfloor)\). Behrend yields \(\log(m/r_k(d))\ge\log p-O_c(\sqrt{\log p})\). The first claim implies \(J\gg\log p\), hence \(v\gg\log p/\log\log p\).

## Consequences for the density of the base

Put \(\beta=m/d\). For every fixed \(k,\beta_0>0\) with \(k\ge3\), a chart with \(\beta\ge\beta_0\) satisfies \(d\le C_{k,\beta_0}p^{C_{k,\beta_0}}\), even without an extremal-size assumption. To see this, the usual Varnavides argument gives \(T_k(B)\gg_{k,\beta_0}d^2\) once \(d\) is large. Hence the preceding BSG argument gives bounded doubling and relative mass. Use the proper rectangular coset progression from Green–Ruzsa for this qualitative assertion. It has bounded rank, has size \(O_{k,\beta_0}(d)\), and contains the graph subset with positive relative density \(\delta\gg_{k,\beta_0}1\). Its finite subgroup has size at most \(1/\delta\) by the preceding injectivity argument. For each generator, some coordinate line of length \(L\) meets the subset in at least \(\delta L\) sites. If its integer component vanishes, it meets the graph at most once. Otherwise split the line into residues modulo \(p\). In each residue the field coordinate is constant, so those indices are \(k\)-term-free. Consequently \(\delta L\le p r_k(\lceil L/p\rceil)\). Szemerédi's theorem bounds \(L/p\) in terms of \(k,\delta\). Multiplying the bounded number of side lengths and the finite subgroup size proves the claim. The exponent of \(p\) matters: for \(d=p^2\), restrict the low base-\(p\) digit to its lower half and use both digits as the field chart. Then density approaches \(1/2\) and fibers are singletons. [Green and Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198)

For \(k=3\), if \(m\ge c r_3(pd)\) with fixed \(c>0\), the progression-count bound also gives

\[
 \beta \le \exp\!\left[-c''\left(\frac{\log p}{(\log\log p)^2}\right)^{1/6}\right]
\]

for all sufficiently large \(p\). Here are the quantitative details. Set \(u=\log(8/\beta)\). By the sharp form of Raghavan's interval bound we may choose \(M\le \exp(Cu^6\log(2u))\) with \(r_3(M)<\beta M/8\). If \(d\ge M\), take a prime \(2d<P<4d\) and sample a uniformly random affine copy of \([0,M)\) in \(\mathbb F_P\) with nonzero slope. The expected intersection with \(B\) is \(\beta dM/P>\beta M/4\), and a proportion at least \(\beta/8\) of the copies contains three points in arithmetic progression. Each progression can occur in at most \(M^2\) of these copies: its first two positions determine the affine map. All progressions in \(B\) obtained this way are ordinary since \(P>2d\). Thus \(v\ll\log M+u\), giving \(\log p\ll u^6(\log(2u))^2\). If \(d<M\), Behrend and \(m/r_3(d)\gg_c r_3(\lfloor p/2\rfloor)\) imply \(\log p\ll_c\sqrt{\log(2d)}\ll u^3\sqrt{\log(2u)}\), which suffices as well. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3)

These estimates leave open the case of a sparse real base whose progression count already satisfies the displayed bound. They constrain field-chart constructions of near-maximizers at width \(pd\). They do not give an asymptotic formula for \(r_k\).

## A near-critical scalar encoder on a partial field image

There is a complementary construction for \(k=3\). For odd primes \(p\) tending to infinity, let \(m_0=r_3(\lfloor p/2\rfloor)\). In some dimension \(s=O(\log p)\) there are \(U\subset\mathbb F_p^s\) and \(g:U\to\mathbb F_p\) with the following properties.

* The graph of \(g\) is three-term-free.
* Every three-term-free subset of \(U\) has size at most \((1+o(1))|U|/m_0\). In particular the fractional chromatic number of the induced progression hypergraph is \((1+o(1))m_0=p^{1-o(1)}\).
* The density of \(U\) is at least \((1-o(1))m_0/(p\log p)=p^{-o(1)}\).

For the proof let \(C_s\) be a largest field cap, with density \(\delta_s\). Ellenberg–Gijswijt's monomial estimate gives \(\delta_s\le3e^{-s/18}\) uniformly in odd \(p\): for independent digits uniform on \([0,p)\), the exponent-sum threshold in their theorem is \(s(p-1)/3\), below its mean by \(s(p-1)/6\), and Hoeffding's inequality gives the stated tail. Take \(s\) least with \(\delta_s\le1/(m_0\log p)\). The product of field caps is a field cap, so \(\delta_s\ge\delta_{s-1}\delta_1>\delta_1/(m_0\log p)\), with \(\delta_1\ge m_0/p\) by the usual half-interval embedding. [Ellenberg and Gijswijt, Theorem 4](https://arxiv.org/html/1605.09223v1)

Take \(m_0\) translates of \(C_s\) with union \(U\) of size at least \(m_0|C_s|(1-(m_0-1)\delta_s/2)\). Averaging pairwise intersections of independent translates proves this bound. Label the translates by distinct elements of a scalar three-term cap of size \(m_0\), and give each covered point one of its translate labels. An affine tag triple is constant, and a constant-tag triple lies in one translate. Each independent subset of \(U\) has at most \(|C_s|\) vertices by maximality of the full-field cap. Thus \(|U|/|C_s|\) bounds the fractional chromatic number from below and the \(m_0\) translate colors bound it from above. `Erdos142CriticalFieldPalette.lean` verifies the finite construction for arbitrary progression lengths. The proof of the real-base obstruction above uses external inverse and supersaturation theorems.

## Direction counts at individual source vertices

For each \(x\in B\), let \(D_x\) be the number of one-dimensional field subspaces spanned by slopes of projected ordinary \(k\)-term progressions starting at \(x\). The hypotheses ensure the slopes are nonzero. For any cap \(C\subset\mathbb F_p^t\) of density \(\delta\),

\[
 r_k(d)\ \ge\ \delta \sum_{x\in B}(1-D_x/p^t)_+ .
\]

Choose a uniformly random linear map \(L:\mathbb F_p^s\to\mathbb F_p^t\) and an independent uniform \(b\in\mathbb F_p^t\). Retain \(x\) when \(Lf(x)+b\in C\) and the kernel misses all of its listed directions. For every fixed \(L\), the first test has probability \(\delta\) over \(b\). Each listed direction lies in the kernel with probability \(p^{-t}\). A progression among retained sites would have zero projected slope because its labels lie in \(C\), contradicting the test at its initial site. Expectation proves the inequality. The same proof works with any fixed choice of a distinguished vertex of each row and with any nonnegative vertex weights, using the corresponding weighted independence number on the left.

Take \(t=\lfloor c_0\log p\rfloor\) with a sufficiently small absolute \(c_0>0\). The half-digit cap bound proved above gives \(\delta\ge p^{-1/2}\). Consequently, when \(|B|\gg r_k(pd)\), all but at most \(p^{-1/2+o(1)}|B|\) vertices each start progressions in at least \(p^t/2\) distinct projective field directions. This persists in every induced subset retaining a fixed positive fraction of \(B\).

A converse reduction explains the scale of the positive realization question. Suppose that for every sufficiently large prime \(p\) there are at most \(\exp(C(\log p)^2)\) integer sites carrying a probability law under which every \(k\)-term-free subset has mass at most \(p^{-c}\), for fixed \(c,C>0\). If there are \(w\) sites, the weighted arbitrary-set bound in `Erdos142ArbitrarySets.md` gives \(r_k(w)/w\ll_k p^{-c}\). For any large \(N\), choose a prime of order \(\exp(c_1\sqrt{\log N})\) with \(c_1>0\) small enough that \(w\le N\). Partitioning \([0,N)\) into intervals of length at most \(w\) gives \(r_k(N)/N\le 2r_k(w)/w\ll_k\exp(-c_2\sqrt{\log N})\). For \(k=3,4\), this would establish an upper bound at the Behrend exponent. For \(k\ge5\), Rankin's lower bound rules out even one such template for all sufficiently large \(p\), since \(r_k(w)/w\ge\exp[-O_k((\log(2w))^{1/3})]\).

## A constraint on lifting all field progressions back to the source

Let \(U\subset\mathbb F_p^s\) with \(|U|>H=p^s e^{-s/18}\), for odd \(p\). The nonconstant three-term progressions in \(U\) admit a nonnegative rational weighting with all three marginal measures identical. Each marginal assigns at most one to any vertex and assigns exactly one at all but at most \(H\) vertices of \(U\).

To prove existence of a positive law, partition \(U^n\) by its digit histograms. The largest class contains at least \(|U|^n/(n+1)^{|U|}\) elements. For large \(n\) this exceeds the Ellenberg–Gijswijt upper bound \(3H^n\) on the ambient cap size. A nonconstant progression in that class has the same histogram at each of its three roles. Delete the coordinates in which the triple is constant. The remaining nonempty collection consists of nonconstant progressions and retains equal marginals. This argument works for any length given a suitable tensor-power upper bound. To obtain the claimed weighting, start with zero load. Whenever the unsaturated sites exceed \(H\), find such a law there and scale it to use up the smallest ratio of residual capacity to its positive marginal load. Each step saturates at least one further site, so the operation terminates. `Erdos142StationaryType.lean` checks the finite histogram argument, its conversion to row weights, saturation, and the positive-drift contradiction.

In particular, suppose each field site has a prescribed probability distribution on a finite integer fiber and every supported field row can be lifted to a nonconstant integer progression with those three conditional marginals. Mixing the lifts by the weighting just constructed gives equal second moments in every role. For any nonconstant integer progression \((X,Y,Z)\), however, \(X^2+Z^2-2Y^2=(X-Z)^2/2>0\). This rules out such a simultaneous reverse lifting for the near-critical dense field example. An ordinary affine chart from an integer source supplies the forward implication only. Sparse field rows and incompatible conditional distributions remain possible.
