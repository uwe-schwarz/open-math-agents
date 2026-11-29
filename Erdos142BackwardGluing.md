# Flat preceding scales and incompatible near-maximal halves

Write \(r_k(n)\) for the largest subset of \([0,n)\) avoiding ordinary nonconstant \(k\)-term arithmetic progressions. For a fixed host \(H\subset[0,n)\), its restricted extremum is the largest such subset of \(H\). The two quantities can have different doubling behavior even when both halves of the host separately approach their true interval maxima.

## Two incompatible near-maxima at a genuinely flat three-term scale

Let \(r=r_3\), let \(N\to\infty\) along a sequence, and write \(R=r(N)\). Suppose that, for every fixed positive integer \(j\),
\[
 2^j r(\lfloor N/2^j\rfloor)/R\longrightarrow1.
\]
Such sequences exist by the dyadic density-loss estimate. Take **any** sequence of genuine maximizers \(A\subset[0,N)\). There are absolute constants \(b,\gamma>0\), lengths \(bN\le L\le0.45N\), and sets \(X\subset[0,L)\), \(Y\subset[L,2L)\) such that

- both \(X\) and \(Y\) are cuts of translates of the same \(A\), after an optional reflection of the common source;
- \(|X|,|Y|=(1-o(1))r(L)\), and the normalized counting measures in both halves are asymptotically uniform on macroscopic subintervals;
- the actual three-term progressions in \(X\cup Y\) have a matching of at least \(\gamma r(L)\) edges, each with its left endpoint in \(X\) and its other two sites in \(Y\);
- \(r(2L)=(2+o(1))r(L)\), whereas the largest progression-free subset of \(X\cup Y\) has at most \((2-\gamma)r(L)\) sites.

The last upper bound may absorb a harmless reduction in \(\gamma\). Thus even on a sequence with arbitrarily many flat preceding scales and genuinely flat next doubling, choosing a particular pair of almost-maximal halves can report a fixed restricted loss. [Dyadic density-loss estimates](Erdos142Doubling.md) · [Uniform translated-union theorem](Erdos142UniversalTranslate.lean)

**Spatial uniformity.** For any fixed dyadic integer \(J\), cover an interval of length \(v\le N\) by at most \(Jv/N+O(1)\) blocks of length \(\lfloor N/J\rfloor+1\). Each contains at most \((1+o(1))R/J\) sites of a cap. The difference of one in block length costs at most one site, and \(R\to\infty\). Applying this bound to each complementary interval for a maximizer, and then letting \(J\to\infty\), yields
\[
 \sup_{I\subset[0,N)}\left|\frac{|A\cap I|}{R}-\frac{|I|}{N}\right|\longrightarrow0
\]
where \(I\) ranges over intervals. The same cover bounds \(r(v)\) above, and the count in an initial interval of \(A\) bounds it below. Therefore \(r(v)/R=v/N+o(1)\) uniformly for \(0\le v\le N\). These conclusions also hold upon reflecting \(A\) in \([0,N)\).

**A macroscopic defect with disjoint witnesses.** Trim the chosen maximizer to the integer points \(A_0\) between \(N/10\) and \(9N/10\). It has \((0.8+o(1))R\) sites. Fix the integer \(m\) from the three-term all-base theorem for \(u=2\) and \(C=1\). Put \(t=\lfloor N/(1000m)\rfloor\). For large \(N\), the theorem gives \(1\le h\le2(m-1)\) such that for every set \(F\) of source coordinates with \(4m^3|F|\le |A_0|\), the union
\[
 (A_0\setminus F)\ \cup\ ((A_0\setminus F)+ht)
\]
contains a nonconstant ordinary progression. Choose one such progression, represent each site by a source site and a shift bit, delete its at most three source sites, and repeat. This gives at least \(|A_0|/(12m^3)\) triples of mutually disjoint source supports.

For each triple of source values \((x,y,z)\), its signed defect \(x+z-2y\) is one of \(\{\pm ht,\pm2ht\}\). A zero defect would force \(x=y=z\) by progression-freeness, and a single source site has only two available translates. Pigeonhole the signed defect and reflect all source coordinates if necessary. We have a fixed positive defect \(D\) and \(\gg_m R\) disjoint source supports, with \(N/(2000m)\le D\le N/250\). Write \(u_0=\min(x,z)\), \(v_0=\max(x,z)\). The three sites
\[
 u_0,\qquad y+D,\qquad v_0+D
\]
are an ordinary increasing progression of difference \(d=(v_0-u_0+D)/2\). In particular \(N/(4000m)\le d\le0.403N\) for all sufficiently large \(N\). The unshifted site is consistently the left endpoint. This choice also works when a source coordinate occurs twice within the same triple.

**Placing equal adjacent windows.** Choose a fixed \(0<\eta<1/(100000m)\), and let \(e=\lfloor\eta N\rfloor\). For each of the retained progressions put
\[
 c=e\left\lfloor\frac{y+D}{e}\right\rfloor,
 \qquad L=e\left(\left\lceil d/e\right\rceil+2\right).
\]
Then \(u_0\in[c-L,c)\) and \(y+D,v_0+D\in[c,c+L)\). The left interval and the unshifted right interval \([c-D,c+L-D)\) both lie in \([0,N)\). Indeed their endpoints differ from the actual trimmed source endpoints by at most \(4e+D\), and these endpoints originally had margin at least \(N/10-O(1)\). The possible pairs \((c,L)\) number \(O(\eta^{-2})\), so one pair works for \(\gg_{m,\eta}R\) triples. Distinct triples in this family have distinct unshifted sites and distinct shifted sites, by disjointness of the source supports. The separating cut prevents a shifted site in one triple from equaling an unshifted site in another.

Keep all sites of \(A\) in the left interval and all sites of \(A+D\) in the right interval, then translate both intervals together into \([0,2L)\). We have \(L\ge N/(4000m)\) and \(2L<N\). Spatial uniformity gives the stated sizes and the true flat doubling at this new scale. Every cap inside the restricted union loses one distinct site per matched triple. The proof does not exclude a *different* choice of nearly maximal halves that fits together, which is exactly what unrestricted flat doubling provides on this sequence.

## One left half and a positive proportion of incompatible right offsets

The two halves can be fixed in position while the translation of the right cap ranges over linearly many values. Take the positive-density version of the three-term theorem at base one. For a small fixed \(\epsilon>0\), its set of robust multipliers in \([1,\epsilon N]\) has size at least \(c_m\epsilon N\) for some fixed \(c_m>0\) and all sufficiently large \(N\). Discard multipliers below \(c_m\epsilon N/2\), leaving linearly many. Run the preceding extraction for every remaining multiplier \(g\), with \(ht\) replaced by \(g\). The selected signed source defect is among \(\{\pm g,\pm 2g\}\). A fixed sign and the fixed grid of window pairs account for a positive proportion of these choices. At most two choices of \(g\) give any one positive defect magnitude.

Consequently there is one choice of reflection, adjacent intervals \(I,J\) and left cap \(X=A\cap I\) such that \(\gg N\) different positive offsets \(D\) make \(X\cup((A+D)\cap J)\) lose at least \(\gamma r(L)\) sites from every independent subset. All right caps separately have \((1-o(1))r(L)\) sites. The window margins also put \(J\) itself inside the reference interval, so the right cap with offset zero gives a progression-free union with the same \(X\) and essentially the same cardinality. The count of offsets gives at least \(\gg N/R\to\infty\) distinct incompatible right caps, since a nonempty common right cap at several offsets contains a fixed site \(z\), and each such offset lies in \(z-A\). Both the compatible alignment and a positive fraction of incompatible offsets therefore occur at the same genuinely flat length. [Positive-density translate theorem](Erdos142UniversalTranslate.lean)

## An exact periodic model for every fixed length

Let \(p\) be prime and \(P\subset\mathbb F_p\) a cyclic \(k\)-cap. Permit the sites \(\Omega=\{x\ge0:x\bmod p\in P\}\). Any ordinary progression in \(\Omega\) has difference divisible by \(p\), so the restricted extremum in \([0,Jp)\) is exactly \(|P|r_k(J)\). The upper bound splits the cap into the independent residue fibers, and the lower bound takes a maximizing row-index cap in each fiber. For \(N=(k-1)p\) the entire permitted prefix is a genuine cap of size \((k-1)|P|\). At \(2N\), only difference one is possible in the independent row interval \([0,2(k-1))\). Its length-\(k\) subintervals share a central site, so its cap number is \(2k-3\). The restricted next-doubling ratio is exactly \(1-1/[2(k-1)]\).

Embed a genuine interval maximizer on \([0,\lfloor p/2\rfloor)\) in \(\mathbb F_p\) to get such a \(P\). Any modular progression in this half arc lifts to an ordinary progression in one of the two orientations. Dividing the interval \([0,(k-1)p)\) into half-period blocks shows that \((k-1)|P|\) is at least a fixed positive fraction of the unrestricted maximum. Behrend's lower bound also gives \(|P|=p^{1-o(1)}\). A uniformly random invertible affine image of \(P\) makes the count in a fixed interval \(V\subset\mathbb F_p\) have mean \(|P||V|/p\) and variance at most \(|P||V|/p\), by sampling ordered pairs without replacement. On any prescribed fixed finite grid of macroscopic intervals, the relative errors tend to zero. A diagonal choice of finer grids gives the uniform macroscopic distribution of the permitted sites, as well as flat restricted densities on an increasing number of preceding dyadic scales. The original unrestricted problem places no constraint on using sites outside \(\Omega\). [Exact fiber calculation](Erdos142HostJump.lean)

### Three consecutive scales

For three-term progressions, the exact restricted maxima at lengths \(4p,8p,16p\) are \(3|P|,4|P|,8|P|\). Thus the ratio of the product of the two outside extrema to the square of the middle one is \(3/2\), even after optimizing over all subsets of the host. The same calculation holds for every invertible affine image of \(P\), with the resulting host still periodic in the ordinary interval. [Kernel-checked values](Erdos142HostJump.lean)

The discontinuity can also occur at the first bad doubling after arbitrarily many nearly flat scales. Take \(N=\lfloor 5p/4\rfloor\) and choose the macroscopic equidistribution above. All prefixes through \(N\) are themselves progression-free and have density \((1+o(1))|P|/p\) on each fixed preceding dyadic scale. At \(2N\) every residue fiber has two or three consecutive row indices, both of which have cap number two. At \(4N=5p-O(1)\), all except at most three residue fibers have five consecutive row indices with cap number four. Four sites are attained by \(\{0,1,3,4\}\), and the full five sites contain a progression. Hence the three restricted maxima equal \((5/4+o(1))|P|, 2|P|, (4+o(1))|P|\), in order. The first normalized doubling ratio tends to \(4/5\), the next tends to one, and the curvature ratio tends to \(5/4\). This example locates exactly where an argument from averaging windows would need to use sites outside its periodized host.

### Four staggered residue bands

An ordinary cap can exceed the restricted middle value \(4|P|\) uniformly for every cyclic three-term cap \(P\subset\mathbb Z/p\mathbb Z\). Let \(b=\lfloor 8p/7\rfloor\) and \(g=\lfloor p/2\rfloor\). Use four bands \([2ib,2ib+b)\) with \(0\le i<4\). At the outer indices use all \(b\) local positions \(y\). At the two inner indices use \(0\le y<g\) or \(b-g\le y<b\). Map the marked site \(2bi+y\) to the residue \(y-ig+s\), with a common translate \(s\). On average the inverse image of \(P\) has \((2b+4g)|P|/p\) sites.

For any increasing ordinary three-term progression of retained sites, the band indices and local positions each form an ordinary progression, since a sum of two local positions is less than \(2b\). The mapped residues thus also form a progression, and membership in \(P\) forces the mapped step to vanish. If all band indices coincide, the local difference is divisible by \(p\) and its double has magnitude below \(b\le 2p\), so the original progression is constant. Otherwise the indices are three successive integers. The local difference is congruent to \(g\bmod p\), so it has magnitude at least \(g\). Its midpoint lies in the interior band and within \(g-1\) of one edge. Both endpoints cannot remain in that band’s local range. Averaging in \(s\) therefore gives
\[
r_3(8p)\ \ge\ \frac{2\lfloor 8p/7\rfloor+4\lfloor p/2\rfloor}{p}\,|P|
= (30/7-O(1/p))|P|.
\]
The construction changes the permitted residues from one band to the next. It recovers part of the gap between \(4|P|\) and the geometric mean \(\sqrt{24}|P|\) of the two restricted outside extrema. The product involving the *unrestricted* outside extrema still needs a separate argument. [Finite four-band theorem](Erdos142StaggeredBands.lean)

### Unequal bands and the limit of strict separation

A better transfer uses three unequal bands. Write \(u=\lfloor p/6\rfloor\) and take
\[
[0,12u),\quad[27u,34u),\quad[41u,48u).
\]
Number these bands \(j=0,1,2\) and map each site \(x\) to \(x-15uj+s\pmod p\). The gaps equal or exceed both adjacent widths, so any ordinary progression using two different bands must visit all three. Its difference lies strictly between \(15u\) and \(21u\), by comparing the first site with the start of the middle band and comparing the middle site with the end of the last band. A progression in the preimage of \(P\) would have difference congruent to \(15u\pmod p\), which is impossible because \(6u\le p\). Inside one band, the nonnegative difference is less than \(p\), so again the cap property of \(P\) rules it out. The mean number of retained sites gives
\[
r_3(8p)\ \ge\ \frac{26\lfloor p/6\rfloor}{p}\,|P|
=\left(\frac{13}{3}-O(1/p)\right)|P|.
\]
[Kernel-checked transfer](Erdos142StaggeredBands.lean)

Strictly separated solid bands have a quantitative ceiling. For \(J\ge 3\) positive band widths \(w_i\), write \(W=\sum_i w_i\) and choose a band of minimum width. Each earlier band is paid for by the gap immediately to its right, and each later band is paid for by the gap immediately to its left. Thus the total gap length is at least \(W-\min w_i\ge (1-1/J)W\). Inside length \(8p\) this leaves
\[
 W\le \frac{8Jp}{2J-1}\le\frac{24}{5}p .
\]
For one or two solid bands of width at most \(2p\), the total is at most \(4p\). Therefore even an ideal choice of residue shifts in this family, counted by uniform translation of \(P\), gives a mean coefficient at most \(24/5<\sqrt{24}\). To reach the geometric mean of the two periodic outside extrema, one needs more than the uniform occupied length of such separated bands.

## A common distribution of reflected test caps

Put a cap \(A\subset[0,M)\) on the left and the reflection of a cap \(B\subset[0,M)\) on the right of the interval \([0,2M)\). Define its set of reflected completions by
\[
 F_M(A)=\{b\in[0,M): x+(2M-1-b)=2y\text{ for some }x,y\in A\}.
\]
Every crossing progression of length at least three contains a crossing triple. Removing the singleton term on one side of each such triple costs at most \(|B\cap F_M(A)|+|A\cap F_M(B)|\) sites. This gives a symmetric inequality for any two source caps. [Reflected gluing inequality](Erdos142ReflectedGluing.lean)

Let \(A_i\) range over any finite nonempty family of caps in \([0,N)\), fix an integer \(h>0\), and suppose \(N+h-1\le M\). There is one probability distribution \(p_j\) on that same family such that the weight
\[
 w(b)=\frac1h\sum_jp_j\#\{0\le t<h:b\in A_j+t\}
\]
satisfies both
\[
 \sum_{b\in F_M(A_i)}w(b)\ge |A_i|-r_k(2M)/2\quad\text{for every }i,
 \qquad
 \sum_{b\in S}w(b)\le |S|r_k(h)/h\quad\text{for every finite }S.
\]
To obtain the first inequality, place the translation on one side before gluing. A translation by \(t\) of the source of a reflected completion has exactly the same effect on the intersection count as a translation by \(t\) of the test cap. Average the symmetric inequality over the offsets. If every test distribution fails on some source, convex separation supplies a distribution of sources that fails against every test distribution. Testing this distribution against itself contradicts the symmetric inequality. For the second inequality, the offsets placing any fixed site in a translated cap themselves form a reflected portion of that cap. [Finite distribution and incidence bounds](Erdos142ReflectedGluing.lean)

For each offset separately the obstruction can be witnessed by disjoint subsets of the original cap \(A\subset[0,N)\). There is a matching of at least \((2|A|-r_k(2M))/6\) triples of labels \((x,y,b)\) satisfying \(x+2M=2y+b+t+1\). Two labels of one triple may coincide. To see the bound, erase the used labels of a maximal matching and apply gluing to the surviving cap and its translate. Over any window \(0\le t<h\), a fixed value of \(b+t\) occurs at most \(r_k(h)\) times in the entire collection of matchings. Thus the witnesses extend to many distinct exterior sites as well as using disjoint source sites at each offset. These inequalities give necessary conditions at a doubling deficit. [Matching and multiplicity bounds](Erdos142ReflectedGluing.lean)

Writing \(M=N+h\) gives a second bound on the very same matchings. Each completed triple has a positive ordinary difference \(d=b-x>h\) and satisfies \(2y+d+t+1=2M\). For a given \(d\) all possible middle sites \(y\) lie in an interval of length \(\lceil h/2\rceil\). A middle site determines the shift and occurs only once in that shift's matching. The total multiplicity of \(d\) is therefore at most \(r_k(\lceil h/2\rceil)\). This bounds ordinary long differences and reflected exterior completions simultaneously. [Joint multiplicity theorem](Erdos142ReflectedGluing.lean)

## Ordinary differences of either parity

Let \(D_e(A)\) be the nonnegative differences between two sites of \(A\) for which \(d+e\) is odd, with \(e=0\) or \(1\). For every \(k\ge3\) and every cap \(A\subset[0,N)\),
\[
 2|A|\le r_k(2N)+4r_k(|D_e(A)|+1).
\]
This applies to either parity separately. A sequence of near-maximizers with \(o(N)\) distinct differences of one parity would therefore prove the proposed asymptotic at every length. The parity may vary with \(N\). [Finite inequality and asymptotic implication](Erdos142DifferenceCriterion.lean)

For the finite proof set \(h=|D_e(A)|+1\) and \(M=N+h\). In a common translate of \(A\), each obstructing middle site \(y\) for the reflected construction at offset \(e\) satisfies \(2y+d+e+1=2M\) for some \(d\in D_e(A)\). This list contains at most \(h\) possible middle sites. Some translate by an integer between zero and \(h-1\) meets at most \(r_k(h)\) of them. Removing these sites makes gluing possible, while increasing the length from \(2N\) to \(2M\) costs at most \(2r_k(h)\) by subadditivity. For the asymptotic implication, ternary packing gives \(2^j r_k(h)\le r_k(N)\) whenever \(3^jh\le N\). There is presently no proof that such a near-maximizer exists at every length.
