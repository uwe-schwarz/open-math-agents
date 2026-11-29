# Separating sparse progression hypergraphs

Fix \(k\ge3\), let \(R=r_k(N)\), and let \(B\subset\{0,\ldots,N-1\}\) have \(v=O(R)\) vertices and \(e=O(R)\) nonconstant ascending progressions. Write \(r_k(B)\) for the maximum cardinality of an independent subset of this particular hypergraph. The criteria below allow \(r_k(B)\) to be computed to additive \(o(R)\) in time \(2^{o(R)}\operatorname{poly}(N)\) under explicit conditions on its edges.

## An exact certificate close to the minimum edge count

While a vertex has degree greater than \(t\), erase it and its incident edges. Let \(W\) be the remaining vertices. Deleting one vertex for each remaining edge gives a cap \(A\subset W\). A vertex erased in the first stage eliminates at least \(t+1\) edges. Hence
\[
 v+t(v-|W|)\le |A|+e\le R+e.
\]
For \(t=1\) the surviving edges are vertex-disjoint, so their local maximum is exactly \(|W|-e(W)\). Adding back all erased vertices gives an upper bound with gap at most \(v-|W|\). In particular the easily computed estimate is sharp to additive \(o(R)\) whenever \(e\le v-R+o(R)\). The excess over \(v-R\) measures how many sites suffice to reduce the instance to a matching. [Finite peeling inequality](Erdos142SparseComponents.lean)

## What failure of component removal would require

Given a vertex separator \(Z\subset B\), compute the exact maximum on each component left after deleting it. Their sum \(L\) and \(L+|Z|\) bracket \(r_k(B)\). One can enumerate all separators of size at most \(\epsilon v\), then enumerate subsets separately on components of size at most \(\delta v\). For \(0<\epsilon\le1/2\), the time is at most
\[
 \operatorname{poly}(N)\exp\bigl(v H(\epsilon)+\delta v\log 2\bigr),
 \qquad H(s)=-s\log s-(1-s)\log(1-s).
\]

Suppose a sequence of such instances admits no separators of \(o(R)\) vertices leaving components of size \(o(R)\), even after passing to a specified obstructing subsequence. Passing to a further subsequence gives an induced progression hypergraph on at least \(cR\) sites whose pair graph has maximum degree at most \(K\) and edge expansion at least \(\gamma>0\), with fixed \(c,K,\gamma\). In the pair graph two sites are joined if a surviving progression contains both.

To prove this implication, erase sites of pair degree greater than \(K\) at a cost of at most \(k(k-1)e/K\). At every node of the remaining decomposition, recompute the pair graph from complete progressions inside that node. Split it whenever some cut has fewer than \(\gamma\) times the smaller side's cardinality in crossing pair edges. Mark one endpoint per crossing pair edge for eventual deletion. Split nodes only while their size exceeds \(m\). The total number of marks is bounded by
\[
 \gamma v\bigl(1+\log_2(v/m)\bigr)
\]
for \(0<m<v\). A site in a smaller side has its node size at least halved. At most one such charge occurs when it passes below \(m\). Every progression meeting two final pieces was already present at its first split and has a marked vertex. Hence, if no large expanding node exists at any fixed fraction and any fixed positive expansion, the choices of \(K,\gamma,m/R\) give arbitrarily small separator and component fractions. A diagonal choice gives the stated implication. Bounded average degree alone supplies the high-degree trimming step.

This criterion can be used in the effective container search. At a trial with integer threshold \(D\ge2\), every leaf satisfies \(e(B)\le Dv\) and \(v\le128DR/7\), by finite cap extraction and \(r_k(D)\ge1\). Search each leaf for \(|Z|\le v/D^2\) and components of size at most \(\lceil v/D^2\rceil\). If every leaf succeeds, taking the largest lower and largest upper bound yields gap at most \(128R/(7D)\). The logarithm of the separator and component work per leaf is \(O(R\log D/D)+O(\log N)\). Trials can start from the dyadic threshold just above \(N\) and decrease until a certificate succeeds, with exact search as fallback. If, for each fixed \(D\), sparse leaves have no bounded-degree expanding induced hypergraphs of size comparable to \(R\), the threshold of the successful trial tends to infinity. The independent-set search and the container work then both take \(2^{o(R)}\operatorname{poly}(N)\) and produce a genuine cap of size \((1-o(1))R\) at every length. The expanding-core exclusion is an open hypothesis. [Container search and finite extraction](Erdos142SparseSupersaturation.md)

## Directions with small additive growth

Take a prime \(2N<p\le4N\) and a symmetric \(H\subset\mathbb Z/p\mathbb Z\) containing zero. Put \(K_t=tH\), with \(K_0=\{0\}\). Assume all but \(u\) progressions have common difference in \(H\). For each integer \(T\ge1\) there is a partition into subsets of translates of \(K_{2T}\) which cuts at most
\[
 u+\frac{2(k-1)e}{T+1}\log |K_{2T+1}|
\]
progressions. Choose \(t\) uniformly in \([T,2T]\) and choose a random ordering of all centers. Assign each site \(x\) to the earliest center in \(x+K_t\). For \(y-x\in H\), their candidate centers have union inside \(x+K_{t+1}\) and intersection covering \(x+K_{t-1}\). The probability of different assignments at fixed \(t\) is at most
\[
 1-\frac{|K_{t-1}|}{|K_{t+1}|}
 \le \log|K_{t+1}|-\log|K_{t-1}|.
\]
Averaging telescopes. Each of the \(k-1\) adjacent pairs of an unexceptional progression has this bound. Choosing \(t\), then extending an ordering one center at a time by conditional expectation, finds a deterministic partition with the stated cost. For each pair the conditional probability is explicit from its assigned centers or, if neither center set has yet appeared, from their intersection and union sizes. Reduction modulo \(p\) is injective on all ordinary sums from the interval.

A stronger local bound uses the number of *sums* of sites in a piece. If \(|K_{4T}|=o(N)\), every piece contains \(o(R)\) vertices of \(B\). Indeed if a piece contains \(cR\) sites, its ratio of edges to sites is bounded. Sparse extraction gives a cap \(A\) of size \(c'R\) there. Its ordinary sumset has at most \(|K_{4T}|\) elements, by reduction modulo \(p>2N\). But \(|A|\le2r_k(32|A+A|)\), and \(r_k(o(N))=o(R)\) by the separated digit product. Thus it suffices that \(|K_{4T}|=o(N)\), \(u=o(R)\), and \(\log |K_{2T+1}|=o(T)\). Deleting one vertex per cut progression and enumerating the remaining pieces gives additive \(o(R)\). Conversely, an expanding core of size \(cR\), bounded degree and expansion bounded below has diameter \(O(\log R)\), by ball growth. If all its steps belong to \(H\), its vertices lie in a translate of \(K_{O_k(\log R)}\), since the two sites of a pair edge are separated by at most \(k-1\) copies of a step. The double ball then has at least \(c'N\) residues. [Sparse sumset bound](Erdos142SparseComponents.lean)

For an explicit case, suppose all but \(o(R)\) progressions have common differences expressible using at most \(I\) signed additions from \(j\) arbitrary generators. If \(j\log(2I)=o(\log R)\), the decomposition works. Take \(H\) to consist of the generators, their negatives and zero. A common difference now shifts the candidate radius by at most \(I\), so averaging for \(T\ge I\) gives \(2I\log|K_{2T+I}|/(T+1)\) per adjacent pair. Also \(|K_s|\le {s+2j\choose 2j}\) by counting nonnegative multiplicities. Choose \(T=\lceil j I L\rceil\), where \(L\to\infty\), \(\log(2I)/L\to0\), and \(j\log(2IL)=o(\log R)\). Such an \(L\) exists by the assumed inequality. The crossing probability tends to zero and ball sizes are \(R^{o(1)}\). This allows macroscopic directions and overlap between their additive charts.

## Affine transport of dense fibers

For a cyclic \(k\)-progression-free set \(S\subset\mathbb F_p\), define \(\ell(f)=|\{x\in S:f(x)\notin S\}|\). For every nonzero \(u\),
\[
 |S|\le(k-1)\ell(x\mapsto x+u).
\]
Every run along \(u\) has length at most \(k-1\). Its last site is counted by the loss, and each such site accounts for at most \(k-1\) sites of the run. For injective maps, \(\ell(fg)\le\ell(f)+\ell(g)\). If two affine bijections \(f,g\) do not commute, \(fg(x)=gf(x)+u\) with \(u\ne0\). On at least \(|S|-\ell(fg)-\ell(gf)\) distinct points of \(S\), both outputs remain in \(S\), and the two outputs are related by translation by \(u\). Thus
\[
 |S|\le2(k-1)(\ell(f)+\ell(g)).
\]
An entire family of maps with individual loss strictly below \(|S|/[4(k-1)]\) has a common fixed point. They commute pairwise. Any member with slope different from one has a unique fixed point which all the others must fix. If every slope is one, the translation inequality makes every member the identity. [Kernel-checked translation, composition and common-center theorems](Erdos142AffineTransport.lean)

This gives a component bound for a graph on \(M\) cap fibers of equal size \(s\ge2\) in prime-field charts. Suppose all its adjacencies come from affine bijections carrying the full source fiber to the full target fiber. Identify each fiber along a spanning tree of the index graph with a root fiber \(S\). Each remaining transition then belongs to its affine stabilizer. This stabilizer acts by scalar multiplications about a common fixed point, and a noncentral orbit in \(S\) contains a complete multiplicative coset of its scalar subgroup \(G\) after subtraction of that fixed point. Hence \(G\) is \(k\)-AP-free, and Chang's Proposition 2 gives \(|G|=O_k(p^{1-1/(2(k-1))})\). Each connected component has at most \(M|G|\) sites. If \(s=p^{1-o(1)}\), exact component optimization has size \(o(Ms)\). [Chang, *Arithmetic progressions in multiplicative groups of finite fields*, Proposition 2](https://math.ucr.edu/~mcc/paper/158%20rAPNew.pdf)

For partial but nearly complete transports suppose each affine map carries at least \((1-\eta)s\) sites to its target fiber. The inverse has the same loss. If a rooted spanning tree has depth \(L\) and \(4(k-1)(2L+1)\eta<1\), every transition expressed in root coordinates loses fewer than \(s/[4(k-1)]\) sites of \(S\). This follows by composing its two tree paths with the transition and adding their losses. Consequently all of these ambient maps act about one center. After removing that center, the possible adjacency changes are scalar multiplications. If there are \(j=o(\log s)\) distinct such scalars, the preceding random-ball argument in the abelian multiplicative group gives pieces with \(M s^{o(1)}=o(Ms)\) sites and cuts an \(o(1)\) fraction of the edges. The central point itself contributes at most \(M=o(Ms)\) sites. The same argument allows a negligible exceptional family of edges. Cyclic cap fibers and near-complete affine transports are genuine structural hypotheses. Bounded average progression degree in one ordinary interval does not currently give such charts.

## Partial affine maps without a common fixed point

There is another finite partition when the adjacent pairs come from a modest collection of affine maps with arbitrary partial domains. Let \(g_i(x)=a_i x+b_i\) be \(j\ge1\) affine bijections of \(\mathbb F_p\), and \(L\ge2\). There is a random partition of the field into cells of size at most
\[
 M=L^{j+j(L+1)^j}
\]
for which every pair \(x,g_i(x)\) is separated with probability at most \(4/L\).

Choose \(e\) uniformly in \(\{0,\ldots,L-1\}^j\) and put \(a(e)=\prod_i a_i^{e_i}\). Independently, for every site of the list
\[
 \mathcal D=\bigl(b_i/a(e'):\ 1\le i\le j,\ 
                       e'\in\{0,\ldots,L\}^j\bigr)
\]
draw an independent coefficient uniformly from \(\{0,\ldots,L-1\}\). Let \(Z\) be their weighted sum in the field, and \(U\) the random affine bijection \(U(x)=a(e)(x+Z)\). For each \(d\in\mathcal D\), the total variation distance between \(Z+d\) and \(Z\) is at most \(1/L\), by translating its individual coefficient. At an interior value of \(e_i\),
\[
 (g_iU)(x)=a(e+\mathbf e_i)\bigl(x+Z+b_i/a(e+\mathbf e_i)\bigr).
\]
The update of the exponent box loses a \(1/L\) boundary fraction, and the update of \(Z\) costs at most \(1/L\) on its overlap. Thus \(d_{\rm TV}(g_iU,U)\le 2/L\). The support contains at most \(M\) maps.

For each field site \(x\), let \(\nu_x\) be the law of \(U^{-1}x\). If \(y=g_i(x)\), then \(d_{\rm TV}(\nu_x,\nu_y)\le2/L\) by inversion, using the same bound for \(g_i^{-1}U\) and \(U\). For simultaneous sampling take a common denominator \(m\) and assign to \(x\) the candidate set \(\{(z,h):1\le h\le m\nu_x(z)\}\). Order all atoms uniformly at random and give \(x\) the first coordinate \(z\) of its earliest candidate. The chance that two sites pick different atoms is at most twice the total variation distance, since their atom sets both have size \(m\) and overlap in \(m(1-d_{\rm TV})\) atoms. The sites assigned to \(z\) all belong to \(\{V(z):V\in\operatorname{supp}U\}\), proving the cell bound.

Suppose now that, except for \(u\) progressions, the adjacent pairs in every progression in \(B\) are edges of these maps in either orientation. Some partition cuts at most \(u+4(k-1)e/L\) progressions. If \(u=o(R)\), \(e=O(R)\) and \(j=o(\log\log R)\), choose \(L\to\infty\) slowly with \(j\log(2L)=o(\log\log R)\). Then \(M=R^{o(1)}\), and the local component search gives an additive \(o(R)\) certificate. The rational laws have denominator at most \(M\). If the maps are supplied, atom order and radius-free assignments can therefore be sampled or derandomized by conditional expectation in polynomial time in \(p,M\). If the maps are only known to exist, the separator enumeration above still supplies the conditional subexponential search.

More maps can be used when their slopes repeat. With \(s\le j\) distinct slopes the exponent vector needs only \(s\) coordinates. The list of translated coefficients then has at most \(j(L+1)^s\) sites. The cell bound improves to \(L^{s+j(L+1)^s}\). For fixed \(s\) the same conclusion follows for \(j=o(\log R)\), by choosing \(L\) sufficiently slowly. This applies to arbitrary restricted source populations and permits multiple macroscopic affine displacements.

## A source-core test for a drop in the true interval profile

Let \(M\ge N\), \(1\le L\le(k-1)M\), \(m=\lceil L/M\rceil\), and view a subset \(S\subset[0,N)\) modulo \(M\). Peel vertices from its cyclic progression hypergraph while their incidence degree is below \(D\), obtaining a set \(C\) of minimum degree at least \(D\). Count nonzero-step progressions by ordered cyclic starting point and difference. The complement \(S\setminus C\) spans at most \(D(|S|-|C|)\) such progressions, because each of its edges was removed by some peeling step.

Take ordinary sites \(0\le x<L\) for which \(b+x\bmod M\) belongs to \(S\setminus C\). For some phase \(b\) this set \(B\) satisfies
\[
 M|B|\ge L(|S|-|C|),\qquad
 e(B)\le mD(|S|-|C|).
\]
The point count follows by averaging \(b\). A positive ordinary difference \(d\) has \((k-1)d<L\), so \(d<M\). An ordinary progression determines its cyclic start, nonzero difference, and the quotient of its ordinary start by \(M\). These data recover the ordinary progression and the quotient has fewer than \(m+1\) possibilities, namely \(0,\ldots,m-1\). The edge bound therefore holds for every phase, including the dense one. [Finite periodic lift, peeling and source-core alternative](Erdos142SparsePeriodic.lean)

Suppose along given lengths \(r_k(L)\le(1-\epsilon)(L/N)r_k(N)\), with \(L/N\) bounded above and below away from zero and \(L\le(k-1)M\). For \(M/N\le1+\epsilon/8\) and \(|S|\ge(1-\epsilon/8)r_k(N)\), a core of at most \(\epsilon r_k(N)/8\) sites gives
\[
 |B|\ge(1+\epsilon/4)r_k(L)
\]
for \(0<\epsilon<1\), with \(e(B)=O_{k,D,\epsilon}(r_k(L))\) if \(S\) is an interval cap. Thus failure of relative growth gives a sparse superthreshold instance or forces a positive fraction of *each* near-maximizer into a computable high-degree modular core for every fixed \(D\). If near-threshold edge counts divided by \(r_k(L)\) diverge, one may take the degree threshold tending slowly to infinity. This is stronger than obtaining a matching on a fixed fraction of sites.

This implication is robust under arbitrary deletions of a sufficiently small fixed fraction of the original source, since the smaller source still exceeds the required cardinality. On moduli congruent to one modulo \((2(k-1))!\), finitely many ordinary folds detect every cyclic edge. If all these ordinary folds could each be thinned by \(o(r_k(N))\) sites to leave \(O_D(r_k(N))\) ordinary edges, taking the union of their pulled-back deletions would leave \(O_{k,D}(r_k(N))\) cyclic edges. Indeed an ordinary edge has at most two cyclic ordered preimages in a given invertible fold. Combining this with the preceding robust growth alternative forces some ordinary fold to retain a linear-sized core at each prescribed degree under divergent near-threshold supersaturation. [Finite fold detection](Erdos142FoldTransfer.lean)
