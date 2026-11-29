# Progression-supported couplings between interval extremizers

Fix \(k\ge3\) and put \(R=r_k(N)\). The following finite inequalities use every ordinary progression on the specified vertices. They apply to an arbitrary pair of disjoint caps \(X,Y\subset[0,N)\), at every \(N\). Let \(v=|X|+|Y|\), and let \(E\) be the mixed progression hypergraph on \(X\cup Y\). Every one of its edges meets both colors.

## Fixed marginal rules on every progression

For each \(e\in E\), independently prescribe a probability vector \(\pi^e_X\) on \(e\cap X\) and a probability vector \(\pi^e_Y\) on \(e\cap Y\). There exist nonnegative weights \(w_e\) of total at least \(v-R\) such that
\[
 \sum_{e\ni x} w_e\pi_X^e(x)\le1\quad(x\in X),\qquad
 \sum_{e\ni y} w_e\pi_Y^e(y)\le1\quad(y\in Y).
\]
Maximize the total weight subject to these inequalities. A nonnegative dual assignment \(p_x,q_y\) satisfies
\[
 \sum_{x\in e\cap X}\pi_X^e(x)p_x+
 \sum_{y\in e\cap Y}\pi_Y^e(y)q_y\ge1
 \qquad(e\in E).
\]
For uniform \(t\in[0,1]\) retain \(x\) when \(p_x<t\) and \(y\) when \(q_y<1-t\). A retained edge would violate its dual inequality. Consequently the expected number retained is at most \(R\), and it is at least \(v-\sum p-\sum q\). Finite linear-programming duality proves the packing bound. Boundary equalities affect only a finite set of thresholds. Either \(R\) in this argument may be replaced by the actual maximum on \(X\cup Y\).

If both caps are maxima, all site loads equal one. For near-maxima, the total unused capacity on \(X\) is at most \(R-|Y|\), and on \(Y\) it is at most \(R-|X|\). Thus the normalized marginal laws approach the uniform laws whenever the two source cardinalities are \((1-o(1))R\). Taking the uniform distributions on the two color sections makes each real incidence of a vertex contribute weight at least \(w_e/(k-1)\). Taking a Dirac mass at one selected site on each side turns the packing into a bipartite matching problem. The bipartite matching polytope is integral, so **every simultaneous choice of a cross pair on each progression** gives a matching of at least \(v-R\) distinct pairs. Each pair in that matching is supported by its own progression.

The matching conclusion also allows \(X,Y\) to be the two exclusive parts of overlapping caps \(A,A'\), while keeping \(C=A\cap A'\) fixed. Every full progression in \(A\cup A'\) meets both \(X=A\setminus C\) and \(Y=A'\setminus C\). Use \(R-|C|\) as the cap upper bound for any selection joined to \(C\). This gives a matching missing at most \(R-|A|\) sites of \(Y\) and \(R-|A'|\) sites of \(X\).

## Designated sites and controlled remaining witnesses

A second formulation allows the packing to choose one distinguished \(x\in e\cap X\) and \(y\in e\cap Y\). Introduce one nonnegative mass per triple \((e,x,y)\). Bound its use of each distinguished site by one, and its use of any site as an undistinguished witness by \(k-2\). Total feasible mass is again at least \(v-R\).

In this linear program every nonnegative dual assignment \(p,q,g\) satisfies
\[
 p_x+q_y+\sum_{z\in e\setminus\{x,y\}}g_z\ge1
 \qquad(e\in E,\ x\in e\cap X,\ y\in e\cap Y).
\]
Retain \(x\) when \(p_x+(k-2)g_x<t\) and \(y\) when \(q_y+(k-2)g_y<1-t\). If an edge were retained, take \(x,y\) with maximum \(g\) on their respective sides of that edge. The remaining sum is at most \((k-2)(g_x+g_y)\), contradicting the dual constraint. Averaging proves \(\sum p+\sum q+(k-2)\sum g\ge v-R\). The integer, common-denominator form of this dual inequality and the full real-valued prescribed-marginal packing above have Lean proofs. Rational linear-programming duality supplies the packing. [Finite threshold theorem](Erdos142CapExchange.lean)

For \(k=3\), the one remaining witness has load at most one at each site, while the two distinguished marginals can be exactly uniform when the caps are maxima. This controls how often the matched pairs can reuse the same third site.

## Short translations of a single near-maximum

If \(A\) is a near-maximum, choose \(H=\lceil\sqrt{N R}\rceil\). There is \(1\le t\le H\) such that \(|A\cap(A+t)|\le |A|^2/H=o(R)\), by counting ordered pairs over the \(H\) positive shifts. Also \(H=o(N)\), and translating then intersecting with \([0,N)\) loses at most \(r_k(H)=o(R)\). Removing the intersection gives two disjoint \((1-o(1))R\)-site caps on which the preceding transport applies. After subtracting \(t\) on the second color, both distinguished marginals are asymptotically uniform on the *same* source \(A\). The witnesses come from actual mixed progressions in the original interval. More generally, arbitrary erasures of \(o(N)\) sites permit disjoint near-maxima throughout the interval. [Finite erasure and packing](Erdos142Erasure.lean)

For every given positive \(t\), a run of consecutive \(t\)-steps in \(A\) has length at most \(k-1\). Thus \(|A\cup(A+t)|\ge(1+1/(k-1))|A|\). Cutting off the portion above \(N-1\) costs at most \(r_k(t)\). Consequently every \(t=o(N)\) gives a superthreshold set in the same original interval, containing \(A\). For an actual maximizer, a bounded-linear progression count in even one such union would violate sharp unweighted counting along that subsequence, by the finite entropy gain for a sparse union with many extras. On lengths where the unweighted count is sharp, every near-maximizer therefore has a superlinear number of progression incidences in each such union, uniformly for \(|A|=(1-o(1))R\) and all \(t\) up to any specified \(o(N)\). A bounded-size list of known shift patterns describes these as integer defect equations on the source. [Sparse-union entropy inequality](Erdos142SparseSupersaturation.md)

The transport constraints hold for each near-maximal pair, including at exceptional lengths. They permit different joint distributions for different prescribed marginal rules. A common distribution forcing additional control on the arithmetic position of the witnesses would be needed for a new conclusion about \(r_k(2N)/r_k(N)\).

## Progressions in a bounded list of short translates

Here is an all-length consequence for a cap of size at least a fixed positive fraction of the maximum. Write \(a=|A|\ge cR\) and fix \(C>0\). There are constants \(m=m(k,c,C)\) and \(\xi>0\) with the following property. For all but \(O_{k,c,C}(a)\) positive integers \(t\le N/(4km)\), there is a set of at most \(k-1\) shifts of the form \(jt\), \(0\le j\le 2km\), such that their union contains more than \(Ca\) ordinary nonconstant progressions. The same shifts work after **every** deletion of up to \(\xi a\) points from the source \(A\). For \(k=3\), translating the union back gives precisely \(A'\cup(A'+ht)\) for some \(1\le h\le 2(m-1)\), where \(A'\) is the source after deletion. In any permitted shift window of length \(H\gg a\), the proportion of exceptional bases tends to zero for fixed parameters.

To count exceptions put \(S_t=\sum_{0\le i<j<m}|(A+it)\cap(A+jt)|\). For each ordered pair \(i<j\), the sum over all positive \(t\) is at most \(a(a-1)/2\), because each unordered source pair determines at most one such \(t\). At most \(m a\) bases have \(S_t>ma/4\). Fix any other base. For every \(A'\subset A\) of size at least \(3a/4\), the set \(B=\bigcup_{i<m}(A'+it)\) has size at least \(ma/2\) by the first two terms of inclusion-exclusion.

Each progression in \(B\) has some representation \(x_j+i_jt=u+jd\), with \(x_j\in A'\) and \(0\le i_j<m\). Remove the affine part of the color indices by setting \(n_j=i_j-i_0-j(i_1-i_0)\). Then \(n_0=n_1=0\), \(|n_j|\le km\), and there are at most \(P=(2km+1)^{k-2}\) residual words. Put \(L=km\). The sites \(y_j=x_j+(L+n_j)t\) form an ordinary progression of signed difference \(d-(i_1-i_0)t\) in \(V_n(A')=\bigcup_{j<k}(A'+(L+n_j)t)\). This union uses at most \(k-1\) shifts. For each complete color word, a nonconstant normalized progression and an orientation determine the original progression, while at most \(a\) constant normalized progressions occur because \(y_0\in A'+Lt\). Thus
\[
 e_k(B)\le m^k\left(2\max_n e_k(V_n(A'))+a\right).
\]
For three terms the sole residual is \(n_2=i_2-2i_1+i_0\), giving the sharper bound \(|n_2|\le2(m-1)\).

Suppose every residual word admits a deletion of at most \(a/(4P)\) source sites bringing its count down to \(Ca\). Remove all these deletions to form \(A'\), so \(|A'|\ge3a/4\). With \(D=\lceil2(2C+1)m^{k-1}\rceil\), the counting inequality gives \(e_k(B)\le D|B|\). Sparse extraction produces a genuine cap of size at least \(7|B|r_k(D)/(128D)\) inside \(B\subset[0,2N)\). Splitting this interval in two bounds that size by \(2R\). Hence
\[
 m\le \frac{512}{7c}\frac{D}{r_k(D)}.
\]
The elementary Behrend bound gives \(D/r_k(D)\le \exp(O(\sqrt{\log D}))\) for every \(k\ge3\). Taking \(m\) large enough contradicts the inequality. One can take \(m\le\exp(O_{k,c}(\sqrt{\log(2+C)}+1))\) and \(\xi=1/(4P)\), by increasing the constant in this choice. [Sparse extraction](Erdos142SparseExtraction.lean)

For the surviving word, the projected source supports of its progressions have a matching of at least \(\xi a/k\) disjoint supports by greedy deletion. A slightly stronger statement includes any prescribed maximum degree threshold \(D_0\). Apply the proof with \(C=kD_0+1\). After each source erasure of up to \(\xi a\), the translate union still has a nonempty subhypergraph of minimum degree at least \(D_0\), because peeling vertices of degree less than \(D_0\) could delete at most \((k-1)aD_0\) progressions if no such subhypergraph survived. This locates robust supersaturation in some bounded dilation of almost every base. The dilation and the exceptional bases may depend on the cap and the parameters.

## Every nonzero base dilation

A multiplicity argument removes the exceptional bases in the preceding statement. Fix a weak positive integer step \(t\), with \(N+mt\le2N\). The parameter \(m\) can still be chosen independently of the interval and the step. Its relation to the target count now uses Szemerédi's theorem.

As before, suppose that every residual word admitted a small erasure, combine all of those erasures and write \(A'\) for the remainder. Define
\[
 b=r_k(m),\qquad Q=m/b,\qquad
 \nu(z)=\#\{0\le i<m:z-it\in A'\}.
\]
The indices counted by \(\nu(z)\) form a \(k\)-cap. Indeed, a nonconstant progression among them would reverse to an ordinary progression in \(A'\), because \(t>0\). Thus \(\nu(z)\le b\) at every site and \(\sum_z\nu(z)=m|A'|\).

Choose each site \(z\) independently with probability \(\nu(z)/b\), and write \(V\) for the resulting random set. Its expected size is \(Q|A'|\). Each nonconstant progression consists of \(k\) distinct sites, so its probability of being retained is its number of color representations divided by \(b^k\). For every complete word there are at most \(2Ca+(k-1)a\) signed normalized progressions, including constants. Consequently
\[
 \mathbb E e_k(V)\le (2C+k-1)Q^k a.
\]
With \(D=\lceil4(2C+k-1)Q^{k-1}\rceil\), there is a realization satisfying \(|V|-e_k(V)/D\ge Qa/2\), since \(|A'|\ge3a/4\). In particular \(|V|\ge Qa/2\) and \(e_k(V)\le D|V|\). Sparse extraction in \([0,2N)\) now gives
\[
 Q\le\frac{512}{7c}\,\frac{D}{r_k(D)}.
\]
The right-hand side is at most \(\exp(O_{k,c}(\sqrt{\log(2+C)+\log Q}+1))\). Choose \(Q\) so its logarithm exceeds a sufficiently large constant times \(1+\sqrt{\log(2+C)}\). Szemerédi's theorem gives \(m/r_k(m)\to\infty\), so such an \(m\) exists. Choosing the first one to cross a specified threshold changes the ratio by at most one. This proves the robust conclusion for **every** permitted positive \(t\), in particular \(t=1\). The multiplier or the word may depend on that base. The source erasure guarantee and the conversion to disjoint source supports and high-minimum-degree subhypergraphs are the same as above. The better elementary bound on \(m\) in the preceding section applies away from its specified exceptional bases.

The formal all-base theorem uses the integer fraction \(1/(4m^k)\) for the source erasure budget by indexing all complete words. The smaller list of distinct residual words gives the stronger \(1/[4(2km+1)^{k-2}]\) fraction in the argument above. The three-term specialization counts positive ordinary progressions on the actual finite subset of \([0,n+ht)\). The formalization also proves the finite multilinear rounding inequality on arbitrary hypergraphs. [Universal translate theorem](Erdos142UniversalTranslate.lean) · [Color-word counting](Erdos142TranslateWords.lean) · [Weighted extraction](Erdos142WeightedExtraction.lean)

For three terms, the same robust shifts have positive density along every initial arithmetic progression of shift sizes. If \(2mLt\le n\), apply the theorem at \(it\) for \(1\le i\le L\), and write the resulting shift as \(ih_i t\). Each product has at most \(2m\) preimages because the cofactor \(h_i\) lies in \([1,2m]\). Thus a set \(G\subset[1,2mL]\) of size at least \(L/(2m)\) has the stated robust progression count at every shift \(qt\) with \(q\in G\). [Finite density theorem](Erdos142UniversalTranslate.lean)
