# Recovering a sparse progression leaf using joint choices on matched sites

Let \(r=r_3(N)\). Suppose \(V\subset[0,N)\) contains a cap \(A\) of size \(r-o(r)\), has \(v=O(r)\) sites and has \(O(r)\) ascending three-term progressions. The construction below gives a deterministic list of \(2^{o(r)}\) candidates. Each candidate returns a genuine cap. A failure by a fixed positive fraction forces two disjoint cap populations with nearly equal Fourier coefficients and a large nonlinear error on progressions crossing between different blocks.

## An auxiliary-site test

Choose \(s,t\ne0\) in a prime group of order \(P\in(2N,4N]\). Independently take a Bernoulli-\(p\) subset \(B\subset A\) and a random set \(J\) of auxiliary sites with independent inclusion probabilities \(q_z\). Delete \(x\in V\) when \(sx+tb\in J\) for at least one \(b\in B\). The exact probability of retaining \(x\) is
\[
                  \prod_{a\in A}(1-pq_{sx+ta}).
\]
For fixed \(x\), different anchors \(a\) give different auxiliary sites, so the tests are independent. The expected loss from \(A\) is at most \(p\sum_{a,b\in A}q_{sa+tb}\). Each exterior target survives with probability at most \(\exp(-p\sum_{a\in A}q_{sx+ta})\). The product includes diagonal pairs. Choosing \((s,t)=(2,-1)\) tests an extrapolate and \((s,t)=(1,1)\) tests a doubled midpoint. Neither the test nor its proof imposes progression constraints on the auxiliary sites. If both expected errors are \(o(r)\) and the fingerprints can be listed in subexponential work, a maximal progression matching in the retained host recovers a near-maximal cap. Each edge in that matching uses a distinct retained outsider.

## Learning joint choices on a matching

Erase sites of progression degree greater than \(\Delta\). Their number is at most \(3e(V)/\Delta\). A constant \(\Delta\) suffices for a prescribed relative trimming loss at fixed leaf bounds. Now let \(A\) denote the surviving true cap. Partition the surviving sites into public blocks of width at most \(w\). For example, take the edges of a maximal disjoint progression matching and the unmatched singletons, giving \(w=3\). In each block \(b\), the states \(K_b\) are its genuinely progression-free subsets. Start from the uniform state law \(p_b\). Write \(a_b=A\cap b\) for the target state.

For an observation \(h_b(s)\in[-1,1]\) with mean \(\bar h_b\) under the current \(p_b\), use the update
\[
    p'_b(s)=p_b(s)\frac{1+\eta h_b(s)}{1+\eta\bar h_b},
                    \qquad 0<\eta\le1/2 .
\]
The laws remain positive and normalized. The increase in \(\sum_b\log p_b(a_b)\) is at least
\[
      \eta\sum_b\big(h_b(a_b)-\bar h_b\big)-2\eta^2\#\{b\}.
\]
Indeed \(1-(1+u)^{-1}\le\log(1+u)\le u\), giving \(u-2u^2\le\log(1+u)\) when \(|u|\le1/2\). The initial log probability is at least \(-v\log 2\) and the final value is at most zero. Whenever an absolute observation error exceeds \(3\eta v\), choose its sign to make the discrepancy positive. This can happen fewer than \(1+\log(2)/\eta^2\) times. Enumerating all paths of this length therefore produces a candidate calibrated on its entire menu, including observations recomputed from that candidate. [Kernel-checked update and joint-state calibration](Erdos142MixedDecoder.lean)

Include both signs of the occupied-site count in a block and its sine and cosine sums at each frequency of \(\mathbb Z/P\mathbb Z\), divided by \(w\). Write \(g(x)=\Pr(x\in s_b)\) and \(u=1_A-g\), extending both functions by zero outside the leaf. The calibrated candidate satisfies
\[
       |\textstyle\sum u|\ll w\eta v,\qquad
       \max_\xi|\widehat u(\xi)|\ll w\eta v .
\]
The Fourier transform is unnormalized. On growing leaves with \(v>\log^6(N+2)\), take dyadic \(\eta\asymp\log^2(N+2)/\sqrt v\). Shorter leaves can be enumerated directly. For a menu of \(O(N)\) observations the logarithm of the number of paths is \(O(v/\log^3 N)\). Each observation can be rounded to a dyadic grid of mesh at most \(\eta/10\), changing its calibration error by \(O(\eta v)\). The unnormalized state weights are then products of \(O(\eta^{-2})\) rational factors of polynomial bit length. For bounded \(w\), each update is computable in polynomial time.

## What remains after rounding

For a crossing progression \(e\), write \(G_b(e)=\Pr(e\cap b\subset s_b)\) on each block it meets. Its probability under independent block choices is the product of their \(G_b(e)\). Let \(L\) be the sum of these products. All within-block progressions are already excluded. The candidate returns a cap of size at least \(\sum_x g(x)-L\) by choosing block states by conditional expectation for occupied cardinality minus surviving progressions, then deleting one site per surviving progression.

Add to the menu the following signed pair of observations, using only crossing progressions:
\[
 h_b(s)=\frac1{w\Delta}\sum_{e:e\cap b\ne\varnothing}
  1_{e\cap b\subset s}\!
  \prod_{c\ne b:e\cap c\ne\varnothing}G_c(e),\qquad -h_b(s).
\]
The absolute values are at most one. Put \(D_b(e)=1_{e\cap b\subset a_b}-G_b(e)\). Expanding the true progression count gives a linear error, a quadratic sum \(Q\) of terms using exactly two \(D\)'s, and a cubic sum \(C\) using three. The linear error is precisely \(w\Delta\) times the last observation's discrepancy. Edges meeting two blocks contribute just one quadratic term. The true count is zero, so
\[
                  L-O(w\Delta\eta v)\le |Q|+|C|.
\]
If the decoder misses the surviving optimum by \(\epsilon r\), it follows that \(L\ge\epsilon r-O(w\eta v)\) and \(|Q|+|C|\gg\epsilon r\), provided the displayed errors are \(o(r)\). Disjoint progression edges handled inside matching blocks make zero contribution. The formulas hold for each prescribed bounded-width partition. [Kernel-checked nonlinear witness](Erdos142MixedDecoder.lean)

For the constructive sparse-container family choose its threshold \(D=\lceil\log\log(N+16)\rceil\). The number of leaves is \(2^{o(r)}\operatorname{poly}(N)\), \(v/r\le\exp(O((1+\log D)^{1/2}))\), and \(e(V)\le Dv\). Trimming at \(\Delta=\lceil\log^2(N+2)\rceil\) costs \(o(r)\), and both calibration errors remain \(o(r)\). Taking the largest output produces an independently computable lower bound at every length in \(2^{o(r)}\operatorname{poly}(N)\) work. On any sequence where one surviving near-maximum leaf has \(Q,C=o(r)\) for a calibrated candidate relative to its true cap, this lower bound is a relative equivalent. Controlling these nonlinear terms at all lengths remains open. [Sparse-container work bound](Erdos142SparseSupersaturation.md)

## Matching two actual cap populations in every direction

Fix the sparse-leaf constants, \(w,\Delta\) and a positive failure fraction \(\epsilon\). A failure as above gives disjoint cap sets \(U\subset A\), \(Y\subset V\setminus A\), each of size \(\gg_{\epsilon,\Delta,w}r\), with
\[
          \max_\xi|\widehat{1_U-1_Y}(\xi)|
               \ll_{\epsilon,\Delta,w}\sqrt r\log^2(N+2).
\]
Indeed \(L\le\Delta\sum_{x\notin A}g(x)\). Each crossing edge has a true exterior site, and its predicted probability is at most that site's marginal. The positive and negative parts of \(u\) thus both have linear mass, as their difference is \(O(w\eta v)\).

Form the graph joining every pair in one progression of \(V\), then take its square, of maximum degree \(D_0=O(\Delta^2)\). Give each vertex an independent continuous priority. Keep \(x\) if it is the strict local minimum and an independent thinning succeeds with probability \((\deg(x)+1)|u(x)|/(D_0+1)\). Its marginal is exactly \(|u(x)|/(D_0+1)\). Split the selected sites into \(U,Y\) by the sign of \(u\). Their union is independent in the square graph. Every progression on \(V\) therefore uses at most one selected site, and two selected sites have disjoint neighborhoods in the original graph. Changing one priority affects at most \(D_0+1\) sites. The bounded-differences inequality applied at the \(P\) frequencies gives simultaneous real and imaginary discrepancies \(O_{\Delta}(\sqrt{v\log N})\) about their means. The same estimate applied separately to the two cardinalities ensures both remain linear. Trimming the larger set to equalize their sizes changes the Fourier bound by at most its existing zero-frequency error.

Put \(\theta=\max_\xi|\widehat{1_U-1_Y}(\xi)|\). For **every** nonempty offset set \(H\subset\mathbb Z/P\mathbb Z\), the bipartite graph on \(U,Y\) joining differences in \(H-H\) has a matching leaving at most \(\lceil\theta\sqrt{P/|H|}\rceil\) sites of \(U\) unmatched. For \(W\subset U\), put \(T=W+H\). The total \(U\times H\) sum count on \(T\) is at least \(|W||H|\). Every pair from \(Y\times H\) with sum there uses a neighbor of \(W\), so that count is at most \(|N(W)||H|\). By Parseval and Cauchy–Schwarz their discrepancy on \(T\) is at most \(\theta\sqrt{|H||T|}\). Hall's theorem with dummy vertices gives the claim. [Kernel-checked Fourier cut and offset matching](Erdos142MixedDecoder.lean)

If \(|H|/((N/r)\log^4 N)\to\infty\), these matchings cover a \(1-o(1)\) fraction. Taking \(H\) consecutive gives small spatial displacements in the cyclic group. Taking any nonzero modular dilation gives the same estimate in that direction. The matchings can depend on \(H\). Establishing whether they support exchanges compatible with the rest of \(A\) would require an additional argument.

The same two populations can be made indistinguishable after any prescribed polynomial-size family of permutations of the ambient residues. Add the real and imaginary parts of each pulled-back character to the feature menu. The logarithmic path cost changes by a constant factor. One may also restrict each character to a class of any prescribed polynomial-size family of partitions. For a partition with \(J\) classes, apply the Hall estimate in each class and unite the disjoint matchings. The resulting deficiency is at most \(J\lceil\theta\sqrt{P/|H|}\rceil\), and matched sites have the same class. Bounded graph-neighborhood types at any fixed radius are one permissible partition for bounded \(\Delta\).

There is a consequence for progressions formed entirely from the true cap. At most \(r-|A|\) of the selected exterior sites can have no private completion in \(A\). All individually addable members of \(Y\) can be added together, since no progression in \(V\) contains two of them. For every other \(y\) fix a pair \(b_y,c_y\in A\) making a progression with \(y\). These pairs are disjoint from one another and from \(U\) by the squared-graph independence. For every offset set \(H\), replace each matched \(y\) in these fixed triples by its partner \(x\in U\). The resulting triples are vertex-disjoint inside \(A\). Their nonzero midpoint defects belong to \(\pm(H-H)\) or \(\pm2(H-H)\) modulo \(P\), according to the replaced site's role. The defect is nonzero because \(x\ne y\) and \(P>2\). At least \(|Y|-(r-|A|)-\lceil\theta\sqrt{P/|H|}\rceil\) of the same fixed completion pairs are used, for every \(H\). For an initially bounded-degree leaf containing an \(o(r)\)-near maximum, this covers all but \(o(r)\) pairs at the stated offset scale. When a preliminary degree trimming was used, its actual loss is included in \(r-|A|\).

## Smaller offsets at fixed sparse-leaf bounds

The matching threshold for *all* offset sets improves to
\[
      |H|\ \gg\ (N/r)\log(2N/r)\log\!\bigl(2+\log(2N/r)\bigr)
\]
where the ratio tends to infinity. Run an additional decoder restricted to static Fourier observations. Give the square of the pair graph a proper coloring in \(O_\Delta(1)\) colors, and include the characters restricted to each color. Write \(L_0=\log(2P/v)\) and \(W=L_0\log(2+L_0)\). Choose dyadic \(\eta\asymp\sqrt{W/v}\). On a potentially extremal leaf \(v\asymp r=N^{1-o(1)}\) and \(L_0\to\infty\).

Multiplicative updates using static observations commute, including the per-block normalizations. With an alphabet of \(M=O_\Delta(P)\) signed observations, it suffices to enumerate multisets of at most \(T=O(v/W)\) updates. The log work is \(O(T\log(e(M+T)/T))=O_\Delta(v/\log(2+L_0))=o(r)\). This gives count and Fourier calibration to error \(O_w(\sqrt{vW})\) in each color. When this decoder misses the optimum by a fixed fraction, the earlier argument gives linear negative residual mass. Some color has linear negative and positive masses. Its entire population is already independent in the square graph.

In that color round the positive and negative weights independently, keeping cardinality and all sine and cosine totals within \(O(\sqrt{r\log(2P/r)})\). To see this, begin with the fractional weight vector rescaled into \([-1,1]\). For \(n\) unfixed coordinates and \(m=O(P)\) bounded linear forms, the Lovett–Meka partial-coloring lemma fixes at least half the coordinates to within any prescribed \(\delta>0\) of the boundary and adds \(O(\sqrt{n\log(2m/n)})\) discrepancy to each form. Apply it at successive half-sizes and take \(\delta\le v^{-2}\) before snapping to the boundary. The sum of discrepancies has the same order as its first bound, and snapping adds \(O(1)\). The positive and negative supports each have size comparable to \(r\). Include the constant form. After equalizing the two sizes, \(\theta=O_{\epsilon,\Delta,w}(\sqrt{rW})\). The Hall estimate now gives the claimed offset threshold. This stronger rounding and the multiset enumeration are paper arguments. [Lovett and Meka, Theorem 4 and Section 6](https://arxiv.org/pdf/1203.5747)

## Prescribed directions at the mean spacing

For any specified family of \(J\) nonzero directions modulo \(P\), a separate finite decoder works with cell width \(h=\lceil w_0P/v\rceil\), where \(w_0\to\infty\) as slowly as desired. Use \(w_0\le v\). The source populations in the conclusion below are the same for all \(J\) directions. The estimator and the populations may depend on the family of directions.

In each direction, divide the cyclic ordering into consecutive intervals of \(h\) sites, with one possible shorter interval. Refine by the square-graph coloring. At fixed \(\Delta\), each partition has \(M=O_\Delta(v/w_0+1)\) cells. For each partition guess all the counts of the original \(A\) in its cells. There are at most \({v+M\choose M}\) choices, since the sum of the nonnegative counts is at most \(v\). The logarithm of the number of joint profiles is
\[
                   O_\Delta\!\left(J(v/w_0+1)\log(e w_0)\right).
\]
In particular, for \(w_0=o(v)\) and \(J=o(w_0/\log(e w_0))\) this is \(o(r)\) on a potentially extremal bounded-degree leaf.

For each guessed profile find a feasible collection of block probabilities by rational linear programming. Impose normalization and nonnegativity at every block and require the implied single-site marginals to sum to the guessed counts in every cell. There are \(O_w(v)\) variables. The genuine profile is feasible by the point masses on \(A\cap b\). Use any feasible solution and the same independent-block conditional-expectation rounding. On the genuine profile \(\sum g=|A|\). If the result loses \(\epsilon r\), the negative residual mass is at least \(\epsilon r/\Delta\). The positive and negative masses agree on **every cell**. In some square color they are both linear.

Round the two signed masses within this color, retaining the target support of each sign. To bound all cell discrepancies, give each column one signed unit entry in its cell in each of the \(J\) partitions and one extra entry tracking its own sign's total. Each column has at most \(J+1\) nonzero entries. For a fractional vector in \([0,1]^n\), keep exact the current sums in all rows having more than \(J+1\) fractional coordinates. There are fewer such rows than fractional coordinates by double counting. Move along a null vector until some coordinate reaches a boundary, then repeat. Once a row is dropped, all its subsequent change from its original sum is at most \(J+1\), since only those still fractional can change. The rounded positive and negative populations thus differ by at most \(J+1\) in each cell, and each has linear size. If desired, trim \(O(J)\) sites to equalize their total sizes. This affects the sum of cell deficits by at most \(O(J)\) in any one partition.

Match within cells. For each direction separately the number of unmatched sites is \(O_\Delta(J(v/w_0+1))=o(r)\), and each matched displacement is less than \(h\) steps along that cyclic direction. The common color keeps all selected sites mutually separated in the original pair graph. Thus the same fixed, disjoint completion pairs from the previous section serve all prescribed directions, up to the loss \(r-|A|\) for individually addable sites. The proof applies to other public partitions with the same cell budget and gives matches within their cells. It supplies no guarantee of simultaneous matching in the intersection of several partitions.

## A shared private blocker can have arbitrarily many alternatives

For every \(d\ge2\) there is an integer leaf with a true maximum \(A\) and \(d\) exterior sites, each of which has exactly one private completion in \(A\), all through the same old site. Thus a bound on the number of such alternatives per old site needs an additional hypothesis.

Take the standard basis \(e_i\) of \(\mathbb Z^d\), and set
\[
 v_i=2e_i,\qquad y_i=-2e_i,\qquad w_{ij}=-e_i-e_j\quad(i<j).
\]
Let \(A=\{0\}\cup\{v_i\}\cup\{w_{ij}\}\) and \(V=A\cup\{y_i\}\). The coordinate sums in \(A\) are \(0,2,-2\). Each nonzero level is free of nonconstant three-term progressions because in each coordinate its sites take only two possible values. A triple spanning levels would have midpoint zero and opposite endpoints, which \(A\) does not contain.

Adding \(y_i\) creates the triple \(y_i,0,v_i\). On level \(-2\), \(y_i\) cannot be the midpoint of two old sites because its \(i\)-th coordinate is \(-2\) and theirs are at least \(-1\). Nor can an old \(w\) be the midpoint between \(y_i\) and another old site on that level: \(2w-y_i\) is coordinatewise even, whereas every \(w_{j\ell}\) has odd coordinates. Thus the indicated private completion is unique.

For any cap \(S\subset V\) write \(J=\{i:y_i\in S\}\). If \(0\in S\), it omits \(v_i\) for all \(i\in J\). If \(0\notin S\), it also omits \(w_{ij}\) for every pair in \(J\), since \(y_i+y_j=2w_{ij}\). In this case it omits at least \(1+\binom{|J|}{2}\ge |J|\) old sites. Hence \(A\) is a maximum in \(V\). Translate each coordinate by two and encode in radix nine. The resulting digits range from zero to four, so adding two digit vectors has no carries and the encoding preserves and reflects midpoint equations. This is a finite leaf example. Its relationship to the unrestricted interval extremum is undetermined.
