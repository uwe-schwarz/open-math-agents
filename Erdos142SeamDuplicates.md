# Duplicating sites of an interval extremizer across a movable cut

Let \(A\subset[0,N)\) be a \(k\)-term cap. Cut it at \(a\), writing \(L=A\cap[0,a)\) and \(R=A\cap[a,N)\). Suppose \(a\le t\), \(a\le N\), and \(N\le a+t\). Move \(R\) to \(R+t\). Every source site survives. The following subset of \(R\) can simultaneously be duplicated at its original positions:
\[
 M=\{y\in R:y+N<2a+t,\ 2y\notin t+L+R\}.
\]
Consequently \(|A|+|M|\le r_k(N+t)\). Two sites of the shifted right part cannot form a crossing three-term segment with a retained near site, by the bound on \(y+N\). A crossing midpoint in the near part must lie in \(M\); its near endpoint must lie in \(L\), and the doubled midpoint would lie in \(t+L+R\). Every crossing \(k\)-term progression would have such a three-term segment. The finite theorem also permits independent input caps on the two sides, assuming only that \(L\cup M\) is a cap and the far input \(R\) is a cap. [Independent-cap insertion and exact full-source inequality](Erdos142SeamDuplicates.lean)

## The central half and the paired sites

Write a three-term cap on \([0,2H)\) as \(S_0\cup(H+S_1)\) with \(S_0,S_1\subset[0,H)\). Put \(D=S_0\cap S_1\). The three output rows at heights \(0,1,3\) may contain respectively
\[
 S_0,\qquad P=\{y\in S_1:2y\notin S_0+S_1+H\},\qquad S_1.
\]
Thus \(r_3(4H)\ge |A|+|P|\). Every site of \(A\), including every base label occurring in only one of its two rows, is retained. The set \(P\) contains all \(y\in S_1\) with \(2y<H\), and every site of \(D\). For a double label \(y\), an equation \(2y=x+z+H\) with \(x\in S_0,z\in S_1\) would be a nonconstant progression in \(A\). In particular \(r_3(4H)\ge |A|+|D|\).

If the source length is \(4n\), reflecting it gives a second inequality. In the two inequalities combined, every site in the central half is counted as a possible duplicate. Each pair of original sites at separation \(2n\) also contributes its member outside that central half. Precisely,
\[
 2r_3(8n)\ \ge\ 2|A|+|A\cap[n,3n)|+
  |\{x\in A:x<2n,\ x+2n\in A\}|.
\]
These statements apply to each true extremizer. They give increased growth when it has a sufficiently large population in the stated sets. They do not guarantee a positive fraction of pairs at half-interval separation. [Verified half-row and two-orientation inequalities](Erdos142SeamDuplicates.lean)

## Combining displacement classes

For the original site \(y\in[H,2H)\) and a potential far endpoint with original coordinate \(w\in[H,2H)\), a direction \(q\in\mathbb Z\) certifies the pair if both \(b=y-H-q\) and \(c=w-2q\) belong to \(A\) and \(b\ne c\). Indeed any obstructing near endpoint \(x\) would satisfy \(x+c=2b\) in the original cap. For each \(y\) the direction may depend on \(w\). The sets of far endpoints certified by several directions can cover disjoint parts of the far cap. Every distinct \(y\) so certified for all far endpoints may be added at once, alongside the geometrically protected quarter. [Verified multiple-direction insertion](Erdos142SeamDuplicates.lean)

There is a precise dependence between these certificates. Put \(x=2(y-H)-w\). Without a restriction on \(q\), the substitution \(q=y-H-b\) identifies the return directions with \(\{b\in A:2b-x\in A,\ b\ne x\}\). All pairs \((y,w)\) giving the same \(x\) therefore have the same unrestricted return count. Every actual source site \(x\in A\) has zero such nondegenerate returns. Independent estimates for different directions cannot be multiplied solely from the number of directions tested. [Verified unrestricted-return identity](Erdos142SeamDuplicates.lean)

More generally take any candidate subfamily \(W\subset H+S_1\) in the original coordinates. Form a bipartite graph on the original left and right endpoints. Join \(x\in S_0\) to \(w\in H+S_1\) if \(x+w+2H=2y\) for some \(y\in W\). For every vertex cover having parts \(X,Z\),
\[
 |A|+|W|\le r_3(4H)+|X|+|Z|.
\]
Delete the cover from the endpoint rows and put all candidates of \(W\) in the middle row. If a deleted far endpoint is itself a candidate, its middle copy may still be included. Thus a small improvement above \(|A|\) forces a large vertex cover for every large candidate set. By König's theorem this means a matching of the same size in the endpoint graph; matched pairs may share the candidate midpoint. The growth question requires a way to choose the input caps and control these endpoint covers. [Verified endpoint cover inequality](Erdos142SeamDuplicates.lean)

## Moving the cut and moving a source

There are flat lengths at which two genuinely near-maximal caps glue poorly. In the backward-gluing construction they come from two long source charts defined on both sides of the cut. For a fixed matching of \(\gamma r_3(L)\) crossing triples, discard those touching the interval of radius \(\eta L\) around the cut in either chart. There are at most \(2r_3(2\lceil\eta L\rceil+1)\) of these because the triples are disjoint. Choose \(\eta>0\) sufficiently small and respect the original window margins. The remaining matching survives **every** cut in that interval while both charts stay fixed. The two variable-width restrictions remain \((1-o(1))\)-maximizers by the spatial uniformity at these lengths. A fixed combination of orientation, residue parity and macroscopic distance bins can be selected first by pigeonhole, reducing the permissible \(\eta\). This conclusion is a paper consequence of the original matching. [Backward-gluing construction](Erdos142BackwardGluing.md)

Moving a whole source changes its sites. The positive-density set of incompatible right displacements from the same construction contains arbitrarily long arithmetic progressions of displacements of bounded step for each prescribed length: partition a long interval into sufficiently large fixed blocks and use the finite density form of Szemerédi's theorem on a dense block. The same pigeonhole argument fixes the orientation and the distance and parity bins. Intersecting the finitely many right input windows costs at most the size of their two bounded end collars. This produces one genuinely near-maximal pair with an arithmetic progression of incompatible microscopic translations. The step need not be one. The original construction also supplies a compatible pair at the same scale, which is the distinction that remains for unrestricted doubling.

## Simultaneous gains on the two inner rows

For any integer \(0\le C\le H\), keep all of \(S_0,S_1\) at output heights zero and three. At height one put the sites \(p\in S_1\) with \(p<C\) and either \(p\in S_0\) or \(2p<C\). At height two put the sites \(q\in S_0\) with \(C\le q\) and either \(q\in S_1\) or \(H+C\le2q\). The resulting bound is
\[
 r_3(4H)\ge |A|+|D|
   +|\{p\in S_1\setminus S_0:2p<C\}|
   +|\{q\in S_0\setminus S_1:H+C\le2q\}|.
\]
All singleton source sites survive. For every paired coordinate, precisely one of its two original sites receives an extra copy. Two classes of unpaired sites also contribute simultaneously. Averaging over the integer cuts \(C=1,\ldots,H\) gives the exact inequality
\[
 H r_3(4H)\ge H(|A|+|D|)
   +\sum_{p\in S_1\setminus S_0}(H-2p)_+
   +\sum_{q\in S_0\setminus S_1}(2q-H)_+ .
\]
In the first sum, exactly \((H-2p)_+\) cuts protect that site. In the second sum the corresponding number is \((2q-H)_+\). [Finite packing and averaged extremizer inequality](Erdos142SeamDuplicates.lean)

### Removing the common cut

Write \(S=S_0,T=S_1\). Keep every site in the outside rows. The inside rows may now contain arbitrary \(P\subseteq T\) and \(Q\subseteq S\). First discard from the candidates those \(p\) with \(2p\in H+S+T\), and those \(q\) with \(H+2q\in S+T\). Call the surviving pools \(P_*,Q_*\). Join \(p\in P_*\) to \(q\in Q_*\) if either \(s+q=2p\) for some \(s\in S\), or \(p+t=2q\) for some \(t\in T\). The four rows form an ordinary cap exactly when their inner entries belong to the surviving pools and span no edge. To check this, the bottom two rows form a subset of the input cap, and the top two form a translated subset. A mixed midpoint at height one or two yields one of the equations just listed. If both endpoints are themselves inner entries, interchanging their roles allows the corresponding outer copies to serve as endpoints for the same obstruction. Conversely each equation gives a nonconstant ordinary progression in the output. [Verified exact classification and vertex-cover estimate](Erdos142SeamGraph.lean)

The largest possible gain within this four-row construction consequently equals
\[
 |P_*|+|Q_*|-\nu(G),
\]
where \(\nu(G)\) is the size of a maximum bipartite matching. The exact independent-set criterion and the estimate for every vertex cover are formalized. The displayed matching formulation uses the finite bipartite matching theorem.

There is a precise limit on the method. Each compatible choice yields the ordinary integer set \(B=Q\cup(H+P)\), and the output contains both \(B\) and \(2H+B\). For any \(B\subset[0,m)\), these two consecutive copies at period \(m\) are an ordinary cap exactly when \(B\) is a cap modulo \(m\), with all nonzero common differences forbidden. A modular midpoint equality in representatives has defect \(0,m\) or \(-m\), and each case lifts to an ordinary progression in the two copies. Conversely every ordinary progression in the two copies reduces modulo \(m\), and step at least \(m\) cannot fit. This also handles the order-two difference in an even modulus. Write \(c_3(m)\) for the cyclic maximum and \(F(2H)\) for the largest output over all the single-source four-row choices. Then
\[
 2c_3(2H)\le F(2H)\le r_3(2H)+c_3(2H).
\]
For the lower bound use the two halves of an actual cyclic maximum as the input rows and duplicate every site. For the upper bound the cyclic core has size \(|P|+|Q|\). Thus this construction reaches an asymptotically full doubling exactly if the cyclic maximum at the same even period approaches the ordinary maximum. [Verified cyclic-core theorem and two-copy equivalence](Erdos142SeamGraph.lean)

### Two independent input caps

The first two output rows may instead come from one ordinary cap and the last two, after subtracting \(2H\), from another. In that case \(P\) and \(Q\) need not lie in \(T\) and \(S\), respectively. In addition to the individual prohibitions and bipartite edges above, a pair \(p\in P,q\in Q\) can create one more interior midpoint. Its two possible equations are
\[
 H+p+q=2p'\quad(p'\in P),\qquad
 p+q=H+2q'\quad(q'\in Q).
\]
When \(p+q<H\) only the first one can hold, and when \(p+q\ge H\) only the second one can hold. Parity decides whether the corresponding integer midpoint exists. If \(p\in T\) and \(q\in S\), either equation already excludes its midpoint using the outer copies. This identifies the additional interactions produced by using genuinely different source caps. To obtain normalized doubling it remains necessary to choose near-maximal inputs for which all the displayed obstructions can be removed at a total cost of \(o(r_3(2H))\). [Verified exact classification for unrelated inputs](Erdos142SeamGraph.lean)
