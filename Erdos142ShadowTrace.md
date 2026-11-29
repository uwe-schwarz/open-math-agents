# Reflected tests on near-maximal caps

Let \(r(N)=r_3(N)\), and write \(F_A=\{b\in[0,N):x+2N-1-b=2y\text{ for some }x,y\in A\}\). A test family \(T\) is shattered if every subset of \(T\) occurs as \(F_D\cap T\) for a permitted cap \(D\). All intervals here are half-open and all cardinalities are ordinary.

## A single comparison cap contains a large shattered family

Take positive integers \(q,h\) with \(N\le qh\) and \(q r(2h)+r(N)<q r(N)\). There is a cap \(V\subset[0,N)\) with
\[
 |V|\ge (1-1/q)r(N)-1
\]
and a test set \(T\subset V\) of size at least \(r(N)/q^2\). For each \(S\subset T\) there is a cap \(D\subset[0,N)\) with
\[
 F_D\cap T=S,\qquad |D|\ge(1-1/q)r(N)-2r(h).
\]
The same statement holds with the input size of any cap in place of \(r(N)\), including in the size hypothesis. The caps \(D\) are all obtained by trimming a common translate of that original cap. [Kernel-checked finite theorem](Erdos142ShadowTrace.lean)

To see this, partition into \(q\) cells of width \(h\). The first cell with at least \(|A|/q^2\) sites has fewer than \(|A|/q\) sites before it. Discard those earlier sites and translate the maximum of the surviving cap \(C\) to \(N-1\). Denote the translated marked cell by \([a,a+h)\). The surviving population exceeds \(r(2h)\), so the cell is disjoint from the final \(h\) sites below the maximum. Remove all those final sites apart from the maximum. For every marked \(x\), the test \(b=x+1\) now has exactly one possible witness pair. Indeed any pair \((z,y)\) witnessing it has \(z\ge a\) and \(2y=z+2N-2-x\), so \(y\) lies in the isolated right end. It follows that \(y=N-1\) and \(z=x\). Deleting any chosen marked sites implements the desired trace. The two trimmed windows together contain at most \(2r(h)\) sites. All tests belong to the cap \(V=1+(C\setminus\{N-1\})\).

Take \(q\to\infty\) arbitrarily slowly, with \(h=\lceil N/q\rceil\). The ordinary padded product bound gives \(r(2h)/r(N)\le 1/r(\lfloor N/(4h)\rfloor)=o(1)\). Thus the VC dimension of the reflected shadows of some \((1-o(1))\)-maximizers is at least \(r(N)/q^2\), and its witness set lies inside another \((1-o(1))\)-maximizer. The test sites lie in one interval of width \(h\) at a location determined by the span of the cropped extremizer. For a test distribution supported on other parts of the interval this gives no lower bound on their probability.

## Arbitrarily specified tests in the bulk

There is also a uniform statement for smaller test families. Let \(T\subset[0,N)\) have \(m=o(N/r(N))\) sites, each at least \(C(m+1)^2\) for a sufficiently large absolute \(C\). Every prescribed trace on \(T\) occurs for a \((1-o(1))\)-maximizer. Here the sites can be spread throughout the bulk.

For every desired positive test \(b\), put \(t=2N-1-b\). Choose a fresh pair \(x=2y-t,y\in[0,N)\) from the at least \(\lfloor b/2\rfloor\) possible choices of \(y\). Choosing one pair at a time, keep all chosen sites distinct, prohibit internal nonconstant progressions, and prohibit any pair with doubled difference \(2v-u\) equal to a negative target. Each nontrivial offending equation involving a newly chosen site excludes at most one choice of \(y\), with \(O(m^2)\) equations at any stage. For clarity, when both new sites occur the only constant external value is \(2y-x=t\). The reverse sends \(2x-y=3y-2t\). Their sum \(x+y=3y-t\) varies as well. An internal progression with one old site therefore can be identically forced only if that old site equals \(t\), outside the source interval. The selected witness set \(P\) is a cap with at most \(2m\) sites.

Complete this prescribed cap by prohibiting \(2d-d'=p\) and \(d+d'=2p\) on the additional sites for each \(p\in P\). Prohibit \(2d-d'=t\) for the negative tests as well. Erase the \(O(m^2)\) individual sites that can form a progression with two members of \(P\) or a negative-target pair with one member of \(P\), and erase \(P\) itself from the additional sites. All these pair equations have nonzero diagonal slope. The affine erasure bound gives an additional cap of cardinality at least \(r(N)-2r(C'(m r(N)+m^2))\). The union with \(P\) realizes the required trace. Since \(m^2=o(N)\) by Behrend's lower bound and \(m r(N)=o(N)\) by hypothesis, padded product packing makes the error \(o(r(N))\). [Verified affine erasure bound](Erdos142AffinePairs.lean)

These statements establish independent behavior of many actual reflected tests. The uniform gluing criterion concerns the weighted measure of all reflected tests and allows a single law on comparison caps to depend on the family. The large shattered set has vanishing relative size for the sequence of vanishing-deficit tolerances above; even its comparison cap may put most of its mass elsewhere. The conclusions therefore leave the unrestricted doubling ratio undetermined. [Finite reflected gluing criterion](Erdos142ReflectedGluing.lean)
