# A test for growth from two thirds to three

Write \(r=r_3\), \(S=r(H)\), and let \(A\subset[0,2H)\) be three-term-progression-free. Use \(B=\{b:2b\in A\}\) and \(C=\{c:2c+1\in A\}\). If \(r(2H)=(2-o(1))S\) and \(A\) is a near-maximizer, each face has \((1-o(1))S\) points.

## Distinguished endpoints under a plateau

If also \(r(3H)=(2+o(1))S\), then all but \(o(S)\) points \(z\in A\) have witnesses \(x,y\in A\) of parity opposite to \(z\) satisfying
\[
 |2y-x-z|=2H-1 .
\]
For every wrapped progression with this odd defect, exactly one endpoint has parity different from its midpoint. The statement requires each covered point to occupy that particular endpoint role. The two boundary sites may coincide as residues modulo \(2H-1\).

For odd targets, put \(K=2H-1\). Take the two outer copies \(B,K+B\) and central candidates \(H+C\). A cross midpoint would require \(x+y=2c+1\) for \(x,y\in B,c\in C\). This contradicts three-term-freeness of the original cap, since \(2x,2c+1,2y\in A\). In a central window shorter than either exterior gap, no progression can have two test sites and one outer site. Every candidate lacking a witness can therefore be added together with the other such candidates in its window. Subdivide into windows of width \(w\), discarding two end pieces of length at most \(2w\). If \(2w\le H\), the number of uncovered odd targets is at most
\[
 2r(2w)+\lfloor H/w\rfloor\bigl(r(3H)-2|B|\bigr).
\]
For the even targets interchange the faces and move the central start to \(H-1\). This gives the same absolute defect. For fixed \(j\), take \(w=\lfloor H/(2\cdot3^j)\rfloor\). Ternary two-copy packing gives \(2^j r(2w)\le r(H)\). Taking the upper limit as \(H\) grows and then letting \(j\) grow proves the assertion. [Finite endpoint theorem](Erdos142ParityExterior.lean)

This conclusion holds uniformly for every odd \(q\) with \(|q-2H|\le Q=o(H)\). Apply the endpoint theorem at \(H'=(q+1)/2\), padding the interval or discarding at most \(r(Q+2)=o(S)\) boundary sites. Subadditivity changes the relevant extremal numbers by \(o(S)\). For these moduli a repeated witness would put the target at distance \(q\) from another source site, which costs at most two boundary strips of size \(o(S)\). In particular, take \(q=2H-1+2s\) for \(0\le s<Q\). For all but \(o(S)\) odd labels \(c\), at least \((1-o(1))Q\) of those shifts have \(H+c+s\) or \(c-H+1-s\) in the exterior extrapolations of the even face defined below. This follows by counting the exceptional pairs \((c,s)\) and then applying Markov's inequality. The only potential interior value in these two lists is zero at \(c=H-1,s=0\).

## One face with few exterior extrapolations

Set \(E_H(B)=(2\cdot B-B)\setminus[0,H)\), where \(2\cdot B=\{2b:b\in B\}\), and \(e_B=|E_H(B)|\). Under \(r(2H)=(2-o(1))S\), if either face of some near-maximizer satisfies \(e_B=o(H)\), then
\[
 r(3H)\ge (21/10-o(1))S .
\]

To see the explicit constant, first take \(H=9h\). Separate the two copies of \(B\) by \(K=2H+2s+1\) for \(0\le s<t\). Center the other face at \(L=H+s+1\) when it is the odd face, and at \(L=H+s\) when it is the even face. The original parity constraint still excludes cross midpoints. For any given \(c\in C\), a bad shift has an exterior witness in \(E_H(B)\) equal to either \(L+c\) or \(L+c-K\). The two ranges have opposite signs, and each witness determines its shift. Some shift loses at most \(|C|e_B/t\) candidates.

Cut the shifted central face at the six fractions \(1/9,2/9,4/9,5/9,7/9,8/9\) of its original width. The two end intervals contain at most \(2r(h)\) candidates together. Each of the five remaining pieces can be inserted as a group. This gives the finite inequality
\[
 t|C|\le t\{2r(h)+5(r(27h+3t)-2|B|)\}+|C|e_B .
\]
Choose \(e_B\ll t\ll H\). Two applications of ternary packing give \(4r(h)\le S\). Also \(r(o(H))=o(S)\), by the same packing and monotonicity, so shortening the resulting interval to \(3H\) costs \(o(S)\). For arbitrary \(H\), pad its length to \(9\lceil H/9\rceil\). This changes the extremal endpoints by \(O(1)\) and can only shrink the exterior set.

The one-face condition also implies unrestricted three-halves growth independently of the preceding doubling ratio. Write \(a=r(2H)\), take \(|A|=(1-o(1))a\), and suppose one exterior set has \(o(H)\) sites. Then
\[
r(3H)\ge (40/39-o(1))a.
\]
Indeed, choose the sparse face as \(B\), put \(x=|B|/a\), and write \(L=r(3H)/a\). By ternary packing, the two end ninths cost at most \(r(H)/2\le r(3H)/4\). The one-face certificate gives \((21/4)L\ge9x+1-o(1)\), while two ternary copies of the other face give \(L\ge2(1-x)-o(1)\). Combining these inequalities gives \(39L\ge40-o(1)\). When both exteriors have size \(o(H)\), cyclic transport below gives the stronger unrestricted factor \(3/2-o(1)\).

## Both faces and cyclic transport

Let \(E\) contain the integers \(2y-x\notin[0,2H)\) arising from \(x,y\in A\) of the same parity. Its even and odd parts are the images of \(E_H(B)\) and \(E_H(C)\) under \(x\mapsto 2x\) and \(x\mapsto 2x+1\). For every positive integer \(w\) and every \(T\le4H\), the unrestricted extremum satisfies
\[
 wT|A|\le w(2H+2w)r(T)+T|A||E|.
\]
In fact, for some \(0\le s<w\), the residue classes of a subset of \(A\) form a cyclic cap modulo \(q=2H+1+2s\), losing at most \(|A||E|/w\) sites. A wrapped progression has defect \(q\) or \(-q\). Of its two endpoints, exactly one has the same parity as its midpoint. Extrapolating that pair gives \(e=z\pm q\in E\), where \(z\) is the other endpoint. For each \(z\) and \(e\) there is at most one shift to erase. An average over translates of this cyclic cap gives the displayed inequality. If both \(e_B,e_C=o(H)\), take \(|E|\ll w\ll H\). This gives \(r(3H)=(3+o(1))S\). For \(0<\lambda\le4\) it also gives \(r(\lfloor\lambda H\rfloor)\ge(\lambda-o(1))S\). [Finite cyclic and interval bounds](Erdos142ParityExterior.lean)

Consequently, a relative plateau forces both \(\liminf e_B/H\) and \(\liminf e_C/H\) to be at least \(1/1296\) along every sequence of near-maximizers. To see the constant, put \(H=243u\) and choose \(t=u\). The two end ninths cost at most \(S/2\), and increasing the output length from \(3H\) by \(3u\) costs at most \(r(3u)\le S/16\) per insertion test. The one-face inequality therefore gives \(e_B/u\ge1-1/2-5/16-o(1)=3/16-o(1)\) under the plateau hypothesis. Interchanging the faces gives the same result for \(e_C\). Rounding the input width up to the next multiple of 243 changes all three extrema by \(O(1)\) and can only shrink the original exterior sets. [Finite quantitative obstruction](Erdos142ParityExterior.lean)

For the small width \(2H=16\), the ordinary maximizer \(\{0,1,3,4,9,10,12,13\}\) has all eight distinguished endpoints at absolute defect 15. The unrestricted asymptotic behavior at the three-halves dilation remains open.

## Every small defect coprime to six

Fix a base parity \(p\in\{0,1\}\) and a positive integer \(q\) coprime to 6. Let \(A_p\) be the sites of parity \(p\), and let \(W\) be those sites \(z\in A\setminus A_p\) for which no \(x,y\in A_p\) satisfy \(|2y-x-z|=q\). Then
\[
2|A_p|+|W|\le r(3H+q).
\]
For each \(x\in A_p\) use both tags \(i=0,2\), and for \(x\in W\) use tag \(i=1\). Place the corresponding integer \((3x+p+iq)/2\) in \([0,3H+q)\). Residues modulo three distinguish the tags. If three placed sites form a progression, their tags are either identical or all distinct. Identical tags give an original progression. If the tags are distinct and tag 1 is the midpoint, the tags have zero ordinary midpoint defect, giving an original progression with mixed parities. In the other two midpoint positions the test site would have an original witness of defect \(q\), contrary to its membership in \(W\). [Finite residue-three theorem](Erdos142ParityDefects.lean)

Adding the two orientations gives \(2|A|+|W_0|+|W_1|\le2r(3H+q)\). Consequently, whenever \(r(3H)=(1+o(1))r(2H)\), all but \(o(|A|)\) sites of every near-maximizer have a distinguished endpoint witness at each prescribed \(q=o(H)\) coprime to six. A failed three-halves dilation also implies a flat preceding doubling, since \(r(2H)\le2r(H)\le r(3H)\). The estimate is uniform over \(q\le Q=o(H)\), since the extension past \(3H\) costs at most \(r(Q)=o(r(2H))\). The two same-parity witnesses can coincide at a particular \(q\), in which case the target has a neighbor exactly \(q\) sites away. For any target there are at most \(2r(Q)\) such distances below \(Q\), by applying progression-freeness separately on either side. If also \(Q\to\infty\), then \(r(Q)/Q\to0\) by Roth's theorem. Thus for all but \(o(Q)\) admissible defects up to \(Q\), all but \(o(|A|)\) sites have witnesses involving three distinct source sites. [Finite bound for neighboring pairs](Erdos142ParityDefects.lean)

For those same defects one can find at least \((1/9-o(1))|A|\) mutually vertex-disjoint triples. For fixed \(q\), let \(P_q\) be the sites with a neighbor at distance \(q\), and remove the vertices of a maximal family of \(m\) disjoint nondegenerate triples. The remaining set has at least \(|A|-3m\) sites, and every remaining site outside \(P_q\) lacks a witness there. Applying the summed inequality to the remaining set gives \(3|A|\le2r(3H+q)+|P_q|+9m\). [Verified deletion inequality](Erdos142ParityDefects.lean)

Complete endpoint coverage at all small defects already occurs on the ternary cube \(P_j=\{\sum_{i<j}\varepsilon_i3^i:\varepsilon_i\in\{0,1\}\}\). For any odd \(q\le(3^j-1)/2\), write \(q=\sum\sigma_i3^i\) in balanced ternary. For a target \(z\), complement its bits on the support of \(\sigma\) to get \(x\). Construct \(y\) by keeping the other bits of \(z\) and setting the supported bits to one precisely when \(\sigma_i=1\). Each digit gives \(2y-x-z=q\) after summing. Reversing all signs produces defect \(-q\) and retains \(x\). The support has odd size, so \(x\) has parity opposite to \(z\), and one of the two choices of \(y\) has the parity of \(x\).

Taking copies of this low-digit cube over an ordinary maximizing cap of width \(\lfloor N/3^j\rfloor\) preserves progression-freeness, since the low-digit defect has magnitude less than \(3^j\). Every site keeps its witnesses with the same high digit. Given any \(F(N)\to\infty\), one can take \(j=j(N)\to\infty\) slowly enough that the construction has at least \(r(N)/F(N)\) sites, by covering \([0,N)\) by at most \(2\cdot3^j\) intervals of the smaller width. This construction highlights the distinction between endpoint coverage and the distribution of the witnesses' midpoints. The prescribed midpoints here have only two possible bit patterns on the support of \(\sigma\). Complete cubes of growing depth in genuine near-maximizers can also be pruned at vanishing relative cost. [Cube pruning estimates](Erdos142CantorPruning.lean)

## Distinguished endpoints at every large odd modulus

For every sufficiently large odd \(q\), there is an ordinary cap in \([0,q)\) of size \(8r(\lfloor q/200\rfloor)\) in which every site has a distinguished witness at absolute defect \(q\). By partitioning \([0,q)\) into intervals of length \(\lfloor q/200\rfloor\), this is at least \(8r(q)/201\) for sufficiently large \(q\).

Use the label set \(T=\{0,1,2,3,5,6,7,8\}\), assigning the first color to \(0,3,5,8\) and the second to the other four labels. Every nonconstant ordinary three-term progression in \(T\) has differently colored endpoints. For every label \(t\), the following pair \((y,z)\) lies in the opposite color and satisfies \(2y=t+z\).

| \(t\) | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| \((y,z)\) | (1,2) | (3,5) | (5,8) | (2,1) | (6,7) | (3,0) | (5,3) | (7,6) |

Round \(7q/18\) and \(7q/36\) to the nearest integers \(u\) and \(b\). In the cyclic group of order \(q\), take the bands \(b+ut+X\), where \(X\) is an ordinary maximizing cap in \([0,\lfloor q/200\rfloor)\). The unrounded starts divided by \(q\), in ascending label order, are congruent to \(7,21,35,13,5,19,33,11\) divided by 36. Thus the bands of the first color lie in the lower half and those of the second lie in the upper half, with disjoint bands throughout. For any nonzero label defect \(d\) one has \(|d|\le16\) and \(7d/18\) has distance at least \(1/18\) from the nearest integer. The normalized low-digit defect is at most \(1/100\), and rounding contributes at most \(8/q\). Consequently any modular progression has label defect zero. Inside a single band it is constant by the choice of \(X\).

Double the band residues modulo \(q\) and take their least representatives in \([0,q)\). The two colors now coincide with even and odd parity. Any ordinary nonconstant progression would pull back to a modular progression with differently colored endpoints, contradicting the equal parity of ordinary endpoints. Finally, keep the low digit fixed and take the witnesses from the table. Their doubled representatives have defect divisible by \(q\), odd, and of absolute value below \(2q\), which forces absolute defect \(q\). This construction realizes complete coverage at a fixed fraction of the maximum. The question for sets of size \((1-o(1))r(q)\) remains.

## A matching between copies of the same parity face

Let \(B\) denote the original sites of one parity in \(A\subset[0,2H)\), and let \(C=A\setminus B\). Fix \(q\) coprime to six. For any chosen \(U\subseteq C\) there is a permutation \(\sigma\) of \(B\) for which at most
\[
 r_3(3H+q)-|B|-|U|
\]
sites \(u\) fail both equations
\[
 2u=z+\sigma(u)+q,\qquad 2\sigma(u)+q=u+z
\]
for every \(z\in U\). In particular, take \(U=C\). If \(r_3(3H)/r_3(2H)\to1\), then a near-maximizer permits such a permutation with only \(o(|A|)\) exceptions at every \(q=o(H)\) coprime to six. Every selected pair uses a different site on each copy of \(B\). A tested site \(z\) can serve more than one pair. [Finite permutation theorem](Erdos142ParityMatch.lean)

To prove it, retain independent subsets \(L,R\subseteq B\) on the two copies of the first face. Map each retained original site \(x\) to \((3x+p+iq)/2\), with \(p\in\{0,1\}\) its designated base parity and \(i=0,1,2\) on \(L,U,R\) respectively. If no triple \((u,z,v)\in L\times U\times R\) satisfies \(2u=z+v+q\) or \(2v+q=u+z\), the image has no nonconstant progression. Its cardinality is \(|L|+|U|+|R|\). For any \(L\) take \(R\) to be the complement in \(B\) of all the partners available to \(L\). The size bound gives Hall's condition with the displayed number of extra slots. Completing the partial matching to a permutation yields the claim.

For fixed partners \((u,v)\), the values of \(q\) which admit a witness lie in the union of two affine images of \(C\). Thus at most \(2r_3(Q)\) members of any \(Q\)-term arithmetic progression of distinct candidate defects can use that pair. Let \(T\) be any prescribed list of ordered pairs, possibly selected from the source. Over the defects \(q_j=1+6j\) for \(0\le j<Q\), the total number of exceptions when one also forbids pairs in \(T\) is at most
\[
 Q\bigl(r_3(3H+1+6Q)-|A|\bigr)+2|T|r_3(Q).
\]
At a three-halves plateau with \(Q\to\infty\) and \(Q=o(H)\), this gives matchings missing \(o(|A|)\) sites for all but \(o(Q)\) indices whenever \(|T|r_3(Q)=o(Q|A|)\). In particular a prescribed bounded number of partners per site can always be excluded in this conclusion. [Pair incidence and simultaneous bounds](Erdos142ParityMatch.lean)
