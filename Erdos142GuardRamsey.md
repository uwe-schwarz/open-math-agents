# Missing signed midpoints of a progression-free set

Let \(A\subset[0,N)\) contain no nonconstant three-term arithmetic progression. Assume that no \(x,y,z\in A\), with repetitions allowed, satisfy \(x+z-2y=\pm q\). For each sign, let \(S_\pm\) be the centers \(y\in A\) for which \(x+z=2y\pm2q\) has no solution in \(A^2\). Write \(r=r_3\).

If \(r(N+q)\le |A|+d\), either missing class \(S\) satisfies
\[
 \bigl(\max(|S|-4(d+1),0)\bigr)^2
 \le 16(d+1)\binom{2d}{d}\,|A|.
\]
In particular, if \(d\) is fixed and \(|A|\to\infty\), all but \(O_d(\sqrt{|A|})\) centers have both signs. The same proportion tends to one for growing \(d\) whenever \((d+1)4^d=o(|A|)\). [Square-root bound](Erdos142GuardRamsey.lean) · [Two-color Ramsey bound](Erdos142GuardColors.lean)

## Why edges through the same center are constrained

On \(S\), join two sites if their opposite signed midpoint belongs to \(A\). An independent subset \(U\) allows \(|U|\) further sites to be inserted against \(A\) in \([0,N+q)\). The absence of unit defects excludes a mixed progression with one shifted endpoint and two old sites. The definition of \(S\) and independence exclude the two remaining midpoint cases. Thus this graph has independence number at most \(d\). [Augmentation lemma](Erdos142MidpointGuard.lean)

Fix an old center \(y\) of some opposite signed edges. Their pairs \((x_i,z_i)\), oriented by \(x_i<z_i\), all have the same sum \(2y\pm2q\), so they are disjoint. For two such pairs, the low-low pair \((x_i,x_j)\) and the high-high pair \((z_i,z_j)\) cannot both be edges. If they were, their signed centers would be distinct and have average \(y\), a forbidden progression in \(A\). Color each pair of indices by a side on which the edge is absent. A monochromatic set of \(d+1\) indices would give an independent set of that size on one side. The two-color Ramsey bound implies that fewer than \(\binom{2d}{d}\) edges use \(y\).

Summing over \(y\), the sum of the graph degrees is at most \(2\binom{2d}{d}|A|\). For every positive integer \(t\), the vertices of degree less than \(t\) can be covered by the closed neighborhoods of at most \(d\) such vertices. The other vertices each contribute at least \(t\) to the sum of degrees. Consequently
\[
 t|S|\le t^2d+2\binom{2d}{d}|A|.
\]
Choosing \(t\) near \(|S|/(2(d+1))\) gives the displayed square bound. [Counting and optimization](Erdos142GuardRamsey.lean)

## The boundary of the original interval

A positive-sign center is interior when \(y+q<N\), and a negative-sign center is interior when \(y\ge q\). For either sign, its interior missing class obeys the same square-root estimate with the smaller deficit \(d=r(N)-|A|\). The full missing class has at most \(r(q)\) additional centers. In particular, if \(A\) is an exact maximum in \([0,N)\), **every interior center has the indicated sign**. For example, if \(y+q<N\), then \(y+q\notin A\) by unit exclusion. Adding \(y+q\) must produce a progression. If the new site were an endpoint, the original three sites would give a unit defect. Therefore \(y+q\) is a midpoint of two old sites. The negative sign follows by reflection. Only the two boundary intervals of width at most \(q\) remain to be checked, and each contains at most \(r(q)\) old sites. [Exact interior theorem](Erdos142GuardRamsey.lean)

For a deficit of one, either whole missing class at enlarged-interval deficit one, or its interior part at original-interval deficit one, has distinct positive differences and hence is a Sidon set. Indeed the opposite signed graph is complete on the relevant class. If both \((x,x+h)\) and \((y,y+h)\) occur with \(x<y\) and \(h>0\), then the edges \((x,y),(x+h,y+h),(x,y+h)\) have three equally spaced signed centers in \(A\). In particular a missing class \(S\) of this kind satisfies \(\binom{|S|}{2}\le N-1\) for \(N\ge1\). [Sidon conclusions](Erdos142GuardRamsey.lean)

A second finite consequence controls particular translation patterns. If there are \(d+1\) prescribed distinct translations \(t_i\), there are fewer than \((d+3)^{(d+2)(d+1)}\) distinct bases \(v\) with all \(v+t_i\in S\). Otherwise Ramsey's theorem on pairs of bases gives \(d+1\) bases whose corresponding same-layer pairs are edges for every layer. A failed layer would itself be independent. For any two bases and two distinct layers, the shifted cross pair cannot be an edge because its signed center would be the average of the two same-layer centers. Pairing increasing bases with increasing translations now gives \(d+1\) independent sites. Grouping \((d+1)\)-subsets of \(S\) by their \(d\) gaps above the least element yields
\[
 \binom{|S|}{d+1}\le\binom Nd(d+3)^{(d+2)(d+1)}.
\]
This estimate includes interior classes with \(d=r(N)-|A|\). [Pattern and shape counts](Erdos142GuardRamsey.lean)

The unit-defect exclusion is a hypothesis on the source set. An asymptotic equivalent for \(r(N)\) remains open.

If deleting a set of \(m\) sites removes all unit defects, the intrinsic square-root bound still applies to the original missing class after allowing \(m\) additional exceptions and replacing \(d\) by \(d+m\). Every surviving center that lacked a witness retains this property after deletion. [Robust square-root bound](Erdos142GuardRamsey.lean)

## Exterior sites at a relative plateau

For any fixed \(k\ge2\), take a progression-free set \(A\subset[0,N)\) and let \(E\) be the sites \(y\in[N,N+h)\) for which \(A\cup\{y\}\) is progression-free. Set \(d=r_k(N+h)-|A|\). For any positive integers \(u,J\) with \(h\le 2^Ju\),
\[
  (|E|-u)_+\,r_k(h)\le 2(2^Ju)Jd.
\]
In particular, along any sequence with \(h\to\infty\) and \(d=o(r_k(h))\), the exterior addable fraction \(|E|/h\) tends to zero. This applies to every near-maximizer on a relative plateau from \(N\) to \(N+h\) of fixed proportional width. For \(k=3\), a right exterior site is addable precisely when it lies outside \(2A-A\). [Finite inequality and proportion bound](Erdos142ExteriorSquare.lean)

For the proof, consider a band \([N+w,N+2w)\) and any progression-free subset \(S\) of the addable sites there. Then \(A\cup S\) is progression-free. A progression with at most one new site is covered by individual addability. A progression with at least two new sites has step less than \(w\), too small to cross the gap from \(A\) to the band. Hence \(|S|\le d\). Sampling translates of a width-\(w\) extremizer shows that the band contains at most \(2wd/r_k(w)\) addable sites. Splitting successively into bands of widths \(u,2u,\ldots,2^{J-1}u\) proves the bound, using \(r_k(2w)\le 2r_k(w)\). The unsampled part has at most \(u\) sites. [Sampling and dyadic counting](Erdos142ExteriorSquare.lean)

In the finite proportion theorem, \(4C\le2^J\le h\) and \(8CJd\le r_k(h)\) imply \(|E|/h\le1/C\). Thus a near-maximizer which exposes a fixed positive proportion at the right edge gives a quantitative strict increase at that dilation. Proving the existence of such near-maximizers at all lengths remains open.

In three terms there is also a bound for every progression-free \(S\subseteq E\) at once. It gives
\[
  (|S|-4(d+1))_+^2\le32(d+1)\binom{2d}{d}|A|.
\]
For a fixed old site \(y\), each obstructing pair has the form \((x,2x-y)\) with \(y<x\). Splitting by the parity of \(\lfloor\log_2(x-y)\rfloor\) separates pairs with a shared endpoint. Within either class the reflected Ramsey argument above applies, since the old witnesses for two pairs of lower and upper sites would have the form \(s,2s-y\). Together with \(y\) they would give a progression. [Exterior square-root estimate](Erdos142ExteriorSquare.lean)

## Adding several sites after source-dependent deletions

Let \(Q\) be a nonempty set of \(m\) nonnegative offsets. A start \(t\) is profitable if one can choose fresh sites \(Y_t\subseteq t+Q\) in the target interval and delete a set \(H_t\) of fewer than \(|Y_t|\) sites so that \((A\setminus H_t)\cup Y_t\) is progression-free. Both choices may depend on \(t\). For \(k\ge3\), put \(d=r_k(N+h)-|A|\), where \(A\subset[0,N)\) is progression-free.

If \(h=2w\) and \(X\) is any collection of profitable starts in \([N+w,N+2w)\), then
\[
   |X|r_k(w)\le32wm^3d .
\]
The sizes of the offsets can be arbitrary. In particular, if some near-maximal source at every sufficiently large \(N\) has a fixed positive fraction of profitable starts in this outer half with bounded \(m\) and \(w\asymp N\), then the extremum increases by a fixed proportion on passage to \(N+2w\). Given \(Q\subset[0,L)\), the bound for starts throughout the exterior interval is
\[
 (|X|-L-u)_+r_k(h)\le32(2^Ju)Jm^3d \qquad(h\le 2^Ju).
\]
Thus \(L=o(h)\) and \(m^3 d=o(r_k(h))\) force the profitable fraction to vanish when \(h\to\infty\). [Packet estimates and growth criterion](Erdos142ExteriorPackets.lean)

A small maximum illustrates the distinction between the two tests. The set \(A=\{0,1,3,4\}\) attains \(r_3(5)=4\). Each site from 5 through 8 lies in \(2A-A\), so no single exterior insertion is possible. Deleting 4 and inserting the packet \(\{7,8\}\) leaves the five-point progression-free set \(\{0,1,3,7,8\}\).

To combine different translations, choose a prime \(p\) larger than twice the maximum offset and a scalar \(v\) modulo \(p\). One can choose \(v\) so that every nonzero difference \(a+c-2b\) for \(a,b,c\in Q\) maps outside an interval about zero of radius at least \(2\lfloor p/(16m^3)\rfloor\). For a given nonzero difference, multiplication by it permutes the residues, so the union of the forbidden choices for the at most \(m^3\) differences is smaller than \(p\). Partitioning the phases \(vt\) into \(16m^3\) intervals then leaves a class in which every midpoint equation between sites \(t_i+q_i\) forces the identical midpoint equation between their starts. The proof also separates coincident sites of different translates.

Sample progression-free starts in one band by translating a width-\(w\) extremizer, then keep the largest phase class. Any progression among the inserted sites has an affine sequence of starts. This sequence is constant because the retained starts are progression-free. All its sites would therefore belong to one previously checked packet. The union of the old deletion sets costs at most the sum of their sizes, so each selected start gains at least one net site. [Frequency estimate and simultaneous replacement](Erdos142ExteriorPackets.lean)

There is a further estimate independent of the diameter throughout the original interval and its exterior. Suppose the target is \([0,P)\), the source is a progression-free \(A\subset[0,P)\), and the profitable starts \(X\) lie in \(J\) consecutive grid cells of width \(w\). Set \(d=r_k(P)-|A|\). Then
\[
 |X|r_k(w)
 \le32wm^3\bigl(Jd+(2k+3)k^3m^2|A|\bigr).
\]
Within a cell with left endpoint \(v\), an old site of a progression containing two new sites at positions \(i<j\) lies within \((k+1)w\) of
\[
 v+b+\frac{\ell-i}{j-i}(c-b),
\]
where \(b,c\in Q\) are the two offsets and \(\ell\) is the position of the old site. For fixed indices and offsets, a given old site is charged to at most \(2k+3\) cells. Erasing these old sites leaves progressions with at most one new site and those wholly inside the new family. The original packet deletions handle the first case, and the frequency argument handles the second. [Diameter-independent replacement theorem](Erdos142PacketTransport.lean)

For a near-maximal three-term source of size \(a=N\alpha\) with target length comparable to \(N\), set \(U=\log(1/\alpha)\). The kernel-checked finite estimate, together with the Behrend bound \(r_3(w)/w\ge \exp[-4\sqrt{\log w}]\), implies that an arbitrary bounded number of offsets has profitable starts on only \(o(N)\) sites whenever \(d=o(\exp(U^2/64-U/2))\). Indeed take \(w=\lfloor\exp(U^2/64)\rfloor\) and cover the starts by \(\lceil N/w\rceil\) cells. The Behrend bound at \(N\) gives \(w=o(N)\), and its bound at \(w\) gives \(r_3(w)/w\ge\exp(-U/2)\). On a tangent with \(\limsup_{t\downarrow0}f(t)/t=\infty\), the same finite estimate works for every fixed \(k\) and \(d=o(a)\), by taking \(w\sim tN\) and then choosing a sequence of \(t\) with \(f(t)/t\to\infty\). These asymptotic deductions use the finite theorem. A proof of regular variation would still have to produce profitable packets on a positive proportion of starts, or find a different way to combine two full near-maximal sets.
