# Growth at one doubling

Let \(r_k(N)\) be the largest size of a subset of \([0,N)\) containing no nonconstant \(k\)-term arithmetic progression.

## Four restrictions of the same cap

Take a \(k\)-free set \(A\subset[0,2M)\). Write \(U_0,U_1\subset[0,M)\) for its two interval halves translated to the origin and \(V_0,V_1\subset[0,M)\) for its even and odd fibers after division by two. Set \(D=2r_k(M)-|A|\). All four restrictions have size at least \(r_k(M)-D\). Write \(d(S,T)=|S\triangle T|\). Then

\[
 r_k(M)\le D+(k-1)\{1+d(V_0,U_0)+d(V_0,U_1)+d(V_0,V_1)\}.
\]

In particular, at exact recovery these four actual maximizers include a pair at distance at least \(\big(r_k(M)/(k-1)-1\big)/3\).

To prove this, count the occupied runs of \(B=V_0\). Their number is at least \(|B|/(k-1)\). Changing one site changes the number of runs by at most one. Duplicating each individual site of \(B\) preserves the run count. Concatenating two copies of the whole word \(B\) gives at least twice as many runs minus one. Compare the latter two words with the actual word \(A\) and sum the three symmetric differences in the display. The proof uses the common origin of all four restrictions. An arbitrary short translation of a cap may itself change a positive fraction of its sites.

There is exact recovery just after a loss of one third at lengths \(4,8,16\). The extrema are \(3,4,8\), respectively. For \(A=\{0,1,3,4,9,10,12,13\}\), each of the four width-eight faces has four sites and each simultaneous width-four quadrant has two. These finite extrema already appear in historical tables. The local proof certifies the extrema and the faces independently in Lean. [Dybizbański, Table 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf/)

## Jump nodes and the positions of greedy intervals

For \(n\ge1\), \(k\ge2\) and \(m\ge k-1\),

\[
 r_k(mn+1)\le m r_k(n).
\]

A cap misses one of the arithmetic progression \(0,n,\ldots,(k-1)n\). Using the missing point as a gap, the rest of the interval splits into \(m\) blocks of length \(n\). Consequently, whenever \(1\le u<M\),

\[
 r_3(2M)\le 2r_3(M-u)+r_3(2u-1).
\]

At every increase of \(r_3(M)\) this gives a loss of at least one at doubling, and two consecutive increases give a loss of at least two. More generally \(r_3(2M)\le r_3(M)+r_3(M-1)\) for \(M\ge2\).

Greedily placing length-\(n\) intervals from the first uncovered sites of a cap gives anchors \(i n+e_i\), where the \(e_i\) are nondecreasing. If any two adjacent blocks of equal length in the increments \(e_{i+1}-e_i\) have equal sums, their three boundary anchors form a progression. Every such word of 17 increments therefore has total at least 17. The finite proof enumerates prefix sums up to 16. In any stretch of \(2^j\) increments, the total is at least \(2^j-1\), since the two half totals must differ. This lower bound prunes the search and the kernel checks the Boolean enumeration. It follows for \(n\ge1\) and \(j\ge0\) that

\[
 r_3(17n+17)\le17r_3(n),\qquad
 r_3\big(2^j(17n+18)-1\big)\le17\cdot 2^j r_3(n).
\]

This approach gives an additive allowance per block. Shallit constructs an infinite additive-square-free word on a finite set of six integers. Using its first \(s\) letters bounds the least possible total of \(s\) such increments by a fixed constant times \(s\). A stronger growth comparison would require information about the occupied sites within the blocks or progressions whose anchor indices have unequal successive differences. [Shallit, 2026](https://arxiv.org/abs/2611.24441)

The exact example, the jump inequalities and the run-count comparison permit a large relative loss at one finite scale followed by full recovery. Whether such a recovery follows a fixed relative loss at arbitrarily large lengths remains open.
