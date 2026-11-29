# Uniform growth below \(11/7\)

Let \(r(N)\) be the maximum cardinality of a subset of \([0,N)\) containing no nonconstant three-term arithmetic progression. For all sufficiently large \(N\),
\[
 r\!\left(\left\lfloor\left(\frac{11}{7}-\frac{1}{42\cdot 3^{28}}\right)N\right\rfloor\right)
 \ge \left(1+\frac{1}{300000000}\right) r(N).
\]
The bound follows by translating pieces of one extremizer. It establishes uniform growth at this dilation. An asymptotic equivalent for \(r(N)\) remains open. [Lean theorem](Erdos142InnerLeaves.lean)

## The construction at \(11/7\)

First take the source length \(42M\) and the target length \(66M\). Write \(X=r(42M)\), \(Y=r(66M)\), \(D=Y-X\), and take an extremizer \(A\) for \(X\). All following positions use units of \(M\), and all intervals are half open. Let \(U\) count the sites of \(A\) in the two outer intervals \([0,18)\) and \([24,42)\). The complement of each individual outer interval has length \(24M\), so \(U\ge 2X-2r(24M)\).

For \(w_j=6+3/2^j\), \(0\le j<24\), examine the four intervals between successive endpoints \(w_j,18-w_j,24+w_j,42-w_j\) and their counterparts at \(j+1\). Write \([l,u)\) for one such interval. When it belongs to \([0,18)\), retain \([0,u)\) in its original position, shift \([l,18)\) by 12 and shift \([24,42)\) by 24. This moves every site counted by \(U\) and gives each site in \([l,u)\) a second copy. The three output ranges are disjoint. A progression that meets all three ranges pulls back under the shifts \(0,12,24\). A progression meeting exactly two is impossible because the adjacent gaps and widths satisfy the necessary endpoint inequalities. Reflecting the whole diagram about the centers of the source and target gives the two right-hand intervals. Lean verifies all ordered interval triples, including repeated labels, for each of the 96 choices. Thus each trimmed interval contains at most \(Y-U\) sites. [Verified placements and counting](Erdos142InnerLeaves.lean)

The four remaining width-six intervals start at \(0,12,24,36\). In the passage to these intervals there are four residual slivers, each of width \(3M/2^{24}\). Their total cardinality is at most \(4r(3M/2^{24})\). If the four width-six counts are \(C_0,C_1,C_2,C_3\), this gives
\[
 Y \le \sum_i C_i+97(Y-U)+4r(3M/2^{24}).
\]
The next two placements use four width-six copies from source starts \(24,12,12,24\). Their respective output starts are \(0,14,44,60\) and \(0,16,46,60\). The first also sends \([0,1)\) to \([28,29)\), and the second sends \([5,6)\) to \([37,38)\). Therefore each of the two edge cells of \(C_0\) contains at most \(Y-2C_1-2C_2\). Its middle four units contain at most \(r(4M)\).

To quantify these estimates, take \(M=18\cdot2^{184}n\), set \(h=18n\), and approach \(24M\) from \(22M\) by halving the distance 185 times. This gives \(r(24M)\le r(22M)+185D+r(h)\). Two separated copies imply \(2r(22M)\le Y\) and \(2r(8M)\le r(24M)\). The earlier finite growth comparison at factor two gives \(10r(4M)\le9r(8M)\) at these multiples. Finally \(C_i\le r(8M)\), \(2^{110}r(h)\le X\), and \(2^{14}r(3M/2^{24})\le X\). Substitution in the preceding linear inequalities yields
\[
 (10^8+1)X\le10^8Y.
\]
Taking \(T=3^{28}\) and deleting one block of length \(M\) from the target at the enlarged scale costs at most \(r(M)\), with \(2^{28}r(M)\le r(42TM)\). Rounding arbitrary \(N\) and absorbing the bounded error yields the displayed all-length result. [Endpoint comparison](Erdos142TiedLeaf.lean) · [Uniform bound](Erdos142InnerLeaves.lean)

## The earlier bound below \(8/5\)

For the usual unrestricted three-term progression-free maximum on the integers in \([0,N)\), all sufficiently large \(N\) satisfy
\[
r\!\left(\left\lfloor\frac{18596183471}{11622614670}N\right\rfloor\right)
\ \ge\ \frac{300001}{300000}\,r(N).
\]
The dilation is \(8/5-1/11622614670\). Translation gives the same maximum on \([1,N]\). The estimate gives a positive uniform increase. Determining an asymptotic equivalent for \(r(N)\) still requires substantially more. [Lean theorem](Erdos142LeafPeeling.lean)

## The twelve placements

Work first at lengths \(30m\) and \(48m\). Write \(X=r(30m)\), \(Y=r(48m)\), and take a maximizing cap \(A\subset[0,30m)\). All interval coordinates in the table use units of \(m\). The four initial source intervals are
\[
[0,6),\quad[6,12),\quad[18,24),\quad[24,30).
\]
Each contains at least \(t=\max(0,X-r(18m)-r(6m))\) sites of \(A\). Each lies in an outer interval of length \(12m\). The discarded part of \([0,30m)\) has length \(18m\), and the other half of that outer interval has length \(6m\).

Cell \(z\) denotes \([zm,(z+1)m)\) in the source. At stage \(s=0,1,2\) the four retained source intervals have width \(6-s\), with respective starts \(0,6+s,18,24+s\). The table specifies the four retained source intervals used (indices \(0,1,2,3\)), their four output starts, and the output start of an additional translated cell \(z\). Entries sharing four output starts certify the listed extra cells individually.

| Stage | Source indices | Four output starts | Extra cell \(z\) and its output start |
|---|---|---|---|
| 0 | 0,1,2,3 | 0,14,34,40 | \(5\mapsto13\), \(6\mapsto6\) |
| 0 | 0,1,2,3 | 0,6,26,40 | \(23\mapsto39\), \(24\mapsto32\) |
| 1 | 0,1,2,3 | 0,16,36,43 | \(4\mapsto13\), \(7\mapsto7\) |
| 1 | 0,1,2,3 | 0,7,27,43 | \(22\mapsto40\), \(25\mapsto34\) |
| 2 | 0,0,1,2 | 0,8,36,44 | \(0\mapsto30\) |
| 2 | 0,0,1,2 | 0,8,34,42 | \(1\mapsto29\) |
| 2 | 0,0,1,2 | 0,8,35,44 | \(2\mapsto30\) |
| 2 | 2,1,1,2 | 0,10,31,42 | \(3\mapsto25\) |

For each placement the five output intervals are disjoint subsets of \([0,48m)\). For any ordered choice of endpoint, midpoint and endpoint intervals, either their ranges preclude a midpoint, all three intervals agree, or their offsets \(d_i-s_i\) satisfy
\[
(d_i-s_i)+(d_k-s_k)=2(d_j-s_j).
\]
In the last case at least one source endpoint interval is disjoint from the source midpoint interval. A midpoint would therefore pull back to a nonconstant progression in \(A\). The first case uses the half-open endpoint conventions. The Lean check verifies these conditions for every ordered triple in every placement, including triples that use a translated cell or source leaf twice. [Geometry check](Erdos142LeafPeeling.lean) · [Packing lemma](Erdos142LeafPacking.lean)

Put \(u=Y-4t\), which is nonnegative by a first-stage placement. Each extra stage-zero cell contains at most \(u\) sites, because the four other intervals already contribute at least \(4t\). Erase those cells, one from each leaf. At stage one each retained leaf still contains at least \(t-u\) sites, so each newly tested cell contains at most \(5u\) sites. At stage two each leaf has at least \(t-6u\) sites, hence each extra cell has at most \(25u\) sites. Cells \(0,1,2,3,4,5\) exhaust the first original leaf and give
\[
t\le 4(25u)+5u+u=106u.
\]
Repeated source leaves are legitimate because the four lower bounds are uniform and the output intervals are disjoint. [Counting theorem](Erdos142LeafPeeling.lean)

## Size of the error

Set \(m=2^{30}n\) and \(D=Y-X\). To go from \(r(16m)\) to \(r(18m)\), halve the remaining distance to the endpoint at each step. An advance from \(18m-2h\) to \(18m-h\) costs at most \(D\). Cover \([0,30m)\) by a piece of length \(18m-2h\) and its complement, then separate the enlarged piece and that complement by a gap at least their larger length inside \([0,48m)\). After 31 steps the residual width is \(n\). Thus
\[
r(18m)\le r(16m)+31D+r(n).
\]
Also \(2r(16m)\le Y\) and \(2r(6m)\le r(18m)\) by two separated equal copies. Eighteen ternary digit steps give \(2^{18}r(n)\le X\). Substitution in \(t\le106(Y-4t)\) yields \(100001X\le100000Y\). [Dyadic approach to an endpoint](Erdos142TiedLeaf.lean) · [Finite estimate](Erdos142LeafPeeling.lean)

Finally take \(T=3^{18}\). By subadditivity, removing one block of length \(m\) from \(48Tm\) costs at most \(r(m)\). The ternary estimate gives \(2^{18}r(m)\le r(30Tm)\), enough to preserve a factor of \(200001/200000\) at the new dilation \((48T-1)/(30T)\) on the integral grid. Rounding arbitrary \(N\) loses a bounded additive error. Since \(r(N)\to\infty\), the stated \(300001/300000\) absorbs this error. [Uniform estimate with floors](Erdos142LeafPeeling.lean)

## An independent-hole constraint

Reserving a new site \(c\) completely independently of all possible old sites \(W\subset[0,L)\) requires that \(W\) contain no pair \(x,2x-c\). On either side of \(c\), group positive integer distances by their odd part to obtain doubling chains. The maximum selectable count up to distance \(n\) is \(C(n)=\lceil n/2\rceil+C(\lfloor n/4\rfloor)\), attained by taking every distance of even two-adic valuation. If \(n<4^j\), then \(3C(n)\le2n+j\). Summing the two rays gives \(3|W|\le 2(L-1)+2j\) for \(L<4^j\), including arbitrarily fragmented residue-dependent sets of permitted sites. The extra cells in the twelve placements reuse actual members of the source cap. [Finite independent-hole bound](Erdos142IndependentHole.lean)
