# When periodic words beat every padded interval cap

Let \(r(m)=r_k(m)\) be the unrestricted maximum at fixed \(k\ge3\). Write \(\rho(D)\) for the greatest density of periodic words avoiding all \(k\)-term progressions with common difference between 1 and \(D\). Define
\[
 \sigma(D)=\max_{m\ge1}\frac{r(m)}{m+D}.
\]
Szemerédi's theorem gives \(r(m)/m\to0\), so the maximum is attained. Repeating an interval cap with \(D\) intervening zeros proves \(\rho(D)\ge\sigma(D)\).

**For every fixed \(k\ge3\) there are arbitrarily large \(X\) such that \(\rho(D)>\sigma(D)\) for a proportion tending to 1 of the integer cutoffs \(X\le D\le2X\).** Each successful cutoff admits a concrete period obtained by shortening one seam between two copies of an actual supporting cap. The number of sites saved in this seam can tend uniformly to infinity. The estimate does not bound the relative density gain away from zero.

## Empty positions at a seam

Let \(A\subseteq\{0,\ldots,m-1\}\) be \(k\)-progression-free. Let \(0\le s\le D\) and require, for every \(x\in A\),
\[
 |x-D|>s,\qquad |m-1-x-D|>s.
\]
Put two copies of \(A\) in a block with \(D-s\) zeros between them. A progression of step \(d\le D\) crossing the seam has neighboring terms on different sides. Necessarily \(D-s<d\le D\). If the progression has a preceding term on the left, that term lies at distance between \(D-s\) and \(D+s\) from the original right endpoint. If it has a following term on the right, that term is at a distance in the same interval from the original left endpoint. At least one of these terms exists since \(k\ge3\). This contradicts the two displayed inequalities. Repeat the double block with \(D\) external zeros to get
\[
 \rho(D)\ge \frac{2|A|}{2(m+D)-s}.
\]
More generally, suppose \((m+D)\rho(D)\le(1+\epsilon)|A|\). If \(E\subseteq A\) denotes the sites that violate either displayed condition, applying the construction to \(A\setminus E\) gives \(2|E|\ge s\rho(D)-2\epsilon |A|\). This constrains the locations of genuine near-supporting caps. [Finite seam theorem and occupancy bound](Erdos142ResonantPadding.lean)

If \(m\ge2s\), one can shorten every seam. A mixed \(k\)-term progression contains a mixed segment of three consecutive terms. Its two steps cannot straddle two seams, since that would require a span of at least \(m+2(D-s)+1>2D\). The same companion argument applies. The resulting lower bound is \(\rho(D)\ge |A|/(m+D-s)\). [All-seam theorem](Erdos142ResonantPadding.lean)

Exact equality forces more. If \(A\ne\varnothing\) and \(\rho(D)=|A|/(m+D)\) at \(D\ge1\), then \(D\in A\). Otherwise place the reflection of \(A\) first and \(A\) second, with \(D-1\) zeros between their left faces and \(D\) zeros at the other seam. A cross-seam step can only be \(D\), and must join the two copies of the original endpoint 0. A third term would require \(D\in A\). The resulting period saves a site, contradicting equality. Thus on any interval with a single supporting cap, the exactly tight cutoffs form a subset of that cap. In particular they contain no \(k\)-term progression. [Exact equality and the supporting cap](Erdos142ResonantPadding.lean)

In any interval \(I\) of \(H\) consecutive cutoffs, the number at which either condition fails for a fixed \(A\) is at most
\[
 2(2s+1) r(H+2s).
\]
Indeed the expanded cutoff interval and its reflection each contain at most \(r(H+2s)\) sites of \(A\). Each site excludes at most \(2s+1\) cutoffs. In particular choose \(s=\lfloor\sqrt{H/(1+r(2H))}\rfloor\). Then \(s\to\infty\), \(2s\le H\) eventually, and this exceptional count is \(o(H)\), uniformly in the original interval and the cap. [Finite cutoff count](Erdos142ResonantPadding.lean)

## How often the supporting cap can change

Put \(u(D)=1/\sigma(D)\). Choose the greatest length \(m(D)\) attaining the minimum of \((m+D)/r(m)\), and write \(a(D)=r(m(D))\). Comparing a pair of supporting lines at \(D_1<D_2\) shows \(a(D_1)\le a(D_2)\), with equality only when the supporting lengths coincide. Thus \(m(D)\) is nondecreasing. The reciprocal density is strictly increasing, since a minimizer at the larger parameter has positive slope even when evaluated at the smaller one. Also
\[
 0<u(D+1)-u(D)\le 1/a(D).
\]

Both \(u(D)\to\infty\) and \(u(D)=D^{o(1)}\). The first follows from \(\sigma(D)\le\rho(D)\le r((k-1)D+1)/((k-1)D+1)\) and Szemerédi's theorem. For the second take \(m=D\) in the minimum and apply the Behrend lower bound for \(r_3(D)\le r_k(D)\). For any fixed \(\eta>0\), arbitrarily large integers \(X\) have \(a(2X)\le X^{1+\eta}\). Otherwise the increments of \(u(D)\) eventually have a convergent majorant \(O(D^{-1-\eta})\), contrary to \(u(D)\to\infty\). By diagonal selection we may take \(X\to\infty\) with \(a(2X)\le X^{1+o(1)}\). The supporting identity \(m(2X)+2X=a(2X)u(2X)\) then gives \(m(2X)\le X^{1+o(1)}\).

List the distinct supporting pairs \((a_i,m_i)\) in order on \([X,2X]\). Each occurs throughout an integer interval. Their successive increments \((a_{i+1}-a_i,m_{i+1}-m_i)\) are distinct positive integer vectors. To see this, the line \(y=u(D)x-D\) supports the points \((r(m),m)\) from below. The slope of the secant between adjacent selected points therefore lies between the two supporting slopes. Consecutive secants have strictly increasing slopes. Equality would make three consecutive vertices collinear on the supporting line at the middle vertex. The last of the three would then be a larger minimizer there, contrary to the choice of \(m(D)\).

Let \(B=m(2X)+a(2X)\). The sum of the coordinate sums of the increment vectors is at most \(B\). For \(Q\ge1\) at most \(Q^2\) distinct positive vectors have coordinate sum at most \(Q\), and at most \(B/Q\) increments have larger coordinate sum. Taking \(Q=\lceil B^{1/3}\rceil\) bounds the number of supporting intervals by \(1+O(B^{2/3})=X^{2/3+o(1)}\). [Integer vertex-count theorem](Erdos142SupportPolygon.lean)

Take \(H=\lfloor X^{1/6}\rfloor\). Split each supporting interval into disjoint blocks of \(H\) cutoffs. The discarded remainders total at most \(HX^{2/3+o(1)}=o(X)\). In each complete block use a single maximizing cap at its common supporting length. The preceding local cutoff bound supplies the saving \(s\to\infty\) at a proportion \(1-o(1)\), uniformly over these blocks. On such a cutoff,
\[
 \frac{\rho(D)}{\sigma(D)}\ge
 \frac{2(m(D)+D)}{2(m(D)+D)-s}>1.
\]
This proves the stated result for every fixed progression length along an unbounded sequence of cutoff windows.

One can express the gain as a displacement in the cutoff itself. The supporting lengths \(m(D)\) tend to infinity, since for fixed trial lengths and large \(D\) a longer trial with larger cardinality gives a greater ratio. Choose the saving \(s\to\infty\) slowly enough that \(2s\le m(X)\) as well. Discard the first \(s\) cutoffs of each constant-support interval. This costs at most \(sX^{2/3+o(1)}=o(X)\) cutoffs. For each remaining successful \(D\) the same cap supports \(D-s\), and using the shorter gap in every period gives \(\rho(D)\ge\sigma(D-s)>\sigma(D)\).

There is also a local statement without selecting a subsequence. If \(m(Y)\le CY\) for fixed \(C\), there are at most \(O_C(Y^{2/3})\) supporting intervals up to \(Y\). In any interval ending at \(Y\) whose length \(W\le Y/2\) has \(W/Y^{2/3}\to\infty\), choose \(H\to\infty\) with \(H Y^{2/3}=o(W)\). The same proof gives strictness at a proportion \(1-o(1)\) of this interval, and \(Y(\rho(D)/\sigma(D)-1)\to\infty\) uniformly on the successful cutoffs. This leaves the particular endpoint \(Y\) undetermined.

## Two finite comparisons

At the critical length \(m=(k-1)D+1\), every cap can be repeated with a period of \(kD\). For steps below \(D\), the intervening \(D-1\) zero sites prevent a crossing. A cyclic progression of step \(D\) visits every representative in a residue class modulo \(D\), so it would already give an ordinary \(k\)-term progression. Saving a second site can fail even for a cap of near-maximum cardinality. For \(D\ge2\), the set \(\{1,D,2D,\ldots,(k-1)D\}\) has unequal first and second gaps, while its reductions modulo \(kD-1\) include the entire progression starting at \(D\) with step \(D\). The sparse pin theorem permits adjoining this fixed-cardinality pattern to a cap of size \((1-o(1))r(m)\) in the critical interval. Removing one pin suffices to destroy this particular witness. [Resonant period](Erdos142ResonantPadding.lean) · [Sparse pin extension](Erdos142SparsePins.lean)

At \(k=3,D=2\), the word \(110\) repeated cyclically has density \(2/3\). The step-one condition bounds any periodic density by \(2/3\). The best identity padding has density \(\sigma(2)=4/7\). For the upper bound one needs only \(r(7)=4\) and \(7r(j)\le4(j+2)\) for \(0\le j<7\). Partition every interval into seven-site blocks and one remainder. The cap \(\{0,1,3,4\}\subset[0,5)\) attains \(4/(5+2)\). [Kernel-checked finite comparison](Erdos142ResonantPadding.lean)

The same partition calculation gives \(\sigma(12)=4/13\). The eight sites with three ternary digits from \(\{0,1\}\) inside \([0,14)\) attain \(8/26\). Table 1 of Gasarch, Glenn and Kruskal gives \(r(62)=19\) and \(13r(j)\le4(j+12)\) for \(0\le j<62\). Hence every length satisfies \(13r(n)\le4(n+12)\). A cyclic word of period 177 with 56 occupied sites at cutoff 12 raises this density by a factor of at least \(182/177\). The global upper for identity padding at this cutoff uses the published finite computation. [Gasarch, Glenn and Kruskal, Table 1](https://www.cs.umd.edu/~gasarch/papers/3apI.pdf)
