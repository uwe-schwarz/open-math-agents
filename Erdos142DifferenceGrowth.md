# Growth and spatial distribution under few ordinary differences

Write \(r_k(N)\) for the largest size of a \(k\)-term-progression-free subset of \([0,N)\). Suppose that along a sequence of lengths tending to infinity there are caps \(A\) with
\[
 |A|=(1-o(1))r_k(N),\qquad |D|=o(N),\qquad D=A-A\subset\mathbb Z.
\]
Under this hypothesis, \(r_k(mN)\sim m r_k(N)\) along those lengths for every integer \(1\le m<k\). For \(k\ge4\) the caps have uniform density across all macroscopic subintervals, and \(r_k(\lfloor\lambda N\rfloor)\ge(\lambda-o(1))r_k(N)\) uniformly for \(1\le\lambda\le k-1\). The noninteger claim is a lower bound. If the small-difference hypothesis is available at every sufficiently large length, the separate doubling criterion gives the periodic asymptotic equivalent. The existence of the required caps is open. [Integer dilations](Erdos142DifferenceTiles.lean) · [Spatial estimates](Erdos142DifferenceProfile.lean) · [All-length criterion](Erdos142DifferenceCriterion.lean)

## Replacing a single interval

For intervals \(I,J\subset[0,N)\) of equal length, set \(H=|D|+1\). The finite estimate is
\[
 |A|+|A\cap I|\le r_k(N)+|A\cap J|+5r_k(H).
\]
It holds for every pair if \(k\ge4\). For \(k=3\) it holds when \(J\) is an initial or terminal interval. [Interval replacement theorem](Erdos142DifferenceProfile.lean)

To construct the replacement, write \(I=[c,c+l)\), \(J=[a,a+l)\) and fix \(T=a+c+l+2H-1\). Translate the whole source by \(s\in[0,H)\). Keep the translated sites from outside \(J\), and send each translated site \(y+s\) from \(I\) to \(T-y-s\). Discard the first \(2H\) sites of the source interval \(I\) before reflecting; at most \(r_k(2H)\) cap sites are lost. All newly placed sites then lie inside \(J+s\), and both retained flanks remain part of the same original translate.

If a three-term progression has one endpoint of each orientation, its endpoint sum belongs to \(T+D\). Whether its midpoint is a positive or a reflected site, its preimage \(z\) in the translated cap satisfies \(2z-T\in D\), since \(D=-D\). These possible midpoint sites form a fixed set of cardinality at most \(|D|\). Averaging the source translation gives at most \(r_k(H)\) affected sites. Deleting them from both parts costs at most \(2r_k(H)\). The entire drawing lies in an interval of length \(N+H\), costing at most another \(r_k(H)\).

Along any surviving \(k\)-term progression the sequence of orientations has period two, because positions two apart are endpoints of a triple. A mixed sequence would have alternating signs. It cannot have length four: all negative sites are in the single middle interval. When the target is at an end, even three alternating signs are impossible. A monochromatic progression pulls back to a progression in \(A\).

For \(k\ge4\) the difference in populations between any two equal windows is at most \(r_k(N)-|A|+5r_k(H)\). For fixed \(q\), partition the interval into \(q\) cells of width \(\lfloor N/q\rfloor\), with fewer than \(q\) uncovered sites. By product packing, \(r_k(H)=o(r_k(N))\). Each cell thus has \((1/q+o(1))r_k(N)\) sites. Approximating arbitrary intervals by unions of cells and then increasing \(q\) proves
\[
 \sup_{I\subset[0,N)\ {
m interval}}
 \left|\frac{|A\cap I|}{r_k(N)}-\frac{|I|}{N}\right|\longrightarrow0.
\]
In particular a persistent macroscopic discrepancy forces a positive proportion of all signed differences for an actual near-maximal cap. At \(k=3\), the same argument shows that the initial and terminal intervals of every length each dominate all other intervals of that length up to \(o(r_3(N))\), and their own populations agree up to this error. [Finite equal-cell estimate](Erdos142DifferenceProfile.lean)

## Signed tiles

Set \(H=m^3|D|+1\), \(L=N+H\). Make \(m<k\) consecutive tiles of width \(L\), filling the even tiles with \(A+t\) and the odd tiles with its reflection in the tile, with a common \(0\le t<H\). For fixed endpoint tiles and a midpoint tile, a three-term progression with differently oriented endpoints restricts the translated source midpoint to a fixed affine image of \(D\). There are at most \(m^3|D|\) forbidden sites across all tile triples, independent of \(t\). Choose \(t\) to lose at most \(r_k(H)\) original sites when removing them. The result satisfies
\[
 m|A|\le r_k(mN)+r_k(mH)+m r_k(H).
\]

Indeed the step of a \(k\)-term progression inside the \(m\) tiles is smaller than \(L\). Each consecutive tile index increases by zero or one. Every two consecutive increases are equal: their sum is even because sites two apart have the same tile parity. If all increases are one, the progression visits \(k\) tiles. If all are zero, it lies inside one cap. Both cases are impossible at positive step. [Finite tile theorem](Erdos142DifferenceTiles.lean)

For fixed \(m\) both error terms are \(o(r_k(N))\), and partition gives the matching upper bound \(r_k(mN)\le m r_k(N)\). For \(k\ge4\), crop the same construction to \(\lfloor\lambda N\rfloor\) for \(1\le\lambda\le k-1\). The spatial discrepancy estimate applies uniformly to every partially retained tile. The discarded source sites and the total width of the slack are negligible by product packing. This proves the claimed uniform lower bound.

The sign argument has a finite obstruction at \(k\) full consecutive charts. Adjacent independent charts need opposite signs to cover a short progression crossing their boundary. Across \(k\) successive alternating charts, the positions at a common displacement inside each chart form a progression whose signs alternate. All three-term arithmetic subprogressions of those positions have same-sign endpoints. This obstructs universal certification by endpoint signs alone. It does not assert that the chosen cap occupies all those positions.

At exactly $k$ tiles the extra obstruction has a finite description in the original difference set. Put
\[
 F_k(D)=\{z\in\mathbb Z:\ \exists e\in\mathbb Z,\ 2e\in D,\ \ z+(2j+1)e\in D\quad(0\le j<k-1)\}.
\]
With $H=k^3|D|+|F_k(D)|+1$, the same construction gives
\[
 k|A|\le r_k(kN)+r_k(kH)+k r_k(H).
\]
For a progression with step $d<L$, the earlier block-index argument forces it to use all $k$ tiles in order unless it lies in one tile. If $d\ge L$ its indices are strictly increasing and the $k$ tiles force the same order. Write the local physical positions as $c+je$ with $e=d-L$ and $c$ the first site. The even sites have these coordinates in the translated source, while the odd sites have coordinates $L-1-c-je$. Thus $2e\in D$ from sites zero and two. On each consecutive pair, the oriented difference between the even source and the odd source is $2c-(L-1)+(2j+1)e$. Therefore $2c-(L-1)\in F_k(D)$. Add this affine preimage of $F_k(D)$ to the forbidden sites before choosing the common shift. This proves the estimate. In particular a fixed relative loss at $kN$, with near-maximal $A$ and $|D|=o(N)$, forces $|F_k(D)|\gg N$. The implied constant can depend on $k$ and the relative loss. There must then be $\gg N/|D|$ different values of $e$ in these witnesses, since a fixed $e$ gives at most $|D|$ starting points. [Full-tile theorem](Erdos142DifferenceTiles.lean)

An opposite-orientation pair also cannot produce a comparably large descendant having few differences. If \(P,M\subset A\) are the surviving preimages in two charts \(t+P,u-M\subset C\), then \(C-C\) contains a translate of \((P\cap M)+(P\cap M)\). The cap sumset model gives
\[
 |P|+|M|\le |A|+2r_k(32|C-C|).
\]
Hence retaining both copies to a combined size greater than \(|A|+c r_k(N)\) for fixed \(c>0\) forces \(|C-C|\gg_{k,c}N\). Deleting a vanishing fraction of a full reflected double does not restore the hypothesis for another doubling. [Sumset compression](Erdos142SumsetModel.lean) · [Opposite-chart descendant estimate](Erdos142DifferenceTiles.lean)

## The remaining three-term obstruction inside an interval

For \(k=3\) and an interior target \(J=[a,a+l)\), write \(L=A\cap[0,a)\), \(R=A\cap[a+l,N)\), and
\[
 B=(L+R)\cap\{2j:j\in J\}.
\]
The following direct averaging variant isolates the only extra sign pattern:
\[
 w\bigl(|A\cap I|-|A\cap J|-(r_3(N)-|A|)-r_3(w)\bigr)
   \le 2|A||A-A|+|A\cap I||B|\qquad(w\ge1).
\]
Keep the two flanks fixed. For \(I=[c,c+l)\), reflect \(y\in A\cap I\) to \(T+s-y\) with \(T=a+c+l-1\) and \(0\le s<w\), trimming the first \(w\) input sites so the placement stays in \(J\). For each possible source midpoint \(z\), at most \(|A-A|\) shifts have \(2z-T-s\in A-A\). Erase such midpoints from both parts. Any remaining mixed three-term progression must have its midpoint in the reflected interval and endpoints on the two opposite flanks. Its doubled midpoint belongs to \(B\). For each proposed \(y\) this happens at no more than \(|B|\) shifts. Summing the three losses and averaging gives the estimate.

Consequently if a near-maximal three-term cap has sublinear difference set but one interior window contains at least \(\varepsilon r_3(N)\) fewer sites than another equal window, its two flanks must generate \(\gg_\varepsilon N\) distinct ordinary even sums with their midpoints in that underpopulated window. Take \(w\) a sufficiently small fixed multiple of \(N\) so \(r_3(w)\le\varepsilon r_3(N)/4\), then use \(|A-A|=o(N)\). This interior-flank estimate is a paper calculation. The interval comparison, tile packing, and finite descendant inequality above are kernel-checked.

## Interleaving residue rows

The contiguous-chart limit can be surpassed with the original small-difference hypothesis alone. Give the residues modulo $m$ two signs. Assume that in every modular $k$-term progression with nonzero step there are consecutive positions $j,j+1,j+2$ whose first and last signs differ. Then with $H=3|D|+1$,
\[
 m|A|\le r_k(mN)+r_k(mH)+m r_k(H).
\]
Put the translated cap in the positive residue rows using the slots $mu+i$, and reflect it in the remaining rows using $m(L-1-u)+i$, where $L=N+H$. For an integer midpoint triple, division of the physical positions by $m$ leaves a second difference of quotient heights in $\{-1,0,1\}$. Oppositely signed endpoints therefore put the original midpoint preimage in a fixed affine image of $D+\{-1,0,1\}$, irrespective of the three residues. Erase that set after choosing the common translate. Every surviving progression has step divisible by $m$ and lies in one row, where freeness follows from the original cap. [Interleaved packing and sign certificates](Erdos142DifferenceRows.lean)

For every prime $5\le p\le k$, one positive residue and $p-1$ negative residues suffice. A full modular cycle hits the positive residue exactly once, and either the term two places before it or the term two places after it belongs to the tested window. At $k=5$, the positive residues $\{0,1,2,4,7\}$ work modulo $11$. At $k=6$, $\{0,2,3,4,7,8,9,11\}$ work modulo $17$. These two tables are kernel-checked. Thus on any sequence with a near-maximal cap and $|D|=o(N)$, every integer dilation up to $11$ for $k\ge5$, or $17$ for $k\ge6$, has near-linear growth. The intermediate integer dilations follow by partitioning the full output interval into one interval of the desired length and ordinary length-$N$ intervals for the rest.

More generally, an odd prime $m\ge k$ with $m(m-1)<2^{k-2}$ works by random signs. The $k$ ordered labels of each line are distinct, and just four of their $2^k$ sign words are two-periodic. The union bound over starts and nonzero steps proves the claim. At fixed $k$ the color criterion itself has an upper limit in $m$, by van der Waerden's theorem applied to ordinary monochromatic progressions of distinct row labels. This bounds the reach of a single residue coloring.

For length four the same cyclic sign test allows precisely $m=1,3$. An even modulus fails on the step $m/2$. For odd $m>1$ write the signs as $s_i\in\{-1,1\}$ and let $U_d=\{i:s_i=s_{i+2d}\}$. This set cannot contain $i$ and $i+d$, or a four-term progression would evade the test. Each orbit of addition by $d$ has odd length, giving $|U_d|\le (m-\gcd(d,m))/2$. If the two colors have sizes $n_+,n_-$, summation over $d\ne0$ gives
\[
 \frac{(m-1)^2}{2}\le n_+^2+n_-^2-m=\sum_{d\ne0}|U_d|\le\frac{(m-1)^2}{2}.
\]
Every nonzero $d$ must be coprime to $m$, and $U_1$ is a largest independent set of the odd cycle. Consequently $t_i=s_i s_{i+2}$ alternates apart from one adjacent pair of minus signs. For $m\ge5$ take five successive $t_i$ avoiding that exceptional adjacency. Then $t_i=t_{i+2}=t_{i+4}$, giving $s_i=s_{i+4}$ and $s_{i+2}=s_{i+6}$. This violates the test at step two. At $m=3$ a singleton color works because the first and fourth entries of a full four-term window coincide, forcing any two-periodic pattern to be constant. At length three only $m=1$ works. An odd modulus would require every distinct pair of residues to have opposite signs, and an even modulus again fails on $m/2$. These exclusions concern this sign test.

There is a cross-difference version for arbitrary caps $X,Y\subset[0,N)$. Use $X$ in the positive rows and $Y$ in the negative rows. Every opposite pair again has one endpoint of each type. For a positive middle row the forbidden midpoint set is an affine image of $(X-Y)+\{-1,0,1\}$; for a negative one, use $(Y-X)+\{-1,0,1\}$. Both have at most $3|X-Y|$ sites. The incidence bound for short shifts holds separately in each row, so summing it over rows and averaging chooses one common shift with total erasure at most $m r_k(H)$, for $H=3|X-Y|+1$. In particular for $5\le p\le k$ prime,
\[
 |X|+(p-1)|Y|\le r_k(pN)+r_k(pH)+p r_k(H).
\]
[Checked cross-difference estimate](Erdos142DifferenceRows.lean)

Consequently, if $r_k(pN)=(p-1+o(1))r_k(N)$ on a sequence, every pair with $|Y|=(1-o(1))r_k(N)$ and $|X|\ge c r_k(N)$ has $|X-Y|\gg_{k,p,c}N$. The same conclusion holds after removing at most $c r_k(N)/(4p)$ sites from the first near-maximal input $Y$, and after retaining any subset of $X$ of size at least $c r_k(N)/2$. Otherwise the local error terms in the displayed bound would be less than $c r_k(N)/8$ by the digit product estimate at a sufficiently small fixed scale. For a cap $Z$ in a half-window, the dilate $X=2\cdot Z$ gives the corresponding ordinary cross-extrapolates $2\cdot Z-Y$. The hypothesis about minimum growth at $pN$ is essential to this deduction.

There is a consequence at doubling alone. If $X,Y$ are both near-maximal at $N$ and $|2\cdot Y-X|=o(N)$, retain the more populous of the two half-window portions of $Y$. Its doubled translate is a cap inside an interval of length $N+1$ and retains at least $(1/2-o(1))r_k(N)$ sites. The extra site from rounding costs $O_p(1)$ after packing. The prime-row inequality yields $r_k(pN)\ge(p-1/2-o(1))r_k(N)$. Partition $pN$ into $(p-1)/2$ intervals of length $2N$ and one of length $N$. It follows that
\[
 r_k(2N)\ge\big(2-1/(p-1)-o(1)\big)r_k(N).
\]
Thus at any sequence of lengths where the ratio is bounded below this threshold by a fixed amount, every pair of near-maximal caps has a cross-extrapolate set of size $\gg N$. The argument does not control a sequence with an arbitrarily small fixed doubling loss at fixed $k$.

## Exchange between genuine interval caps

There is an unconditional pairing statement for two disjoint caps $X,Y\subset[0,N)$. On **each** nonconstant $k$-term progression in their union, designate any one pair with one site in $X$ and one in $Y$. These pairs have a matching of size at least $|X|+|Y|-r_k(N)$. In particular two disjoint maxima have a perfect matching for every such designation. Indeed deleting a vertex cover of the designated pairs leaves a cap, since a remaining progression would retain its designated pair. The minimum-cover equality for bipartite matching gives the claim. The formal proof uses the equivalent Hall deficiency inequality. [Direct integral matching theorem](Erdos142DesignatedPairs.lean) · [Earlier prescribed-marginal theorem](Erdos142CapExchange.lean)

The other $k-2$ witnesses can also have bounded loads in an averaged matching. Fix $s\ge0$, and let $M=|X|+|Y|-r_k(N)-s>0$. There is a law on matchings of size $M$ and choices of one full witness progression per edge such that every site has expected auxiliary load at most $(k-2)M/(s+1)$, counting sites outside the two designated roles. To see this, test by arbitrary nonnegative site weights of sum one. Erase the $s$ heaviest sites. The unrestricted matching bound on the survivors gives a matching of size at least $M$. Keep exactly $M$ edges, choosing witnesses only among survivors. Every auxiliary role now has weight at most $1/(s+1)$. The finite minimax theorem, with a mixed strategy over sites as the weight test, supplies a single law attaining the stated bounds on all sites. This is a paper consequence of the checked matching theorem. Choosing $s$ comparable to a small fixed fraction of $r_k(N)$ leaves both designated marginals close to uniform on near-maximal $X,Y$ while controlling all auxiliary roles. The construction pairs sites via the union in their original interval and does not imply that the two caps are compatible in adjacent intervals.

## Joint supports of two independent caps

Let \(A\subset[0,N)\) and \(B\subset[0,M)\) be arbitrary \(k\)-term-progression-free sets, with \(k\ge3\). They may have different widths and may be chosen independently. Then
\[
 |A|+|B|\le r_k(N+M)+3r_k(|A+B|).
\]
By reflecting \(B\) this also holds with \(|A-B|\). More precisely, write \(S_e=\{s\in S:s\equiv e\pmod2\}\). For each parity \(e\) and either sign one has
\[
 |A|+|B|\le r_k(N+M)+4r_k(1+|(A\pm B)_e|).
\]
Place \(A\) on the left and \(B+N+b+2t\) on the right, where \(b\in\{0,1\}\) makes \(N+b\equiv e\pmod 2\). Every progression meeting both sets has a three-term segment with endpoints in different sets. Their sum before translation belongs to \(C=(A+B)_e\). For a given \(s\in C\), a left midpoint must equal \((s+N+b)/2+t\), and a right midpoint has original coordinate \((s-N-b)/2-t\). As \(t\) runs through \([0,H)\), each expression hits its input cap at most \(r_k(H)\) times. Take \(H=|C|+1\). For some \(t\), deleting at most \(2r_k(H)\) sites removes every possible crossing midpoint. The extra length at the right costs at most \(r_k(2H)\le 2r_k(H)\). For the unrestricted sumset, use all shifts \(0\le t<|A+B|\) and apply the same short-shift incidence count to the doubled input caps. This saves one copy of the error term. [Finite inequalities and two-input asymptotic criterion](Erdos142CrossSumGrowth.lean)

In particular, if \(4r_k(M)<2^j(|A|+|B|-r_k(N+M))\), then \(M<3^j(1+|(A\pm B)_e|)\) for each parity and either sign, by iterating \(2r_k(u)\le r_k(3u)\). At any fixed doubling loss, all four supports have positive ambient density for every pair of sufficiently near-maximal inputs of width \(N\). Conversely, selecting two near-maximal inputs at every length with one sublinear support suffices for the independently specified periodic-density equivalent. The sign and parity can both vary with length. The existence of such choices remains open. [Formal criterion](Erdos142CrossSumGrowth.lean)

For \(k=3\) there is a direct interpretation two levels down the binary residue tree. Write \(A=2E\cup(2O+1)\), \(E=2X\cup(2Y+1)\) and \(O=2Z\cup(2W+1)\). Besides freeness of \(E,O\), the exact requirements are \((X+Y)\cap O=\varnothing\) and \((Z+W+1)\cap E=\varnothing\). An odd-step progression has both endpoints in one parent. After division by two their two residues differ, and their sum determines the midpoint in the other parent. This calculation gives a missing-set condition, while the packing theorem controls the size of the whole support. A positive proportion of all sums can still avoid a sparse sibling.

## Uniformity after restriction to a long progression

Here is a separate finite argument for caps at an arbitrary dyadic scale. Let \(0<w\le J\), let \(A\subset[0,2^J)\) be a nonempty cap, and set
\[
 U=\log\frac{2^w r_k(2^{J-w})}{|A|}.
\]
Let \(M_i\) be the greatest number of sites of \(A\) on any ordinary arithmetic progression of length \(2^{J-i}\) contained in \([0,2^J)\). Then \(M_0=|A|\), \(2M_{i+1}\ge M_i\) by bisection, and \(M_w\le r_k(2^{J-w})\). Thus, for each \(1\le t\le w\), there is an \(i\) divisible by \(t\), with \(i+t\le w\), such that
\[
 2^t M_{i+t}\le (1+\delta)M_i,\qquad
 \delta=\exp\!\left(U/\lfloor w/t\rfloor\right)-1.
\]
Indeed, the product of these ratios on consecutive blocks is at most \(e^U\). On a maximizing progression \(P\) of length \(n=2^{J-i}\) the density of \(A\) is at least its density on the original interval. Every progression anywhere in the original interval of length \(L=2^{-t}n\) contains at most \((1+\delta)L|A\cap P|/n\) sites. These upper estimates hold simultaneously for every positive integer step.

Use the natural integer coordinates of \(P\). If \(q(L-1)<n\), each residue class modulo \(q\) has at least \(L\) sites. Cover a terminal short piece by the last full length-\(L\) progression of the class. Every union of residue classes can then be covered by at most its cardinality divided by \(L\), plus \(q\), such progressions. Applying the upper bound both to a set and to its complement shows that the total variation distance between the residue distributions of a uniform point in \(A\cap P\) and a uniform point in \(P\) is at most \(\delta+(1+\delta)q2^{-t}\). For a union of selected joint cells from the residue partition and a partition of \(P\) into \(K\) intervals, the same endpoint extension pays at most \(qK\) extra progressions for the selected cells and \(qK\) for their complement. In particular the bound works for every modulus simultaneously, including odd moduli invisible to a single binary residue tree.

For an extremal cap the uniform product bound gives \(U=O_k(w^{a_k})\) with a Rankin exponent \(a_k<1\). Alternatively \(U\le D=\log(2^J/|A|)\) holds for every cap. In a potential counterexample to a Behrend-order upper estimate with \(D=o(\sqrt J)\), take \(w=\lfloor J/2\rfloor\) and \(D\ll t\ll J/D\) with both ratios diverging. On the same extracted progression of length at least \(2^{J/2}\) and density at least the original density, all residue histograms for \(q\le 2^{t/2}\) have discrepancy tending uniformly to zero. This includes every fixed inverse power of the original density. The deduction leaves open whether the initial loss in doubling persists for the extracted progression.

## Dense matchings can coexist with simultaneous residue uniformity

For every sufficiently large \(N\) there is a genuine three-term cap \(T\subset[0,N)\) with \(|T|\gg r_3(N)\) and the following two properties. First, for each \(1\le d\le\sqrt N\), there are \(\gg |T|\) solutions to \(x+z-2y=d\) with pairwise disjoint three-element supports. Whenever \(d\) is even, both endpoints can be required to be even and the midpoint variable odd. Second, fix the partition of \([0,N)\) into \(K=\lfloor N^{1/8}\rfloor\) consecutive bins of approximately equal widths. For every \(q\le N^{1/8}\), the joint laws of bin and residue modulo \(q\) under a uniform site in \(T\) and a uniform site in \([0,N)\) have total variation distance \(o(1)\), uniformly in \(q\). Thus extensive defect matchings can cross the same first binary split over many scales even when all these residue histograms agree asymptotically.

Take \(n=\lfloor N/100\rfloor\). Use a cap \(S\subset[0,n)\) of size \(s\gg r_3(n)\) with a matching of \(\gamma s\) disjoint, three-distinct-site triples at each positive integer defect up to \(\delta n\). This is the separate matching construction. [All-defect cap construction](Erdos142AllDefectCaps.md)

Choose by Bertrand a prime \(p\) with \(N/25<p\le N/12\) for large \(N\), so \(2n<p\). The image of \(S\) is a cyclic cap in \(\mathbb F_p\). Apply a uniformly random invertible affine transformation \(x\mapsto ux+b\). Set \(H=\lceil N/p\rceil\le25\). Independently for each transformed residue with standard representative \(z\), choose \(j\) uniformly from \(0,\ldots,H-1\). Keep \(z+jp\) if it lies below \(N\), and discard it otherwise. Every surviving integer progression projects to one in the cyclic cap, and each residue has at most one representative. Thus the surviving set \(T\) is a cap.

Before conditioning, every integer site has probability \(s/(Hp)\) of being retained. Distinct sites have nonpositive indicator covariance, by the uniform law of two distinct affine images in different residues and by mutual exclusion in a common residue. For any cell \(C\) let \(D_C=|T\cap C|-s|C|/(Hp)\). Then \(\mathbb E D_C^2\le s|C|/(Hp)\). Put \(m=sN/(Hp)\asymp s\). By Cauchy–Schwarz the summed mean-square bound for the joint histograms is
\[
 \mathbb E\sum_{q\le Q}\left(m^{-1}\sum_{C\text{ for }q}|D_C|\right)^2
 \le \frac{K}{m}\sum_{q\le Q}q.
\]
Condition on the standard representative of \(v=u^{-1}\) lying between \(1\) and \(\lfloor\delta n/\sqrt N\rfloor\). This event has probability \(\gg N^{-1/2}\), so the conditional expectation above is \(O(N^{1/2}KQ^2/m)=o(1)\) at \(Q=K=\lfloor N^{1/8}\rfloor\), using \(m=N^{1-o(1)}\). With probability tending to one, all the normalized histogram discrepancies tend uniformly to zero. The same bound controls \(|T|/m-1\), so normalization by the actual size preserves the conclusion. Partitioning \([0,N)\) into \(O(1)\) length-\(n\) intervals gives \(m\gg r_3(N)\).

For every \(d\le\sqrt N\), the source now has a matching at the ordinary defect \(vd\le\delta n\). Its transformed triples have base-representative defect \(d+ep\), with \(|e|\le2\). Choose the midpoint label \(j_y\in\{5,6\}\) that makes its lift odd, and the first endpoint label \(j_x\in\{5,6\}\) that makes its lift even. The label \(j_z=2j_y-j_x-e\) lies in \([2,9]\). It gives exact integer defect \(d\), and makes the last endpoint even whenever \(d\) is even. All three lifts lie below \(N\). Each prescribed triple consequently succeeds with probability at least \(25^{-3}\), independently on its disjoint supports. The probability that fewer than a constant times \(s\) triples succeed is exponentially small in \(s\). A union bound over \(d\le\sqrt N\) proves compatibility with all the histogram estimates. The construction is a paper argument and gives a fixed positive fraction of the interval maximum. The finite scale-selection statement for true maxima and arbitrary arithmetic steps is kernel-checked. [Dense progression selection](Erdos142DenseProgression.lean)
