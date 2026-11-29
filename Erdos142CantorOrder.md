# Ternary cubes and changes of order type

Let \(P_t=\{\sum_{i<t} b_i3^i:b_i\in\{0,1\}\}\) and
\(p_t=(3^t-1)/2\). This is an integer 3-AP-free set with \(2^t\) elements
and diameter \(p_t\). An increasing integer relabeling preserves its
midpoint signs if it preserves the sign of \(x+z-2y\) for every three
retained sites.

## Branching can force macroscopic expansion

Retain a fraction \(1-\eta\) of \(P_t\), for \(t\ge1\). Any increasing
integer relabeling that preserves midpoint signs and removes unit gaps
has diameter \(w\) satisfying
\[
 w+\tfrac12\ \ge\ \tfrac52\,3^{t-1}(1-2\eta).
\]
Indeed, at every ternary split, the source gap between the two children
exceeds each child diameter. This remains true on taking arbitrary
subsets of the children. When both children are nonempty, midpoint-sign
preservation applied to the extreme and nearest points forces the target
gap to exceed both target child diameters. For a singleton child its
diameter is zero and the same inequality follows from strict order.
Since all coordinates are integers,
\[
 w+\tfrac12\ge \tfrac32\bigl((w_L+\tfrac12)+(w_R+\tfrac12)\bigr).
\]
At depth one an intact pair has target diameter at least two, while one
missing leaf makes the proposed right-hand side zero. The general
inequality follows by induction, using the average of the two child
deletion fractions whenever both children are nonempty. If either child
is empty the proposed right-hand side is nonpositive. In particular a
subset of relative size tending to one needs diameter at least
\((5/3-o(1))p_t\).

## The cost near the unrestricted maximum

For any integer cap \(A\subset[0,N)\) let \(X_j=\{x:x+P_j\subset A\}\)
and \(W_j=X_j+P_j\). There are exact, uniform bounds
\[
 |X_j|r_3(p_j+1)\le r_3(N),\qquad
 |W_j|r_3(p_j+1)\le2^j r_3(N).
\]
To see this, note that \(P_j+P_j=[0,2p_j]\) by digitwise addition.
Distinct starts are separated by more than \(2p_j\). Otherwise for their
positive difference \(d\) choose \(a,c\in P_j\) with
\(a+c=2p_j-d\), and take \(a<p_j\) by symmetry. The three points
\(x+a,x+p_j,x+d+c\) would form a genuine progression in \(A\).
Similarly, any three starts satisfying
\(|x+z-2y|\le2p_j\) must coincide. For nonnegative defect choose the
middle point offset \(p_j\) and for negative defect choose zero. The
sumset identity supplies endpoint offsets making an exact progression
in \(A\), whose degeneracy and the separation force equal starts.
One may therefore replace \(P_j\) at every start by any extremizer on
\([0,p_j]\). This proves both inequalities. The proof applies to every
motif \(M\subset[0,p]\) containing the two endpoints with
\(M+M=[0,2p]\).

Behrend's lower bound gives \(2^j/r_3(p_j+1)\to0\). Removing the single
set \(W_j\) also deals simultaneously with all punctured translates
at all depths \(t\ge j\):
\[
 |(x+P_t)\cap(A\setminus W_j)|\le(2^j-1)|(x+P_t)\setminus A|.
\]
The high digits partition the translate into disjoint copies of \(P_j\).
An intact copy is entirely removed, while every punctured copy contains
at most \(2^j-1\) surviving sites per missing site. Thus whenever
\(\eta_N\to0\) and the target depths grow, choose \(j\to\infty\) slowly
with \(2^j\eta_N\to0\). Removing \(o(r_3(N))\) sites then leaves
\(o(2^t)\) points in *each* original translate of occupancy at least
\((1-\eta_N)2^t\). These bounds and the quantifiers in the relative
cost are [kernel-checked](Erdos142CantorPruning.lean).

## Typical shifts permit simultaneous punctured cubes

In contrast, there is no positive uniform lower bound on the relative
matching number of cross progressions between two macroscopic
translates. This holds even when the translates overlap in their
ambient intervals.

Write \(q=3^t\), take \(d\in\mathbb Z/q\), and denote its ternary
digits in increasing order of significance by \(\delta_j\). Suppose
there are \(m\) pairs of consecutive digits \((2,0)\). There is a set
\(E_d\subset P_t\), of relative size
\(O(\exp(-c m^2/t))\) for an absolute \(c>0\), that meets every triple
\(a+c'-2b=d\pmod q\) with \(a,b,c'\in P_t\).

For the proof take bits \(a_j,b_j,c'_j\) and write the digit equations
as
\[
 a_j+c'_j=2b_j+\delta_j+e_j-3e_{j+1},\qquad e_0=0.
\]
Here \(e_{j+1}=\lfloor(2b_j+\delta_j+e_j)/3\rfloor\) is either zero
or one. The modular equation places no condition on the last carry.
Let \(Z=\{j:\delta_j=0\}\). On a zero-digit row with \(e_j=0\) the
endpoint sum is \(2b_j\). With \(e_j=1\) the endpoint sum is \(1-b_j\).
Also, if \(\delta_{j-1}=2\) and \(b_{j-1}=1\), then \(e_j=1\).

For independent fair bits \(b_j\), write
\(K=\sum_{j\in Z}e_j\) and \(Y=\sum_{j\in Z}e_j(b_j-1/2)\).
The \(m\) occurrences of \((2,0)\) are pairwise disjoint. Hence except
on a set of probability \(\exp(-m/8)\), at least \(m/4\) of their
preceding bits are one and \(K\ge m/4\). The flags \(e_j\) depend only
on earlier bits. Conditional Hoeffding applied to the martingale sum
therefore gives \(Y\ge-m/96\), except with probability
\(\exp(-2m^2/(96^2t))\). Ordinary Hoeffding bounds also give
\(\sum_{j\in Z}b_j\le |Z|/2+m/128\) except with probability
\(\exp(-2m^2/(128^2t))\). Summing the digit identities over \(Z\) now
gives
\[
 \sum_{j\in Z}(a_j+c'_j)
 =2\sum_{j\in Z}b_j-K/2-3Y\le |Z|-5m/64.
\]
At least one endpoint has at most \(|Z|/2-5m/128\) ones on \(Z\), an
exponentially atypical event for a uniform word. Include this lower
tail and the three exceptional middle-word events in \(E_d\). This
proves the claimed cover.

As a consequence, for some absolute \(\gamma>0\) and arbitrarily large
\(t\) there is an integer cap of size at least
\((1-o(1)) e^{\gamma t}2^t\) in an interval of diameter
\((1+o(1))p_t\), which is a disjoint union of translates of the same
\((1-o(1))\)-dense subset of \(P_t\). To construct it choose
\(M=\lfloor e^{\gamma t}\rfloor\) independent starts in
\([0,\lfloor q/t\rfloor)\). A uniform \(d\pmod q\) has at least
\(t/50\) occurrences of \((2,0)\) except with probability
\(e^{-c_1 t}\): count only disjoint pairs of digit positions, giving
a binomial law with \(\lfloor t/2\rfloor\) trials of success probability
\(1/9\). For every ordered index triple not all equal, its signed start
combination \(2x_j-x_i-x_l\) has point probabilities at most
\(1/\lfloor q/t\rfloor\) after conditioning on the other starts, since
some independent start has coefficient \(\pm1\) or \(\pm2\) and two is
invertible modulo \(q\). A union bound over at most \(M^3\) triples
gives starts for which all these displacements have at least \(t/50\)
occurrences. For \(\gamma\) sufficiently small, removing the union of
the corresponding \(E_d\) from \(P_t\) costs \(o(2^t)\). A mixed
progression, including a repeated point arising from intersecting
translates, would violate one of the covers. Within a single translate
the original ternary cube is cyclically progression-free, since
\(2p_t=q-1\). Consequently the resulting union is an integer cap.
Every subset of relative size tending to one keeps relative size
tending to one on at least one of its translates. The initial
diameter-expansion bound still applies. This example has a fixed
power saving in its cardinality compared with Behrend's lower bound
for the interval extremum.

## Uniformity in direction and branching

For each positive integer \(u\), the reinforced bound for the full occurrences
of \(uP_j\) has exactly the same right-hand side:
\[
 \left|\bigcup_{x\, :\, x+uP_j\subset A}(x+uP_j)\right|
 \,r_3(p_j+1)\le 2^j r_3(N).
\]
Repack all occurrences by \(x+uU\), where \(U\subset[0,p_j]\) is an
unrestricted extremizer. A progression in the replacement automatically
has start-coordinate defect divisible by \(u\). Dividing that defect by
\(u\) permits the same stencil witnesses in the three original occurrences.
If the three coordinates produced there are identical, all three starts
are congruent modulo \(u\). Within that residue row two starts cannot
overlap because their quotients differ by more than \(2p_j\).
This establishes the bound simultaneously across all rows. Summing gives
vanishing relative cost for any list of at most \(e^{cj}\) positive
directions with \(c<\log(3/2)\), with arbitrary magnitudes.
[Direction-uniform packing](Erdos142CantorPruning.lean)

A second extension permits independent choices at **every internal node**.
A tree of height zero is \(\{0\}\). At height \(i+1\), take arbitrary
height-\(i\) children \(L,R\) and form \(L\cup(d+R)\) with
\[
 3^i\le d\le 3^i+\left\lfloor(3^i-1)/4\right\rfloor.
\]
Write \(p_i=(3^i-1)/2\). The diameter of each such tree lies between
\(p_i\) and \(5p_i/4\), and it has \(2^i\) distinct leaves. For every
three height-\(i\) trees \(X,Y,Z\), with respective diameters \(p,q,s\),
one has the integer-interval identities
\[
 2\mathbin{\cdot}X-Y=[-q,2p],\qquad
 X+Z-2\mathbin{\cdot}Y=[-2q,p+s],
\]
where the dot denotes scalar dilation. For the first identity, write
\(d,e\) for the two leading offsets. The lower-level intervals associated
to the four leading shifts \(-e,0,2d-e,2d\) contain the corresponding
translates of \([-p_i,2p_i]\). Successive shifts differ by at most
\(3p_i+1\). Their union covers every integer from its actual minimum
to its actual maximum. For the second identity, at each fixed choice
of the midpoint's leading bit the four endpoint choices yield shifts
\(0,d,f,d+f\), with their common translation when the midpoint bit is
one. Adjacent shifts within either group differ by at most
\(\max(d,f)\), and all lower-level intervals contain the corresponding
translate of \([-2p_i,2p_i]\). The distance between the two groups,
when disjoint, is \(2e-d-f\le4p_i+1\); their combined intervals again
cover the whole range. The height-zero case starts the induction.

If \(x+M\) is a full physical occurrence in a cap and
\(p=\operatorname{diam} M\), the first identity shows that the only cap
sites in \([x-p,x+2p]\) are the leaves of that occurrence. Indeed, any
other site is of the form \(x+2a-b\) with \(a,b\in M\), yielding a
nonconstant progression. Two occurrences whose physical intervals
intersect must therefore agree: the smaller interval lies in this
expanded interval for the larger occurrence, and both leaf sets have
the same size. The second identity now permits replacing every
occurrence by an unrestricted cap from \([0,p_i]\), even across triples
of different shapes. Hence the bounds for the total population and
for punctured larger translates in the previous sections hold uniformly
over this entire family, with exactly the same constants and with no
factor for the number of shapes. [Lean proofs](Erdos142VariedTrees.lean)

The result also controls nearly minimal total widths without restricting
individual node offsets in advance. Consider any complete ordered binary
hierarchy in the integers with a gap strictly greater than both child
diameters at each split. Normalize each node diameter by writing
\(T(v)=(2\operatorname{diam}(v)+1)/3^{\operatorname{height}(v)}\).
Then \(T\ge1\) and at an internal node \(T\) dominates the average of
its children's values. Every right-child displacement at height \(i+1\)
is at least \(3^i\). If the upper displacement limit above is exceeded,
integrality gives \(4d\ge5\cdot3^i\). Since the right child has diameter
at least \(p_i\), this node satisfies \(T(v)\ge7/6\). Stop at the
first such node on each path, or at the leaf if there is none. Averaging
over the resulting partition of the leaves shows that the fraction
under stopped internal nodes is at most \(6(T(\mathrm{root})-1)\).
Replace each of these entire stopped subtrees by a standard ternary tree
at its original start. The result belongs to the varied family and
retains every other original leaf. Thus when the original total diameter
is \((1+o(1))p_t\), there is an allowed tree of the same height that
differs on only \(o(2^t)\) leaves. The same relative pruning conclusion
applies to these near-minimal-width order hierarchies.

Finally, on the unpunctured ternary cubes themselves an increasing
nonlinear relabeling does remove unit gaps with bounded displacement
and without any size loss. Fix a depth \(j\) at which a gap-free cap
\(U\subset[0,p_j]\) has \(2^j\) sites: such a depth exists by the
two-thirds lower bound and Behrend. In every complete low-\(j\) block
replace the leaves by \(U\) in increasing order. The mixed-defect
criterion preserves progressions, the blocks are separated by more
than \(p_j\), and no coordinate moves by more than \(p_j\). The
conclusion extends to any subset of such a union by restricting this
relabeling. This example allows changes of midpoint signs.

## A signed unit-defect law on a ternary cube

Put \(p_t=(3^t-1)/2\). The full cube \(P_t\) of \(2^t\) leaves supports a probability on triples of midpoint defect \(D=x+z-2y\in\{-1,1\}\) with
\[
  \mathbb E[\operatorname{sign}(D)(g(x)+g(z)-2g(y))]
  =\frac{g(p_t)-g(0)}{p_t}.
\]
Every vertex has expected load at most \(18/2^t\), counting repeated sites in a triple. This gives a cap satisfying both the discrepancy and load orders from the doubling obstruction. Its size \(2^t\) is a vanishing fraction of the interval maximum at this length.

To construct the unnormalized law of mass \(p_t\), start with mass zero at depth zero. At a join of two children of width \(p\), multiply each translated child law by \(3/2\). Add weight \(1/2\) on each of \((0,p,2p+1)\) and \((p,2p+1,3p+1)\). These have defects \(+1,-1\). Their total signed marginal on the displayed four sites is \((1/2,-3/2,3/2,-1/2)\). Adding the two child marginals leaves unit positive charge at \(3p+1\) and unit negative charge at zero. This calculation also holds at the first join, where some sites coincide. The total mass is \(3p+1=p_{t}\). At depth \(i\) below the root each site belongs to one block, whose two new triples deposit load at most \(3(3/2)^i\) at that site. Dividing their sum over \(0\le i<t\) by \(p_t\) yields the stated bound.
