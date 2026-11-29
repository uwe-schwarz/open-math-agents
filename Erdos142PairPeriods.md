# Gluing progression-free sets across a variable gap

Write \(r_k(n)\) for the largest size of a \(k\)-term-progression-free subset of \([0,n)\), with \(k\ge3\). Two estimates control different features of the progressions created when joining sets.

## One-sided extensions

For a cap \(A\subset[0,N)\) and \(2\le m\le\lceil k/2\rceil\), let \(E_m^+(A)\) consist of the distinct sites \(e=x+md\ge N\) for which \(d>0\) and \(x,x+d,\dots,x+(m-1)d\in A\). Every positive integer \(H\) gives

\[
 2H|A|\le H r_k(2N+H)+2|E_m^+(A)|r_k(H),\qquad
 2|A|\le r_k(2N)+3r_k(|E_m^+(A)|+1).
\]

Reflect a second copy of \(A\) by \(z\mapsto 2N+t-z\), where \(0\le t<H\). Delete from both copies every source site whose reflected value is in \(E_m^+(A)\). Any progression meeting the two copies has at least \(m\) consecutive terms on one side. By symmetry, take its longer side first. Its first term on the other side would be the extension of the preceding \(m\) terms and would have been deleted. For a fixed exterior value \(e\), the indices \(t\) where it coincides with a reflected site form a translate of a subset of \(A\), hence occur at most \(r_k(H)\) times. This proves the first inequality. Take \(H=|E_m^+(A)|+1\) and split off the final \(H\) positions to obtain the second.

Consequently, if at every length one can choose a cap of size \((1-o(1))r_k(N)\) with \(|E_m^+(A)|=o(N)\), then \(r_k(N)\sim N\rho_k(N)\), where \(\rho_k(N)\) is the maximum periodic density avoiding progressions of steps up to \(N\). The implication uses \(r_k(o(N))=o(r_k(N))\) and the doubling criterion. The existence of the required caps remains open. [Lean proof](Erdos142BoundaryRuns.lean) · [Periodic density and doubling](Erdos142Doubling.md)

An exhaustive branch-and-bound calculation on `phi` measured the smallest number of distinct right extensions at each of three cardinalities. Here \(m=\lceil k/2\rceil\) and \(R=r_k(40)\). These are finite computations outside Lean.

| \(k\) | \(R\) | minimum at \(R\) | minimum at \(R-1\) | minimum at \(R-2\) |
| --- | --- | --- | --- | --- |
| 3 | 15 | 36 | 28 | 19 |
| 5 | 28 | 11 | 10 | 8 |
| 7 | 35 | 11 | 10 | 8 |

The search takes \(k\) and \(N\) as its two arguments. For example, compile `experiments/boundary_runs.cpp` with `c++ -O3 -std=c++20 experiments/boundary_runs.cpp -o /tmp/boundary_runs` and run `/tmp/boundary_runs 3 40` to reproduce the first row. [Search source](experiments/boundary_runs.cpp)

## A prescribed pair in a crossing progression

Let \(C\) be a finite \(k\)-cap of nonnegative offsets. Place a cap \(A_c\) at displacement \(cq\) for each \(c\in C\). Mark every site by its original coordinate and its source label. For positive \(L\), as \(q=b+Lt\) varies through \(0\le t<H\), a specified ordered pair of marks can occur together in a progression using two or more source labels at most \(k^3|C|r_k(H)\) times.

Indeed, fix the two positions in the progression. Some third label deviates from the affine line through the first two labels. Otherwise all labels along the progression lie in an affine progression in \(C\) and therefore coincide. For any choice of the third position and its label, the corresponding source site moves with nonzero rational slope as a function of \(t\). A progression of \(k\) hitting times would give a nonconstant progression in that source cap. Summing over the three positions and the third label gives the bound.

Suppose the translated marks occupy distinct locations in \([0,W)\) at every trial period. If every mixed progression either hits an exceptional site in a set \(Z_t\) or contains a pair on a fixed list \(P\), then their total number of marks \(M\) satisfies

\[
 H M\le H r_k(W)+\sum_{t<H}|Z_t|+|P|k^3|C|r_k(H).
\]

For each period, delete the exceptional sites and the first mark of every listed pair that actually occurs. The surviving marks form a cap. The bound permits unrelated source caps and requires the pair list to be common to all periods. [Lean proof](Erdos142PairPeriods.lean)
