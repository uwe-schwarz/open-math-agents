# Interior completion and three-scale growth

There is a fixed function \(w:\mathbb N\to\{1,100\}\) whose weighted three-term-progression-free extremum
\[
 V(N)=\max_{A\subset[0,N),\,A\ {\rm cap}}\sum_{x\in A}w(x)
\]
satisfies \(\limsup V(4N)V(N)/V(2N)^2\ge24/(4+16/100)^2>1.38\). Every bounded-deficit weighted maximizer on the full ordinary interval has the same power-saving bound on the ordinary individually addable sites as the unweighted completion theorem. Its unweighted size is bounded below by a fixed multiple of \(r_3(N)\). This distinguishes the completion property from the desired curvature statement for the unweighted cardinality.

## One scale

Fix \(m\), take an ordinary maximum \(B\subset[0,m)\), and let \(s=|B|=r_3(m)\). Give weight \(K=100\) to every integer whose residue modulo \(2m\) belongs to \(B\), and weight one elsewhere. In \([0,2mt)\) write \(D_t\) for the heavy sites, and \(V_t\) for the maximum weighted value.

Any ordinary progression among heavy sites has a common low word \(b\in B\). Indeed, the midpoint defect of the three low residues is divisible by \(2m\) and has smaller absolute value, so these residues form an ordinary progression in \(B\). The equal-residue fibers are independent copies of the interval \([0,t)\). Hence their union has independence number exactly \(s r_3(t)\). More strongly, any cap inside \(D_t\) whose restricted cardinality deficit is at most \(d\) has at most \(td\) individually addable sites inside \(D_t\). Only the deficient fibers can contain such sites.

Since \(r_3(2mt)\le2ts\) by interval partition,
\[
 Ks r_3(t)\le V_t\le Ks r_3(t)+2ts .
\]
Here \(r_3(4)=3\), \(r_3(8)=4\), and \(r_3(16)\ge8\). The middle upper bound follows by enumerating the 56 five-site subsets and checking for a midpoint. The eight ternary words on three binary digits lie in \([0,16)\). Consequently
\[
 \frac{V_{16}V_4}{V_8^2}\ge \frac{24}{(4+16/K)^2}.
\]

Replacing \(B\) by its translate modulo \(2m\) preserves the argument. The original half-interval cap is a cyclic cap modulo \(2m\), so the common low residue conclusion survives translated wrap. Thus the curvature estimate holds separately for every phase. Under a uniformly random phase, each site's expected weight is \(1+(K-1)s/(2m)=1+o(1)\), and the weights converge to one in every fixed finite moment. Optimization still gives the same three-scale violation.

## One fixed weight at all lengths

Choose \(m_1\ge 2\) and \(m_{j+1}=m_j^4\). Use the preceding weight for \(m_j\) on \([32m_{j-1},32m_j)\), with the first annulus starting at zero. At lengths \(8m_j,16m_j,32m_j\), the difference of this fixed weight from the ideal single-scale weight is supported on the first \(32m_{j-1}\) sites. The resulting optimum changes by at most \(K r_3(32m_{j-1})\le32K m_{j-1}=o(r_3(m_j))\), using the ternary lower bound \(r_3(M)\gg M^{\log_3 2}\). The displayed lower bound on the limit superior follows.

## The same unconstrained geometric completion test

At any \(N\), let \(A\) be an actual integer cap with \(V(N)-\sum_{x\in A}w(x)\le d\). Let \(A'\) result from deleting at most \(l\) sites of \(A\). Its weighted deficit is at most \(d+Kl\). No family of \(d+Kl+1\) further sites can be added simultaneously while preserving progression-freeness, since each carries weight at least one. This is the only extremal input to the Hales–Jewett completion argument. If there were sufficiently many individually addable sites, the packed-coordinate-block theorem would produce this many simultaneously addable sites. The argument therefore bounds the full-interval individually addable set for \(A'\) by \(C_{d,l}(N+1)^{1-c_{d,l}}\), with positive constants independent of \(N\). [Geometric obstruction](Erdos142CompletionShapes.lean) · [Coordinate-block and completion theorems](Erdos142CompletionBlocks.lean)

Finally \(|A|\ge(r_3(N)-d)/K\) since \(V(N)\ge r_3(N)\). These weighted maximizers satisfy the unweighted geometric conclusion at all large scales. The weighted value and the unweighted extremal number remain different quantities. A curvature proof for the latter needs further information about uniform site costs or the comparison between maximizers at different lengths. [Equivalence of curvature and the periodic asymptotic](Erdos142ScaleCurvature.lean)

A fixed sparse set of compulsory sites also gives persistent curvature excess for ordinary unweighted cardinalities and an equal-weight packet replacement bound at the three tested lengths. [Sparse prescribed sites and three-scale growth](Erdos142PinnedCurvature.md)
