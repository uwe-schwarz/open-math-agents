# Supersaturation just above the progression-free maximum

Fix \(k\ge3\), write \(r=r_k(N)\), and let \(e(B)\) count the nonconstant ascending \(k\)-term progressions in \(B\subset[0,N)\), once per initial site and step.

## An exact condition for a sparse induced estimate at every length

The following two assertions are equivalent.

1. For every fixed \(\epsilon>0\), the minimum of \(e(B)/r\) over \(|B|\ge(1+\epsilon)r\) tends to infinity as \(N\to\infty\).
2. There are probabilities \(p_N\to0\) with \(p_Nr\to\infty\) such that for an independent Bernoulli sample \(U_N\subset[0,N)\), the largest progression-free subset of \(U_N\) has size \((1+o_{\Pr}(1))p_N r\).

For necessity, if the first assertion fails, restrict along the witnessing subsequence to \(B\) of size \(\lceil(1+\epsilon)r\rceil\) with \(e(B)\le Cr\). Its sampled vertex count is \((1+\epsilon+o_{\Pr}(1))pr\) by the binomial variance bound. Its expected number of surviving progressions is at most \(Cp^kr=o(pr)\). Deleting one point from each surviving progression gives an independent subset larger than \((1+\epsilon/2)pr\) with probability tending to one.

For sufficiency, use the dyadic container construction of Morris, Ortega and Rué, whose Behrend hypothesis holds for every fixed \(k\). Stop at size at most \(2Lr\), where \(L\) tends to infinity sufficiently slowly. Its size estimates (a)–(c) give a family covering all independent sets with log cardinality \(O_k(r/L)\). If \(N\le2Lr\), one container, the full interval, suffices. Apply their Theorem 3.6 separately inside each of these containers with parameter \(q=L^{-2}\). Each fingerprint has at most \(O_k(qLr)\) elements, so refinement adds \(O_k(qLr\log(1/q))=O_k(r\log L/L)\) to the log cardinality. [Morris, Ortega and Rué, Theorem 3.6 and proof of Theorem 5.4](https://arxiv.org/html/2607.17746v1).

Every final container \(C\) has a cover of its progressions by sets of size at least two with total \(q\)-weight at most \(q|C|\). Discard cover elements larger than \(k\), since they cover no progression. Each remaining cover element lies in at most \(\binom{k}{2}\) progressions. Indeed its smallest two elements and their positions determine the entire progression. Each cover element has weight at least \(q^k\), and hence
\[
 e(C)\le\binom{k}{2}q^{1-k}|C|\le 2\binom{k}{2} L^{2k-1}r .
\]
For a fixed \(\epsilon\), the first assertion lets \(L\) tend to infinity so slowly that every final container has size less than \((1+\epsilon)r\). Diagonal selection gives \(\epsilon_N\to0\), \(L_N\to\infty\) with the same conclusion. Write \(\ell_N=o(1)\) for the resulting log family size divided by \(r\). Choose \(p_N\to0\), \(p_N r\to\infty\), and \(\delta_N\to0\) with \(\delta_N^2p_Nr\to\infty\) and \(\delta_N^2p_N\gg\ell_N\), where the ratio in the last inequality tends to infinity. A Chernoff bound and union bound over the containers imply that every sampled container has size at most \((1+\epsilon_N+\delta_N)p_Nr\) with probability tending to one. Intersecting one fixed maximum with the sample gives the matching lower estimate.

For the selected \(p_N\), the same containers give at most \(2^{(1+o(1))p_Nr}\) independent subsets of the sample with probability tending to one. A depth-first enumeration that adds vertices in increasing order visits each such subset once, using only polynomial work per subset. Since \(r=N^{1-o(1)}\) and \(p_N\to0\), this yields randomized work \(2^{o(r)}\) with high probability, conditional on the supersaturation assertion and on the chosen sampling rate.

There is a deterministic equivalent using the independent-set polynomial \(Z_N(\lambda)=\sum_{I\ {\rm progression\text{-}free}}\lambda^{|I|}\). The first assertion is equivalent to existence of a sequence \(\lambda_N\to0\), \(\lambda_Nr\to\infty\), with \(\log Z_N(\lambda_N)\sim r\log(1+\lambda_N)\). Forward, use the final containers and choose \(\lambda_N\) slowly enough that their log count is \(o(\lambda_N r)\). The lower bound comes from the subsets of one extremizer. Conversely, for a set \(B\) witnessing failure of supersaturation, sample its vertices at rate \(p=\lambda/(1+\lambda)\). The events excluding each progression are decreasing, so Harris's inequality bounds the probability of being progression-free below by \((1-p^k)^{e(B)}\). Thus
\[
 \log Z_N(\lambda)\ge |B|\log(1+\lambda)+e(B)\log(1-p^k)
                  \ge (1+\epsilon-o(1))r\log(1+\lambda).
\]
This rules out the proposed polynomial asymptotic for every vanishing positive activity along that subsequence.

The same first assertion implies the Cameron–Erdős counting estimate \(2^{(1+o(1))r}\), by counting subsets within the final containers. The equivalence supplies no unconditional choice of \(p_N\) at every length. Even an estimate of the extremum on a sparse random set is an optimization problem; the equivalence by itself gives no independently evaluable closed cardinal asymptotic.

## Sparse common differences and shorter integer intervals

For positive integers \(p,H,I\) with \(N\le pHI\), let \(e_{p,H}(B)\) count the progressions in \(B\) whose step is divisible by \(p\) and less than \(pH\). Then
\[
       |B|\le Ip\,r_k(H)+e_{p,H}(B).                                         \tag{1}
\]
Partition the interval into \(I\) blocks of \(pH\) sites, then split each block by residue modulo \(p\). Removing the initial vertex of every counted progression leaves a progression-free set in each of the \(Ip\) charts of length \(H\). This proof and the following prime bound are kernel-checked. [Integer chart proofs](Erdos142SparseSupersaturation.lean)

For every integer \(Q\ge100^4\), some prime \(p\le Q\) satisfies
\[
 |B|\le p\,r_k(\lfloor N/p\rfloor+1)
          +\frac{4\log(N+1)}{Q}\,e(B).                                       \tag{2}
\]
In (1) use \(I=1,\ H=\lfloor N/p\rfloor+1\). Weight each prime \(p\le Q\) by \(\log p\). Each step \(d>0\) contributes weight at most \(\log d\), since the distinct primes dividing \(d\) have product at most \(d\). The sum of all prime weights up to \(Q\) is at least \(Q/4\). Take a prime minimizing the number of progressions with divisible step. The argument in fact gives the sum of \(\log d\) over all the progressions in place of \(e(B)\log(N+1)\).

In particular, if
\[
 \max_{p\le Q,\ p\ {\rm prime}} p\,r_k(\lfloor N/p\rfloor+1)\le (1+\epsilon/2)r,
\]
then \(|B|\ge(1+\epsilon)r\) implies \(e(B)/r\ge \epsilon Q/(8\log(N+1))\). Taking \(Q=\lceil(\log(N+1))^2\rceil\) gives divergence wherever the extremal density is relatively flat throughout this range. Earlier prime-grid supersaturation theorems hold on suitable sequences of scales, with stronger covering conclusions. [Balogh, Liu and Sharifzadeh](https://arxiv.org/abs/1605.03172) and [Morris, Ortega and Rué, Proposition 4.1](https://arxiv.org/html/2607.17746v1#S4).

Combining this prime-divisor estimate with the two refinements above recovers the sharp Cameron–Erdős counting exponent on a set of lengths of logarithmic density one, including for three and four terms. This counting conclusion was already announced on 2026-11-27 by Pollard and OpenAI Codex. Their proof stops the same dyadic container procedure early, then samples a padded prime-step grid against the second cheap cover. They give a logarithmic mean-excess bound and estimates on shorter ranges. Their stated theorem concerns counts, while the equivalences above also cover vanishing-activity partition functions and sparse random induced extrema. [Pollard and OpenAI Codex, Theorem 1](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d)

The finite argument also charges all moduli simultaneously. With an arbitrary finite list of positive moduli and chart parameters \(H_p,I_p\) satisfying \(N\le pH_p I_p\),
\[
 \sum_p\Lambda(p)\,[|B|-I_p p r_k(H_p)]_+ \le \sum_{(a,d)\in E(B)} \log d.
\]
Here \(\Lambda\) is the von Mangoldt function. Each surviving edge contributes at most its total divisor weight \(\sum_{p\mid d}\Lambda(p)=\log d\). This handles prime powers and independently varying inner scales. [All-moduli inequality](Erdos142SparseSupersaturation.lean)

There is a more specific necessary condition on an exceptional sequence where \(e(B)=O(r)\). Suppose \(|B|\ge(1+\epsilon)r\) and \(r_k(\lfloor N/t\rfloor)\sim r/t\) for every fixed positive integer \(t\). For any fixed modulus \(p\) and integer \(J\ge1\), set \(I=J\) and \(H=\lceil N/(pJ)\rceil\) in (1). Increasing the length by one changes the extremal number by at most one. It follows that at least \((\epsilon-o(1))r\) progressions have step divisible by \(p\) and less than \(N/J+O(p)\). Taking a factorial for \(p\), and letting both parameters increase along a sufficiently slow diagonal, yields linearly many progressions at steps divisible by every fixed integer eventually and of size \(o(N)\). This condition is consistent with large steps having many small prime factors. Equation (2) restricts how far such concentration can persist without a density increase in an actual shorter interval.

## Sparse sets from circle lifts and a density drop

Let a measurable circle mask of measure \(\rho\) have a bounded nonnegative real lift of the character \(x\mapsto Mx\). Assume every cyclic \(k\)-term progression in the mask is affine in the lifted coordinates. Fix any integer \(b\) coprime to \(M\). A uniformly translated \(b\)-grid gives an alphabet with at least \(b\rho\) hits. The integer digits \(u=\lfloor b\psi(\beta+j/b)\rfloor\) have distinct residues modulo \(b\). Indeed each residue equals \(Mj+\lfloor bM\beta\rfloor\) modulo \(b\). A modular progression in these residues gives an ordinary affine progression in the lifted digits. The lift produces an integral slope after multiplication by \(b\), so taking the floor preserves the progression.

Write \(S\) for this finite set of digits, with all its values in \([0,W)\). For every \(k\)-free \(A\subset[0,n)\), form \(B=bA+S\subset[0,bn+W)\). Then
\[
                 |B|=|A||S|,\qquad e(B)=|A|e(S).
\]
Indeed in any progression of \(B\) the digits form an ordinary progression, and subtracting them shows that the high coordinates in \(A\) form an ordinary progression as well. All high coordinates coincide, even when their putative slope is negative. Every internal digit progression in every copy does occur. These identities and the circle-to-grid transfer are kernel-checked. [Finite digit proofs](Erdos142SparseDigit.lean)

Consequently, divergent near-threshold supersaturation would force
\[
    \liminf_{n\to\infty}\frac{r_k(\lfloor un\rfloor)}{u r_k(n)}\ \ge\ \rho
       \qquad\text{for each fixed real }u>0 .
\]
First take \(u=b\). A fixed strict deficit below \(\rho\) supplies a superthreshold set from an extremizer in the construction, with \(e(B)=O_b(r_k(n))\). Extending the ambient interval by the fixed \(W\) changes its extremum by at most \(W\). For general \(u\), take arbitrarily large fixed \(b\equiv1\pmod M\), and partition the constructed interval into \(J=\lfloor b/u\rfloor+1\) intervals of length at most \(\lfloor un\rfloor\) for all sufficiently large \(n\). A densest piece supplies at least \(b\rho r_k(n)/J\) sites and still has \(O_b(r_k(n))\) progressions after translation. A fixed number of intervals of length \(\lfloor un\rfloor\) covers \([0,n)\), so \(r_k(n)=O_u(r_k(\lfloor un\rfloor))\). Let \(b\) grow through fixed constants, giving the stated lower limit. The known rectifying masks yield \(\rho\to1\) as the progression length grows. This conclusion about a fixed length remains conditional on supersaturation there. [Circle mask construction](Erdos142Synchronizer.lean)

## Displacing the sites of a sparse proposed counterexample

Let \(B\subset[0,N)\) have size at least \((1+\epsilon)r\), and fix integers \(p,H\) with \(H\ge k\). Pad the interval to the next multiple of \(pH\), costing at most \(r_k(pH)\) in extremal capacity by subadditivity. Inside each consecutive block of \(pH\) sites, uniformly permute each residue class modulo \(p\), independently across rows. The cardinality is preserved exactly. Every permuted copy has a matching of at least \((\epsilon r-r_k(pH))/k\) disjoint progressions, since a maximal matching covers all progressions and deleting its vertices yields a cap.

Given an ordered tuple of distinct original sites \(x_0,\ldots,x_{k-1}\), expose the first two images. The others would all be prescribed if these sites were to be an ascending progression after permutation. At each exposure at least \(H-k+1\) positions remain available in the site's row. Its probability of becoming an ascending progression is at most \((H-k+1)^{-(k-2)}\). Every successful tuple obeys
\[
  x_j-x_0-j(x_1-x_0)\equiv0\pmod p,\qquad
  |x_j-x_0-j(x_1-x_0)|\le 2j p(H-1)\quad(2\le j<k).
\]
This follows by applying the affine identity to the images and then using the bound \(p(H-1)\) on each displacement.

In particular the distribution of one maximum matching of every permuted copy pulls back to a fractional matching on such tuples. Its total weight is at least \((\epsilon r-r_k(pH))/k\), its weight at every vertex is at most one, and each ordered tuple has weight at most \((H-k+1)^{-(k-2)}\). If \(e(B)\le Cr\), all original exact progressions, including reversed orderings, account for at most \(2Cr(H-k+1)^{-(k-2)}\) weight. Both orientations must be counted because an ordered tuple can change direction under the shuffle. A positive fraction of the matching weight therefore has at least one nonzero defect for \(H\) sufficiently large in terms of \(k,C,\epsilon\) and \(r_k(pH)\le\epsilon r/2\). In one actual shuffled matching, a positive fraction of its disjoint tuples then have nonzero defect. For \(k=3\) pigeonhole gives one signed nonzero multiple \(mp\), \(|m|\le4(H-1)\), with \(\gg_{C,\epsilon}r\) pairwise vertex-disjoint triples \(x+z-2y=mp\). For larger \(k\) the same pigeonhole step applies to the entire vector of defects. This statement concerns exact integer offsets and applies without a regularity assumption on the profile of \(r_k\). It does not force any additional copies with zero defect.

## Interaction with a nearly extremal cap inside the proposed set

There is an additional finite entropy bound when a sparse set \(B\) contains an independent subset \(A\) close to the ambient maximum. Let \(|B\setminus A|=m>0\), suppose the induced \(k\)-AP hypergraph on \(B\) has \(E\) edges, and put \(D=\lceil 2k(k-1)E/m\rceil\). Join two sites whenever some progression of \(B\) contains both. At most \(m/2\) outside sites have degree greater than \(D\), since the total degree is at most \(k(k-1)E\). Greedily take a set \(P\) independent in this pair graph from the remaining outside sites, obtaining \(|P|\ge m/(2(D+1))\).

For \(U\subset P\), adjoin every point of \(U\) to an arbitrary subset of \(A\) avoiding its neighbors. The result is independent. A potential progression meeting \(U\) cannot meet it twice, and every other point of a potential progression meeting it once would be a forbidden neighbor. The resulting sets distinguish \(U\) by intersection with \(P\). Thus for every \(\lambda>0\)
\[
 Z_B(\lambda)\ \ge\ (1+\lambda)^{|A|}
   \prod_{x\in P}\left(1+\frac{\lambda}{(1+\lambda)^{|N(x)\cap A|}}\right)
 \ \ge\ (1+\lambda)^{|A|}
       \left(1+\frac{\lambda}{(1+\lambda)^D}\right)^{m/(2(D+1))}.
\]
The product bound allows overlaps among the excluded neighborhoods. If \(E\le Cr\) and \(|B|\ge(1+\epsilon)r\), then \(m\ge\epsilon r\) for every independent \(A\subset B\). Sharp unweighted Cameron–Erdős counting at these lengths would force \(|A|\le(1-c+o(1))r\), where
\[
  c=\frac{\epsilon}{2(D_0+1)}\log_2(1+2^{-D_0}),\qquad
  D_0=\left\lceil2k(k-1)C/\epsilon\right\rceil .
\]
Thus a sparse superthreshold witness that contains an almost extremal subset is incompatible with sharp unweighted counting. The argument permits a sparse witness whose own maximum stays below the ambient maximum by a fixed fraction.

For the digit construction above the disjoint-copy identity also gives \(Z_{bA+S}(\lambda)=Z_S(\lambda)^{|A|}\), since independence can be checked separately in every copy. In particular sharp unweighted counting at every length would imply \(\liminf_n r_k(bn)/r_k(n)\ge\log_2 I_k(S)\) for each fixed rectifying alphabet. This last bound can exceed the cardinality of a largest progression-free subset of the digit alphabet.

## An interval separator for a sparse progression hypergraph

Let \(B\subset[0,N)\), with \(|B|=O(r)\) and \(e(B)\le Cr\). For each ascending \(k\)-term progression, charge \(+1\) at each outermost position and \(-1\) at its second and penultimate positions, counting the repeated center twice for \(k=3\). Write \(w(v)\) for the net charge at \(v\). Direct expansion gives
\[
 2(k-2)\sum_{(a,d)\in E(B)}d^2=\sum_{v\in B}w(v)v^2.
\]
Split the integers into intervals of width \(W\), with uniformly random boundary offset modulo \(W\). A progression crosses an interval boundary with probability at most \((k-1)d/W\). Some offset therefore has at most
\[
 \frac{k-1}{W}\sqrt{e(B)\sum_{(a,d)\in E(B)}d^2}
\]
crossing progressions. The sum of the exact independent-set maxima on its pieces is an upper bound for the maximum on \(B\). The gap is at most the number of crossing progressions, since deleting one site per crossing progression suffices after selecting one maximizer from each piece. Both quantities are computable from the input.

For a piece \(B_0\) in any interval of width \(W\), thinning at rate \(q\) and deleting one point per surviving progression gives \(r_k(W)\ge q|B_0|-q^k Cr\). Taking \(q=(r_k(W)/(Cr))^{1/k}\) when this is at most one shows
\[
 |B_0|\le 2(Cr)^{1/k} r_k(W)^{1-1/k}.
\]
When \(W=o(N)\), the ratio \(r_k(W)/r_k(N)\) tends to zero. To see this, multiply a length-\(W\) cap by a high cap digit in radix \(2W\). This gives \(r_k(N)\ge r_k(W)r_k(\lfloor N/(2W)\rfloor)\), and the second factor tends to infinity. The sparse pieces thus each have \(o(r)\) sites.

If \(\sum_v|w(v)|=o(r)\), the square-sum identity gives \(\sum d^2=o(rN^2)\). A width \(W=o(N)\) can then make the crossing count \(o(r)\). For example, write \(s=\sum d^2/(rN^2)\) and use \(W=\lceil N\max(s^{1/4},N^{-1/2})\rceil\). Enumerating all subsets separately on the pieces gives upper and lower estimates differing by \(o(r)\) in \(2^{o(r)}\operatorname{poly}(N)\) time. The argument also applies if the charge is large but its signed second moment is \(o(rN^2)\). At an exceptional length where independent site sampling overestimates the interval extremum, this criterion still allows a candidate sparse container to be evaluated to the specified additive accuracy. A proof that all potentially optimal containers admit suitable separators would be required for an unconditional all-length algorithm.

## A constructive consequence of sharp unweighted counting

There is a weaker hypothesis for constructing large genuine caps than for the Bernoulli estimate. If the Cameron–Erdős unweighted count is sharp at every length, then for each fixed \(\eta>0\) there is a deterministic search, independent of the unknown value of \(r\), that outputs a genuine cap of size \((1-o(1))r\) with time \(2^{\eta r}\operatorname{poly}_k(N)\) for all sufficiently large \(N\).

Fix a sufficiently large constant \(L\), and set \(D=L^{3(k-1)}\). Start with the whole interval. On a current set \(V\) of \(v\) sites and \(e\) progressions, stop if \(e\le Dv\). Otherwise apply the constructive container algorithm of Saxton and Thomason to reduce the edge count by a factor of at least two, retaining all independent sets among the resulting children. For \(\tau\) a sufficiently large \(k\)-dependent constant times \((v/e)^{1/(k-1)}\), the codegree hypothesis of their Corollary 3.6 holds. Indeed every set of at least two sites belongs to at most \(\binom{k}{2}\) progressions, making the codegree function \(O_k(v/(e\tau^{k-1}))\) when \(\tau<1\). Their fixed-uniformity build algorithm takes polynomial time per fingerprint tuple. Enumerate all allowed small tuples and discard any output whose edge count fails the halving test. The valid tuples cover all independent sets. The log of the number of tuples examined per node is \(O_k(v\tau\log(e/ v))\). Choosing \(\tau\) dyadic at this scale also suffices. [Saxton and Thomason, Corollary 3.6 and Section 4](https://arxiv.org/pdf/1204.6595)

Morris, Ortega and Rué's Proposition 5.3 implies \(e>v(v/r)^{3(k-1)}\) when \(v/r\) exceeds a constant depending only on \(k\), since the edge set itself would otherwise be a cheap cover. Hence every terminal set has \(v=O_k(Lr)\), and \(e=O_{k,L}(r)\). To count the search, group the nodes along any root-to-leaf path by dyadic vertex sizes \(v\in[V,2V)\). At each internal node in this tier \(e/V\gtrsim_k\max(D,(V/r)^{3(k-1)})\), using the preceding supersaturation bound only when \(V\gg_k r\). Edge counts along the tier halve, so the sum of the node log branching bounds there is
\[
 O_k\!\left(V\,\frac{\log(2+U)}{U^{1/(k-1)}}\right),
 \qquad U=\max\{D,(V/r)^{3(k-1)}\}.
\]
This follows by summing over dyadic values of \(e/V\), whose power decay dominates the logarithm. Summing over \(V\le Lr\) uses \(\sum V=O(Lr)\); summing over \(V\ge Lr\) uses convergence of \(\sum_{j\ge0}(2^jL)^{-2}\log(2^j L)\). The total log branching bound along any path is \(O_k(r\log L/L^2)\). The tree depth is \(O(\log N)\). The same estimate bounds its total log number of leaves and examined fingerprints up to polynomial factors: assign probability \(1/b\) to each of the \(b\) attempts at a node, treating a rejected attempt as a terminal node. Each terminal attempt has probability at least the reciprocal of the maximal branching product along a path. [Morris, Ortega and Rué, Proposition 5.3](https://arxiv.org/html/2607.17746v1#S5)

At each surviving leaf, compute a maximal matching and return the set left after deleting its vertices. Keep the largest resulting cap. Some leaf \(C\) contains an actual maximum \(A\). Since \(e(C)=O_{k,L}(r)\), the preceding extra-site entropy estimate shows \(|C\setminus A|=o_{k,L}(r)\) whenever \(\log_2 I_k(N)=(1+o(1))r\). Each edge of its matching needs a distinct member of \(C\setminus A\), so the algorithm removes only \(o_{k,L}(r)\) vertices there. The time bound follows on choosing a fixed \(L\) large enough for the prescribed \(\eta\). A single independently specified run with time \(2^{o(r)}\) would need quantitative control of how fast the counting error vanishes, or another uniform argument. Without the counting hypothesis, the finite algorithm still returns a genuine cap, and a failure by a fixed relative amount certifies a fixed excess in the logarithmic count depending on \(k,L\) and that amount.

## Returning a near-maximal set and certifying its size

The same deterministic search has an unconditional guarantee on a set of lengths of logarithmic density one. Its answer there is an actual subset of the original interval of size \((1-o(1))r\). It also produces an integer upper bound \(U\) for every length, allowing direct verification of the relative gap on any particular run.

Fix \(a=1/\lceil\log_2 k\rceil\) and \(0<b<1-a\). Take \(h=(\log N)^b\), a dyadic integer \(D\asymp e^h\), and \(Q=\lceil e^{2h}\rceil\). Stop the edge-halving tree at \(e(C)\le D|C|\). Let \(U\) be the largest leaf size, and let \(G\) be the largest cardinality of a greedy cap obtained from a leaf. Always
\[
 G\le r\le U,qquad k r\le G+(k-1)U .
\]
Indeed a leaf containing a maximum has at most \(|C|-r\) disjoint progressions, so deleting their vertices costs at most \(k(|C|-r)\). The finite greedy procedure and these inequalities are formalized separately. [Greedy certificates](Erdos142SparseGreedy.lean)

Write \(t=\lfloor\log_2N\rfloor\), choose \(s=\lceil C_k(1+t)^b\rceil\) sufficiently large that \(p\le Q\) implies \(N/p\ge2^{t-s/2}\), and set \(f(t)=\log(2^t/r_k(2^t))\). This nondecreasing sequence is \(O_k((1+t)^a)\). Uniformly for \(T\le t<2T\), telescoping gives
\[
 \sum_{t=T}^{2T-1}\big(f(t+s)-f(t-s)\big)=O_k(T^{a+b}).
\]
In particular, away from a set of dyadic shells of logarithmic density zero, this difference is \(O_k(t^{-u})\), where \(u=(1-a-b)/2>0\). For all \(p\le Q\), tile the interval of length \(\lfloor N/p\rfloor+1\) by intervals of length \(2^{t-s}\) and tile \([0,2^{t+s})\) by intervals of length \(N\). The relative endpoint errors are \(O_k(2^{-s/2}+Q/N)\). Thus
\[
 \max_{p\le Q}p r_k(\lfloor N/p\rfloor+1)\le(1+O_k(t^{-u}))r
\]
on those shells. This regularity calculation uses the same Behrend–Rankin and dyadic averaging input as the sparse interval estimate. [Scale comparison](Erdos142SparseSampling.md)

Apply the prime sampling inequality (2) to each leaf. Its right-hand error is at most \(4D\log(N+1)|C|/Q=o(t^{-u}|C|)\), so all leaves have at most \((1+O_k(t^{-u}))r\) sites. The returned cap and upper certificate have the same relative accuracy. The preceding fingerprint cost bound, with \(L=D^{1/(3(k-1))}\), gives total work
\[
 \operatorname{poly}_k(N)\exp\!\left(O_k\!\left(rh e^{-2h/(3(k-1))}\right)\right)=2^{o(r)}.
\]
The output includes its own cardinality lower bound, since the algorithm returns the cap itself. A scalar extrapolation from the extremum of a shorter interval would not supply that witness.

There is also a uniform adaptive version under the divergent near-threshold supersaturation assertion of the first section. Try dyadic thresholds \(D=2^j\) in decreasing order starting with the first power at least \(N\), keeping the largest greedy output and the smallest upper bound from the completed runs. Stop when \(U\le(1+1/\lceil\log_2(2+j)\rceil)G\). If no trial with a sufficiently large threshold succeeds, an exact exhaustive computation can be used as fallback. For each fixed sufficiently large \(D\), leaves have \(O_{k,D}(r)\) sites and progressions. Divergence of supersaturation therefore forces the maximum leaf size to be \((1+o_D(1))r\); hence this fixed trial succeeds for all sufficiently large lengths. The threshold actually reached tends to infinity. The stopping tolerance consequently tends to zero, and the \(O(\log N)\) trials together cost \(2^{o(r)}\) by the preceding tree estimate. The algorithm does not use a rate of convergence, an oracle for \(r\), or a nominated subsequence. Its all-length accuracy *and* subexponential time remain conditional. On the unconditional logarithmic-density-one lengths above the trial with \(D\asymp e^h\) already meets the stopping test; one can run that fixed trial to get the stronger displayed quantitative gap.

## Extracting a cap directly from any sparse leaf

There is a separate unconditional guarantee in terms of the actual small interval extremum. Suppose \(B\subset[0,N)\), \(|B|=v\), and \(e(B)\le Dv\), where \(D\ge1\). Write \(m=\lceil D\rceil\) and choose a maximum cap \(S\subset[0,m)\). Take a prime \(P>\max(N,16m)\) at most twice that maximum plus a constant, and put \(s=\lfloor P/(8m)\rfloor\). The field mask consists of the intervals of residues \([4sj,4sj+s)\), one for each \(j\in S\). All representatives are below \(P/2\). Sample a field affine function \(x\mapsto ux+t\) with independent uniform \(u,t\), and retain the vertices of \(B\) whose images hit this mask.

In any retained progression the ordinary representatives satisfy the midpoint equation on each consecutive triple. Indeed it holds modulo \(P\), and both sides are strictly below \(P\). Stripping the offsets in \([0,s)\) shows that the band labels satisfy the exact midpoint equation, because every multiple of \(4s\) of absolute value less than \(2s\) vanishes. The labels therefore make a constant sequence by progression-freeness of \(S\). The first two images of a nonconstant original progression are independent uniform field points, so its probability of surviving is at most \(|S|(s/P)^2\). Deleting one site per surviving progression leaves an independent set of expected size at least
\[
 v r_k(m)\frac{s}{P}\left(1-D\frac{s}{P}\right)
 \ \ge\ \frac{7}{128}\,v\frac{r_k(m)}m .
\]
The last inequality uses \(1/(16m)\le s/P\le1/(8m)\). The finite extraction inequality is kernel-checked. [Pair sampling and guarded digits](Erdos142SparseExtraction.lean) Enumerating the \(P^2\) affine functions and the progressions makes the selection deterministic. The computation of the small reference cap takes \(2^{O(m)}\operatorname{poly}(m)\) by direct enumeration. O'Bryant previously obtained quantitative bounds for arbitrary integer sets in terms of their average progression count via a thin-annulus construction. The displayed comparison uses the actual small interval extremum and a single coordinate. [O'Bryant, *Thick subsets that do not contain arithmetic progressions*](https://math.colgate.edu/~integers/n18/n18.pdf)

At every length this cap-extraction procedure applied to the largest terminal leaf of the effective search gives a cap of size at least \((7/128)\,U r_k(m)/m\). Moreover \(v/r\le(128/7)m/r_k(m)\) for *any* subset with \(e(B)\le Dv\). The Behrend–Rankin bound implies \(v/r\le\exp(O_k((1+\log D)^a))\). Consequently an internal tree node with \(y=e/v\ge D\) has \(v\le r\exp(O_k((1+\log y)^a))\). To sharpen the branching cost estimate, group edges along the entire path by dyadic total edge count \(e\). For \(e\le rD\), one node with \(y\ge D\) costs at most \(O_k(eD^{-1-1/(k-1)}\log D)\), and summing geometrically costs \(O_k(rD^{-1/(k-1)}\log D)\). For \(e>rD\), the identity \(e/r=yv/r\le y\exp(O_k((1+\log y)^a))\) implies \(y\ge(e/r)\exp(-O_k((1+\log(e/r))^a))\); when \(y>e/r\) this inequality already holds. Therefore the cost at this edge scale is at most \(r(e/r)^{-1/(k-1)}\exp(O_k((1+\log(e/r))^a))\). The resulting dyadic sum is bounded by \(rD^{-1/(k-1)}\exp(O_k((1+\log D)^a))\), since \(a<1\). Thus the search, including extraction from the largest leaf, takes
\[
 \operatorname{poly}_k(N+D)\left[\exp\!\left(rD^{-1/(k-1)}e^{O_k((1+\log D)^a)}\right)+2^{O(D)}\right].
\]
For any independently selected \(D\to\infty\) with \(D=o(r)\), its output has subexponential work in \(r\) at every length. Choosing \(D\) to increase sufficiently slowly gives an arbitrarily slowly diverging all-length multiplicative approximation factor. A simple ordinary digit product of exact smaller-interval caps already gives such a coarse factor. The extra property of the search is that the same output mechanism returns asymptotically sharp, verifiable near-maximizers on the regular scales above.

## Separating the common differences

Let \(V\) be any finite set of integer sites, and let \(D\) contain \(h\) positive strides. Join two sites when their difference in absolute value belongs to \(D\). Fix \(q>1\). For every \(R\) satisfying
\[
 K=\binom{2h+R}{R}<q^R,
\]
there are disjoint pieces of \(V\), each of size at most \(K\), with no edge between different pieces and at least \(|V|/q\) retained sites. The same bound holds for balls in every induced subgraph. Each walk of length at most \(R\) determines an endpoint by summing a multiset of \(R\) increments from \(\{0\}\cup D\cup(-D)\), padding with zeros. Thus every radius-\(R\) ball has at most \(K\) sites. Starting at any available site, some pair of consecutive balls up to this radius has size ratio at most \(q\). Keep the inner ball, discard its shell, and repeat outside both. [Finite piece bounds](Erdos142DirectionSeparator.lean)

Let \(T\) be the union of the pieces. Let \(E\) contain the initial site of every progression in \(V\) whose stride lies outside \(D\). Write \(G\) for the sum of the unrestricted progression-free maxima on the individual pieces. The unrestricted maximum on \(V\) lies between \(G-|E|\) and \(G+|V\setminus T|\). For the lower bound take a maximum on each piece and erase the marked starts. Every remaining progression would use a listed stride, so its consecutive vertices would all belong to one piece. For the upper bound restrict any optimum to \(T\) and count the discarded sites. The piecewise maxima are computable by finite pair tests. [Kernel-checked two-sided certificate](Erdos142DirectionSeparator.lean)

In particular, suppose \(|V|=O(r_k(N))\), \(h=o(\log r_k(N))\), and all but \(o(r_k(N))\) progressions in \(V\) have a stride on this list. The starts of the exceptions then cost \(o(r_k(N))\). For each fixed \(q>1\) one may take \(R=C_q(h+1)\), where \(C_q\) is sufficiently large. Indeed \(\binom{2h+R}{2h}\le(e(2h+R)/(2h))^{2h}\) for \(h>0\), while \(q^R\) grows exponentially in \(C_q h\). Taking \(q\downarrow1\) slowly gives \(K=\exp(o(\log r_k(N)))\) and a gap of \(o(r_k(N))\). The pieces can be found by breadth-first search. Exact enumeration on each piece takes total time at most \(\operatorname{poly}(N)2^K\). The two errors are visible from the input. Taking the most frequent strides minimizes the number of exceptional progressions for each prescribed list size. Whether every potentially optimal sparse input admits such a reduction or another sufficiently accurate certificate remains open.
