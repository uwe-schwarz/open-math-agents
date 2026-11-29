# The all-length upper bound in family 159

For each fixed \(k\ge 3\), the Lean development of OpenAI/math family 159 states that there are \(C,c,\eta>0\) such that, for all \(N\ge3\),

\[
r_k(N)\le C N\exp\!\big(-c(\log\log N)^{1+\eta}\big).
\]

Here \(r_k(N)\) is the actual maximum on \(\{1,\ldots,N\}\) with positive common difference. The proof attaches the quantitative conclusion and the divergent-reciprocal-sum conclusion to one conjunction. Its constants may depend on \(k\). [Model and definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L7-L41) · [Conclusion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L26-L39)

The preprint's Theorem 1.1 gives \(r_k(N)\le C_k N\exp(-c_k(\log N)^{\varepsilon_k})\). Its sufficient threshold for finding a progression at density \(\alpha\) is \(\log N\ge A_k(2+\log(1/\alpha))^{A_k}\). Inverting the displayed Lean bound gives a sufficient threshold of the form \(\log\log N\ge C_k'(2+\log(1/\alpha))^{1/(1+\eta)}\). For each fixed \(\varepsilon>0\), \( (\log\log N)^{1+\eta}=o((\log N)^\varepsilon)\). The formalization's scope page identifies the reciprocal-sum conclusion as its comparator target and leaves the preprint's quantitative assertion outside that target. [Manuscript, pp. 4–5](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md)

## Rate in the formal argument

Write \(p=\max(2,\log(2/\alpha))\) and let \(E\ge2\) be the power supplied by the relative lifting argument for the chosen discount. The instantiated parameters are \(K=E+1\) and \(q=1\). The level coefficient is \(1/(4\log K)\), the gain exponent is \(\nu=\log 2/(4\log K)\), and the iteration preserves the lower bound \(p^\beta+C_0\le\log\log N\) with \(\beta=1-\nu/2\). Bounded density ends the iteration. The conversion to an upper bound on extremal size uses \(\eta=1/\beta-1\). [Amplification parameters](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/AmplificationFinalCostGrowth.lean) · [Subquadratic descent and specialization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean#L198-L265) · [Conversion to extremal size](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Probability/DensityBoundFromInvariant.lean#L51-L94)

The precise cost of repeated amplification explains the gap. The formal recurrence is \(P_0=(2+p)^D\) and \(P_{j+1}=(2+P_j)^K\), so \(P_j\ge(2+p)^{D K^j}\). Extracting a patch at level \(j\) requires \(\log N\ge(2+P_j)^E\). At the preprint scale \(\log N\le p^A\), any legal \(j\) in this guarantee is bounded in terms of \(A,D,E,K\). Its guaranteed logarithmic density gain has order \(2^j\). The subsequent return to an ordinary progression allows a loss of order \(1+\log(d+1)\) in \(\log\log N\) for patch rank \(d\). An upper rank bound polynomial in \(p\) thus permits a loss of the same order as the entire budget \(\log\log N=O(\log p)\). [Source of the patch and size requirement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean#L372-L411) · [Return to an ordinary progression](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Sampling/ScoredPatchDensityStep.lean)

## Consequence for doubling

The bridge identifies the extremum with `Set.IsAPOfLengthFree.maxCard` from the pinned Formal Conjectures statement for every \(k\ge2\), including \(N=0\). Applied to the finite bound, it also gives \(b,\eta>0\) such that arbitrarily large \(j\) satisfy

\[
\log\frac{2r_k(2^j)}{r_k(2^{j+1})}
 \;\ge\; \frac{b}{j+1}[\log(j\log2)]^\eta .
\]

To see this, take \(L_j=\log(j\log2)\) and \(D_j=\log(2^j/r_k(2^j))\). The finite upper bound implies \(D_j-(c/2)L_j^{1+\eta}\to\infty\), so this adjusted sequence has strictly increasing steps arbitrarily far out. At those steps, convexity of the power and \(\log(j+1)-\log j\ge1/(j+1)\) give the displayed inequality with \(b=c/2\). In particular an eventual doubling ratio \(r_k(2N)/(2r_k(N))=1+O_k(1/\log N)\) is impossible. This leaves open whether the ratio tends to one. [Transfer and dyadic argument](upstream/Erdos142Family159Transfer.lean) · [Unconditional instantiations](upstream/Erdos142Family159Result.lean)

The source audit used commit `3344da59991ed94f9ba711217b29c1d760badfa6`, Lean 4.34.1, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. All 4,774 source blobs in the Progressions hierarchy matched their Git object hashes. The quantitative conclusion's import closure has 4,136 OAI modules, imports only Mathlib externally, and contains no declarations marked `axiom`, `sorry` or `admit`. Both sides of the equivalence use the genuine public source files. [Pinned Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)

The independent replay on phi completed on 2026-11-29. Lean checked all 4,136 OAI modules through `OAI.Combinatorics.Progressions.Results.Conclusions`, followed by the bridge against the pinned public definition. The bridge artifact was written at 2026-11-29T15:17:51Z. The final axiom reports for `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`, `Erdos142Family159.all_lengths_upper`, and `Erdos142Family159.all_lengths_dyadic_drops` each listed exactly `[propext, Classical.choice, Quot.sound]`. The replay resumed from 3,526 checked modules after a host reboot. [Bridge and final theorems](upstream/Erdos142Family159Result.lean)
