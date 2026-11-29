# What a first doubling loss permits near an extremal progression-free set

Fix \(k\ge3\). Write \(r(n)=r_k(n)\), let \(\mathcal I_n\) consist of the subsets of \([0,n)\) containing no nonconstant \(k\)-term progression, and put
\[
 Z_n(w)=\sum_{A\in\mathcal I_n}w^{|A|},\qquad
 P_n(w)=\frac{\log Z_n(w)}{\log(1+w)}\quad(w>0).
\]
Then \(r(n)\le P_n(w)\). Restriction of a cap to two consecutive intervals gives \(P_{2N}(w)\le2P_N(w)\). Consequently, if \(P_N(w)\le r(N)+b\), a cap \(T\subset[0,2N)\) has excess in this weighted count of at most
\[
 D+2b,\qquad D=2r(N)-|T|.
\]
Even when \(T\) is an extremizer, an upper bound for the excess involves the actual loss \(2r(N)-r(2N)\).

## Conditioning on an arbitrary part of a genuine cap

For a cap \(T\subset[0,n)\) and \(S\subseteq T\), let
\[
 a_T(S)=\max\{|U|:U\subseteq[0,n)\setminus T,\ S\cup U\in\mathcal I_n\}.
\]
Let \(S\) be sampled from \(T\) with independent retention probability \(p=w/(1+w)\). Partition \(\mathcal I_n\) by exact intersection with \(T\). For each trace \(S\), its exterior parts include every subset of a maximizing \(U\). This gives the finite inequality
\[
 \mathbb E(1+w)^{a_T(S)}
 \le \frac{Z_n(w)}{(1+w)^{|T|}}
 =(1+w)^{P_n(w)-|T|}.
 \tag{1}
\]
In particular, \(\mathbb E a_T(S)\le P_n(w)-|T|\), and the probability that \(a_T(S)\) exceeds this bound by \(s>0\) is at most \((1+w)^{-s}\). The exact trace decomposition and inequality before division by \((1+w)^{|T|}\) are kernel-checked for arbitrary finite families. [Lean proof](Erdos142PinnedEntropy.lean)

There is a version for adaptive exchanges. Set \(U_0=T\). At each stage choose an exterior \(U_i\) disjoint from all previously exposed sets such that \(U_i\) together with all previously retained points is a cap. Retain each member of \(U_i\) with probability \(p\) independently given the past, and forbid the unused members permanently. For any finite number \(l\) of rounds,
\[
 \mathbb E(1+w)^{\sum_{i<l}|U_i|}\le Z_n(w),
 \qquad
 \mathbb E\sum_{1\le i<l}|U_i|\le P_n(w)-|T|.
 \tag{2}
\]
Indeed, conditional on fixed auxiliary choices of the algorithm, distinct complete histories yield distinct terminal retained sets. In the first round in which two histories differ, they retained different traces on the same exposed set, and later rounds cannot touch that set. Each history of total retained size \(b\) has probability \(w^b/(1+w)^{\sum |U_i|}\). Summing \(w^b\) over the histories proves (2), including the case of randomized choices independent of the trace draws. Thus a loss of \(D\) pays for at most \(D+2b\) sites in expectation across *all* exterior rounds at \(2N\).

The argument also localizes. For any ordinary arithmetic progression \(W\) in the interval,
\[
 \mathbb E(1+w)^{\sum_{i<l}|U_i\cap W|}\le Z_{|W|}(w).
 \tag{2a}
\]
Predraw the Bernoulli bits of all vertices, and condition on those outside \(W\). A first difference between two histories can now occur only on an exposed subset of \(W\). It survives in the terminal trace on \(W\), whose inverse image under the progression parametrization is an ordinary cap. The mass calculation in (2) uses only the bits queried inside \(W\). For a partition \(W_1,\ldots,W_j\) into such progressions, the nonnegative expected deficits \(P_{|W_i|}(w)-\mathbb E\sum_t|U_t\cap W_i|\) sum to the deficit on the entire partition. When this sum is \(o(r(N))\), every member with capacity comparable to \(r(N)\) is filled to relative error \(o(1)\) in expectation. This applies to each bounded residue partition and its subdivision into macroscopic intervals, provided those earlier chart capacities are sharp. Exponential Markov bounds also allow simultaneous upper tests from growing lists of charts.

## Independent sampling and shattering

Let \(\mathcal F\subseteq\mathcal I_n\) consist of sets of size at least \(m\). Suppose their traces on \(T\) realize all subsets of \(T\), where \(d=|T|\). For a Bernoulli-\(p\) sample \(R\) of the entire interval,
\[
 \mathbb E\,r_k(R)\ge pm+p(1-p)d.
 \tag{3}
\]
Given \(S=R\cap T\), choose \(A_S\in\mathcal F\) with exact trace \(S\). All of \(S\) survives and every one of the at least \(m-|S|\) other sites of \(A_S\) survives with conditional probability \(p\). This proves (3). In probability the same lower bound has an error \(O_{\Pr}(\sqrt{pm}+\sqrt{pd})\) when \(d\le m\), by binomial domination using exactly \(m-|S|\) exterior sites and the variance bound for \(|S|\). The argument allows arbitrary changes outside \(T\) when the trace changes.

Suppose that a sequence of earlier lengths \(N\) has a cap cover with maximum size \((1+\varepsilon_N)r(N)\), and log cover size at most \(\varepsilon_Nr(N)\), where \(\varepsilon_N\to0\). Such a cover follows on the one-sided flat windows with the quantitative parameter bounds in the sparse-sampling argument. Choose \(p\to0\) slowly enough that \(\varepsilon_N=o(p)\) and \(pr(N)\to\infty\). The cover bounds \(P_N(w)\le r(N)+o(r(N))\). It also bounds the size of the largest cap in the \(p\)-sample by \((1+o_{\Pr}(1))pr(N)\), by the binomial tail and a union bound with a slowly vanishing relative error. [One-sided scale comparison and container parameters](Erdos142SparseSampling.md)

For \(n=2N\), split the sample into its halves to get an upper bound \((2+o_{\Pr}(1))pr(N)\). Combining with (3), any shattered set has size
\[
 d\le 2r(N)-m+o(r(N)).
 \tag{4}
\]
If \(d>m\), use any shattered subset of size at most \(m\) for the stated probability calculation, or directly condition on \(|S|=O(pd)=o(m)\) when \(m\asymp r(N)\). In this application \(d\le r(2N)\le2r(N)\) because the trace \(T\) is realized by a cap. In particular, on the earlier length itself the families of \((1-o(1))r(N)\)-site caps have VC dimension \(o(r(N))\). At \(2N\), shattering more than the actual doubling loss by a positive fraction of \(r(N)\) rules out the preceding flat-window hypothesis.

## From an exterior capacity bound to a constructive approximation

There is a useful distinction between addability of each site and joint addability. Suppose a sparse container \(V\) contains \(T\), write \(e(V)\) for the number of genuine progressions in \(V\), and fix \(S\subseteq T\). Let
\[
 W=\{z\in V\setminus T:S\cup\{z\}\in\mathcal I_n\}.
\]
Every progression in \(S\cup W\) uses at least two vertices of \(W\). Keep each member of \(W\) with probability \(q\in[0,1]\), then erase one exterior site per surviving progression. This proves
\[
 a_T(S)\ge q|W|-q^2e(V),\qquad
 |W|\le 2\sqrt{a_T(S)e(V)}+2a_T(S).
 \tag{5}
\]
For the second bound take \(q=\min(1,\sqrt{a_T(S)/e(V)})\) when both quantities are positive. If either vanishes, the first inequality suffices by taking \(q=1\) or letting \(q\) decrease to zero.

The individually compatible sites inside \(V\), including \(T\), can be computed from \(V\) and \(S\). Greedily select a maximal matching of progressions inside these sites and erase every matched vertex. Each matched edge contains a different member of \(W\), so the resulting cap has at least \(|T|-(k-1)|W|\) sites. For fixed \(L\), the constructive container tree has \(e(V)=O_{k,L}(r(n))\) at each leaf. If a near-maximizer has a short trace with \(a_T(S)=o(r(n))\), (5) therefore gives relative accuracy \(1-o(1)\) by enumerating the short traces and taking the best decoded cap. Every fixed time exponent \(\eta>0\) is available when the traces have size \(o(r(n))\), by choosing the tree parameter \(L\) sufficiently large for that \(\eta\). A specified uniform running time \(2^{o(r(n))}\) requires the corresponding quantitative choice of \(L\) and the trace length. [Tree, fingerprint count, and matching algorithm](Erdos142CompletionSampling.md)

A near-maximizer at \(N\) with the one-sided cover above has such a short trace by (1). At \(2N\) the same proof leaves an exterior capacity as large as \(2r(N)-r(2N)+o(r(N))\). A multistage strategy collecting strictly more than this budget would prove a preceding loss. No such strategy is proved here for every genuine extremizer.

## Which enlargements survive a random trace at an arbitrary length?

The following estimate uses the fact that a pair of integer sites belongs to at most \(\binom{k}{2}\) nonconstant \(k\)-term progressions. It applies at every length. Put \(r=r(n)\), fix \(p,\varepsilon\in(0,1)\), take any cap \(T\subset[0,n)\), and form its Bernoulli-\(p\) trace \(S\). With probability \(1-\exp(-\Omega_{k,p,\varepsilon}(r))\), every exterior cap \(U\) for which \(S\cup U\) is a cap has the following property. There is \(Z\subseteq T\) with
\[
 |Z|\le\varepsilon r,\qquad e_k\big((T\setminus Z)\cup U\big)
 \le C_{k,p,\varepsilon}r .
 \tag{6}
\]
Here \(n\) is sufficiently large in terms of the fixed parameters. All points of \(U\) survive the erasure. The constant is independent of \(n/r\), and \(U\) may be selected in response to the actual sample. A further \(\varepsilon r\) erasures from \(T\) make its maximum degree in the union at most \(k C_{k,p,\varepsilon}/\varepsilon\).

**Testing all small subsets of an enlargement.** There is \(\delta=\delta(k,p,\varepsilon)>0\) such that the number of caps \(J\) with \(|J|\le\delta r\) has logarithm at most \(p^k\varepsilon r/(16k^2)\). To see this, stop the dyadic container proof at size \(2Lr\), at cost \(O_k(r/L)\) in log count. The caps of size at most \(\delta r\) in each container cost \(O(\delta r\log(eL/\delta))\). Take \(L\) large and then \(\delta\) small. [Morris, Ortega and Rué, proof of Theorem 5.4](https://arxiv.org/html/2607.17746v1#S5)

For each such \(J\) outside \(T\), form the hypergraph on \(T\) of the nonempty traces \(e\cap T\) of progressions in \(T\cup J\). If it has a matching of at least \(\varepsilon r/(4k^2)\) members, the chance that \(S\) contains none of these entire traces is at most \(\exp(-p^k\varepsilon r/(4k^2))\). Independence follows from disjointness of the traces. A union bound shows that every small \(J\) compatible with \(S\) has matching number smaller than this threshold, with the claimed probability.

**A sparse subfamily tests a large enlargement.** Fix such an \(S\), an exterior \(U\) with \(S\cup U\) a cap, and let \(E\) be the progressions in \(T\cup U\). Every edge meets both colors. Write \(q=\delta/4\) and \(B_k=k\binom{k}{2}\). Choose
\(\tau=q^{k-1}/(16k B_k)\).
Maximize the sum \(F=\sum_{e\in E} f_e\) of nonnegative edge weights bounded by \(\tau\), subject to \(\sum_{e\ni t}f_e\le1\) at every \(t\in T\). Existence follows by compactness. If \(F<\varepsilon r/k\), erase the \(T\)-sites of load one. There are at most \(kF\) of them. Every remaining edge has weight \(\tau\), since otherwise its weight could be increased, so at most \(F/\tau\) edges survive. This proves (6) in that case.

Suppose \(F\ge\varepsilon r/k\). Thin \(U\) at rate \(q\) to obtain \(J\), independently of everything else. Give edge \(e\) weight
\[
 \widehat f_e=f_e q^{-|e\cap U|}\mathbf 1_{\{e\cap U\subseteq J\}}.
\]
For \(t\in T\) let \(X_t=\sum_{e\ni t}\widehat f_e\) and \(\mu_t=\mathbb E X_t\le1\). Two summands have zero covariance if their \(U\)-parts are disjoint. For a given \(e\ni t\), at most \(B_k\) edges \(e'\ni t\), including \(e\), share a \(U\)-vertex with \(e\), by the pair codegree bound. Their covariance is at most \(f_e f_{e'}q^{-(k-1)}\). Hence
\[
 \operatorname{Var}(X_t)\le B_k\tau q^{-(k-1)}\mu_t .
\]
Discard all the sampled weights touching a \(T\)-vertex with \(X_t>2\). For \(x>2\) and \(0\le\mu\le1\), \(x\le2(x-\mu)^2\). The expected discarded mass is therefore at most \(2\sum_t\operatorname{Var}(X_t)\le F/8\). The remaining mass \(Y\) is always at most \(2r\), since each remaining edge touches \(T\). Also \(|U|\le r\), so the probability of \(|J|>\delta r\) decays exponentially in \(r\). For large \(n\) some realization has \(|J|\le\delta r\) and \(Y>F/2\).

The \(T\)-vertices in a maximal matching of surviving \(T\)-traces cover every surviving edge. Each vertex has remaining load at most two. This gives a matching of size greater than \(F/(4k)\ge\varepsilon r/(4k^2)\), contradicting the simultaneous test, because \(S\cup J\) is a cap. This proves (6).

**A reverse implication after erasing sites of \(T\).** Suppose \(T_0\subseteq T\) and an exterior \(U\) are caps and \(e_k(T_0\cup U)\le Cr\). Remove from \(T_0\) the at most \(\varepsilon r\) sites having degree greater than \(kC/\varepsilon\), obtaining \(T_1\). Every \(S\subseteq T_1\) then admits a compatible subset of \(U\) of size at least
\[
 |U|-(kC/\varepsilon)|S|.
 \tag{7}
\]
Each obstructing edge in \(S\cup U\) uses a point in \(S\), and one may remove one \(U\)-site per obstruction. In particular, the exterior obstruction persists for every \(o(r)\)-site trace of the trimmed source when \(C,\varepsilon\) are fixed. Equations (6) and (7) locate the unresolved case in genuine sparse unions of two caps, one of which can share all but an arbitrarily small fixed fraction of the prescribed extremizer. They do not show that such unions must or cannot occur near the extremal threshold.
