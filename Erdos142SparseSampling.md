# Estimating the progression-free maximum from a smaller set

Write \(r_k(U)\) for the largest size of a subset of \(U\subseteq[N]\) containing no nonconstant \(k\)-term arithmetic progression, and put \(r_k(N)=r_k([N])\). The estimates below apply to a set of interval lengths of logarithmic density one. They give no value for the leading asymptotic of \(r_k(N)\) at every length.

Fix \(k\ge3\), put \(a=1/\lceil\log_2 k\rceil\), and choose \(0<b<1-a\). For \(t=\lfloor\log_2 N\rfloor\), define \(h=\lceil t^b\rceil\), \(m=2^{t-h}\), \(q=2^{-h/(4k)}\), and \(p=q^{1/4}\). For all sufficiently large \(N\) belonging to a set of logarithmic density one,

1. \(Nr_k(m)/m=(1+o(1))r_k(N)\).
2. If each element of \([N]\) is retained independently with probability \(p\) to form \(R\), then \(r_k(R)=(1+o(1))p r_k(N)\) with probability tending to one. On the same event, the number of progression-free subsets of \(R\) is \(2^{(1+o(1))p r_k(N)}\).

Both choices of input to the smaller extremal problem are independent of the unknown value of \(r_k(N)\). The deterministic interval in part 1 has the smaller running-time bound below. Part 2 transfers the extremal size and count to an unstructured random subset.

## Relative density across the relevant scales

Set \(f(j)=\log(2^j/r_k(2^j))\). Tiling into two halves makes \(f\) nondecreasing, and Behrend–Rankin gives \(f(j)=O_k((1+j)^a)\). In \(T\le t<2T\), each nonnegative increment of \(f\) occurs at most \(O(T^b)\) times in the sum of \(D_t=f(t+h)-f(t-h)\). Thus \(\sum_tD_t=O_k(T^{a+b})\). Put \(u=(1-a-b)/2>0\). At most \(O_k(T^{1-u})\) of these indices have \(D_t>T^{-u}\). Each interval \([2^t,2^{t+1})\) has bounded harmonic mass, so the lengths in the remaining intervals have logarithmic density one by summation over dyadic \(T\).

Write \(\rho(n)=r_k(n)/n\). Covering an interval by shorter intervals gives \(\rho(v)\le(1+w/v)\rho(w)\) for \(v\ge w\). Use \(v=2^{t+h},w=N\), then use \(v=N,w=m\). On the retained intervals,

\[
(1+m/N)^{-1}\rho(N)\le\rho(m)
=e^{D_t}\rho(2^{t+h})\le (1+O_k(t^{-u}))\rho(N).
\]

This proves part 1. The dyadic averaging and the two-stage container argument below also appear in a 2026 manuscript on the unweighted count at almost all lengths. Its main theorem estimates the mean excess in that count. [Pollard and OpenAI Codex, *Counting progression-free subsets at almost every logarithmic scale*](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d)

## Thinning the integer interval

Let \(r=r_k(N)\) and \(L=q^{-1/2}\). First cover the progression-free subsets of \([N]\) by a family of sets of size at most \(2Lr\), with log family size \(O_k(r/L)\). This follows by stopping Morris, Ortega and Rué's dyadic container construction when its size parameter first lies in \((L,2L]\). Its cost in log family size at each scale \(z\) is \(O_k(r/z)\), and these bounds form a geometric series. If \(N\le2Lr\), start with \([N]\) alone. [Morris, Ortega and Rué, proof of Theorem 5.4](https://arxiv.org/html/2607.17746v1#S5)

Inside each such set \(V\), apply their Theorem 3.6 to the induced AP hypergraph with parameter \(q\). A fingerprint has at most \(8k^2q|V|\) vertices, so the resulting family \(\mathcal C\) has

\[
\log|\mathcal C|=O_k(r/L+q Lr\log(e/q))=O_k(rq^{1/2}h).
\]

Every progression-free set is covered, and every final member admits a cover by subsets of size at least two whose total \(q\)-weight is at most \(q|C|\). Let \(\delta=C_k t^{-u}\), with \(C_k\) large enough that the preceding density comparison gives \(\rho(N)\ge(1-\delta/8)\rho(m)\). The other parameter condition in Proposition 4.1 holds since

\[
\delta^{-2}\log N\,(m/N)^{1/(2k)} = O_k(t^{1+2u}2^{-h/(2k)})=o(q).
\]

That proposition excludes such a cover for sets of size at least \((1+\delta)r\). Hence every final member has size at most \((1+\delta)r\). [Morris, Ortega and Rué, Theorem 3.6 and Proposition 4.1](https://arxiv.org/html/2607.17746v1#S4)

For each final member \(C\), the binomial upper-tail bound gives \(\Pr(|C\cap R|>(1+3\delta)pr)\le\exp(-c\delta^2pr)\), for large \(N\). The same bound applies by domination when the member is smaller. The union bound succeeds because \(q^{1/2}h=o(\delta^2p)\). A fixed extremal set retains at least \((1-\delta)pr\) vertices except with probability \(\exp(-c\delta^2pr)\). The Behrend–Rankin bound gives \(\delta^2pr\to\infty\). These two estimates yield the assertion about \(r_k(R)\). Every subset of a largest progression-free set in \(R\) is progression-free, and every progression-free subset of \(R\) belongs to a set \(C\cap R\). These facts give the matching lower and upper bounds for the number of subsets in part 2.

## Cost of evaluating the smaller extrema

One can enumerate just the progression-free subsets of any finite vertex set in polynomial time per generated subset, by extending each subset in increasing order and testing the new vertex for a forbidden progression. Part 2 bounds the time for the random evaluator by \(2^{(1+o(1))pr}\operatorname{poly}(N)\) with probability tending to one. For part 1, the all-length counting theorem of Morris, Ortega and Rué bounds the time by \(2^{O_k(r_k(m))}\operatorname{poly}(N)=2^{O_k(2^{-h}r)}\operatorname{poly}(N)\) on the retained lengths. These estimates give both procedures a running time of \(2^{o(r)}\) there. Identifying every exceptional length or achieving the same accuracy on them would require additional information. [Morris, Ortega and Rué, Theorem 1.4](https://arxiv.org/abs/2607.17746)

## An estimate valid at every length

For the same Bernoulli model, there is also a weaker estimate without the exceptional scales. Suppose \(p=p(N)\to0\) and \(pr_k(N)\to\infty\). Then, with probability tending to one,

\[
(1-o(1))pr_k(N)\ \le\ r_k(R)\ \le\ pr_k(N)\exp\!\big(O_k((\log(1/p))^a)\big).
\]

For the upper bound, write \(I_j\) for the number of progression-free \(j\)-subsets of \([N]\). The prescribed-size count in the appendix of the 2026 manuscript gives \(\log I_j\le j\log(r/j)+C_kj(\log(er/j))^a\) for \(1\le j\le r\). For \(j=\lceil pr\exp(2^{a+1}C_k(\log(1/p))^a)\rceil\), one has \(j\le r\) for large \(N\) and \(\log(er/j)\le2\log(1/p)\). The expected number of surviving independent \(j\)-sets is \(p^jI_j=o(1)\), giving the upper estimate. Concentration on one fixed extremal set gives the lower estimate. The approximation factor at every length grows subpolynomially in \(1/p\). [Pollard and OpenAI Codex, appendix, equation (6)](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d)
