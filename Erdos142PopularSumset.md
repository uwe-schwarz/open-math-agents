# How many pairs of a progression-free set can a small sumset carry?

Write \(r_k(N)\) for the maximum size of a subset of the integers from 0 to \(N-1\) without a nonconstant \(k\)-term arithmetic progression. Let \(A\) be such a set and write \(R=|A|\).

## Fixed proportions of the pair sums

If \(T\) contains the sum of at least \(15R^2/16\) ordered pairs in \(A^2\), there is an integer \(M\) with
\[
 R\le 4r_k(32M),\qquad M R^2\le4|T|^3.
\]
If \(T_+\) and \(T_-\) contain the respective sums and signed differences of the ordered pairs, with at most \(R^2/8\) misses in total across the two tests, then
\[
 R\le 4r_k(32M),\qquad MR\le2|T_+||T_-|.
\]
Both inequalities hold for every \(k\ge3\). If \(R\ge c\,r_k(N)\) for fixed \(c>0\), the inequality \(r_k(3n)\ge2r_k(n)\) shows that \(M\gg_c N\).

For the first bound discard each row \(x\) for which more than \(R/4\) sums \(x+b\) miss \(T\). At least half the rows remain. Write \(D\) for these rows. For any \(x,y\in D\), at least \(R^2/4\) choices of \(b,d\in A\) give three members \(x+b,b+d,d+y\) of \(T\). Their alternating sum is \(x+y\). For a fixed pair \(x,y\) the outer two entries recover \(b,d\). Hence \(M=|D+D|\) satisfies the claimed cubic bound. The midpoint-reflecting model in Erdos142SumsetModel gives the other inequality. For the signed estimate discard each row in which the two tests have more than \(R/4\) failures combined. Each \(x,y\) in the remaining half of the rows then has at least \(R/2\) representations \(x+y=(x+b)+(y-b)\) with both entries in the target sets. The Lean kernel checks these arguments in [Erdos142PopularSumset.lean](Erdos142PopularSumset.lean).

## A bound for the entire multiplicity distribution

For each integer \(s\), let \(\sigma(s)\) be the number of ordered pairs \(x,z\in A\) such that \(x+z=s\). For any integer \(H\) and prime \(q\) with \(1\le H\le q\),
\[
 r_k(H) \ \ge\
 \frac{RH}{q}\left(1-\frac{2R}{q}
    -\frac4q\sum_s\min\left(1,\frac{H\sigma(s)}q\right)\right).                 \tag{1}
\]
The following circle argument gives the constants in (1). A separate finite-field proof is kernel-checked for all \(k\ge3\). Its exact integer inequality, with \(q\) prime and \(H\le q\), is
\[
 (q-1)HRq\le q^3 r_k(H)+14RH\left((q-1)R+\sum_s\min(q-1,H\sigma(s))\right).
\]
Here the first random map rounds a prime-field dilation into the lower half of the target field, so that modular midpoint equalities lift to integer midpoint equalities. A second independent affine map samples \(H\) sites in the target. The verified finite analogue of the inverse estimate is \(H R\le1024L r_k(H)\), where \(L=|T|+R\), provided \(H\le128L\) and \(H\sum_{s\notin T}\sigma(s)\le128L^2\). [Finite sampling and histogram proofs](Erdos142HistogramModel.lean)

Choose \(u\) uniformly in the real circle and write \(g(x)=\lfloor q\{ux\}\rfloor\) as a residue modulo \(q\). Independently choose \(v\in\mathbb F_q\) and \(d\in\mathbb F_q^\times\) uniformly. Call the \(H\) residues \(v+jd\), with \(0\le j<H\), the chart. Each point has probability \(H/q\) of inclusion. For a prescribed pair of distinct residues the probability of inclusion is \(H(H-1)/(q(q-1))\), by the unique affine map taking one ordered pair of distinct residues to another.

Count the elements of \(A\) whose rounded residue is in the chart. Their expected number is \(RH/q\). Keep one source per residue. When \(x\ne y\), equality of their rounded residues requires \(\|u(x-y)\|_{\mathbb R/\mathbb Z}\le1/q\), an event of probability at most \(2/q\). The expected loss from collisions in the chart is at most \(2R^2H/q^2\).

Delete the middle point of each three-term progression of chart indices whose three source values fail the integer midpoint equation. To bound the number of deletions, fix a source \(y\) for the middle point and an endpoint sum \(s=x+z\). Only \(s\ne2y\) contributes. The congruence \(g(x)+g(z)=2g(y)\bmod q\) requires \(\|u(s-2y)\|_{\mathbb R/\mathbb Z}\le2/q\). This has probability at most \(4/q\), since multiplication of a uniform circle element by a nonzero integer preserves its distribution.

Given \(u\), chart membership of such a triple requires both \(g(y)\) and an endpoint residue distinct from \(g(y)\) to occur in the chart. There are at most \(\sigma(s)\) choices for that endpoint. The chart probability is at most
\[
 \frac Hq\min\left(1,\sigma(s)\frac{H-1}{q-1}\right)
 \le \frac Hq\min\left(1,\sigma(s)\frac Hq\right).
\]
This bound holds uniformly in \(u\), including each \(u\) satisfying the rounding condition. Summing the product over \(y,s\) bounds the expected number of distinct deleted midpoints from above. In any \(k\)-term progression of surviving chart indices, every consecutive triple would lift to a genuine midpoint equation. Its source values would form an ordinary progression of distinct integers, ascending or descending. Either order contradicts the \(k\)-term progression-freeness of \(A\). This proves (1).

For example, take positive integers \(H,t\) satisfying
\[
 4t\,r_k(H)\le R,\qquad 8R\le tH,
\]
and choose a prime \(tH\le q\le2tH\). Then \(r_k(H)\le RH/(2q)\) and \(2R/q\le1/4\). Equation (1) forces
\[
 \sum_s\min\bigl(\sigma(s),t\bigr)\ \ge\ \frac{t^2H}{32}.                       \tag{2}
\]
Indeed, first bound \(\sum_s\min(1,H\sigma(s)/q)\ge q/16\). Multiply by \(q/H\), and use \(q/H\le2t\) to replace the truncation by \(t\) at a cost of two.

There is also a direct restricted-sumset corollary. Suppose \(A\ne\varnothing\), \(T\) has \(m\) sites, and a proportion \(\varepsilon\le1/2\) of the ordered pairs have sum outside \(T\). Then \(R\le2m\). Choose a prime \(64m\le q\le128m\). Each \(s\in T\) contributes at most one to the sum in (1), and its complement contributes at most \(H\varepsilon R^2/q\). Consequently every positive integer
\[
 H\le 64m,\qquad \varepsilon H R^2\le (64m)^2/16
\]
satisfies \(r_k(H)/H\ge R/(256m)\). Thus \(m/R\) determines an interval density which must persist up to scale comparable to the smaller of \(m\) and \((m/R)^2/\varepsilon\).

For \(k=3\), if \(R\ge c\,r_3(N)\), \(m=o(N)\) and \(N\to\infty\), the cutoff \(H=64m\) cannot persist. Otherwise iteration of \(r_3(3n)\ge2r_3(n)\) would contradict \(r_3(64m)\ge R/4\). Applying the sixth-root upper estimate at the other cutoff yields
\[
 \log(1/\varepsilon)
 \ll_c (1+\log(m/R))^6\bigl(1+\log(2+\log(m/R))\bigr)
\]
for \(m/R\ge1\) and sufficiently large \(N\). The constants can absorb bounded \(m/R\) and rounding of \(H\). This conclusion allows a vanishing proportion of missed pairs when \(m/R\) diverges. Such a conclusion alone leaves open the doubling limit and the cardinal asymptotic in Erdős #142.

Shao's almost-all Balog–Szemerédi–Gowers theorem gives a complementary conclusion when the ratio of the restricted sumset size to the source size is bounded. Its removal parameter depends on that ratio and the requested vertex loss. [Xuancheng Shao, *On an Almost All Version of the Balog–Szemerédi–Gowers Theorem*](https://arxiv.org/abs/1811.10707).

## Missed pairs for a fixed fraction of the true maximum

For any fixed \(c>0\) and \(k\ge3\), suppose \(A\subset[0,N)\) has size \(R\ge c\,r_k(N)\). Let \(m=|T|=N/G>0\) with \(G\to\infty\). Then for some absolute \(\gamma>0\) and sufficiently large \(N\) the number of ordered pairs whose sum misses \(T\) is at least a constant multiple of
\[
       \min\{R^2,\ N\exp(\gamma(\log G)^2)\}.                                  \tag{3}
\]
Thus the expansion of the full sumset, which gives order \(N\) missed pairs by taking one witness per site, extends to multiplicities greater than every fixed power of \(G\).

The finite ingredient is also available with all integer parameters. If \(r_k(N)\le c_0R\), \(2KH\le N\), \(H\le128L\), and \(1024c_0 L< H r_3(K)\), then \(H\sum_{s\notin T}\sigma(s)>128L^2\). The kernel also checks the explicit square exponent. Given \(4\cdot2^{d^2}\le N\) and \(4096 c_0 2^{8d}L<N\le256\cdot2^{d^2}L\), it gives \(N\sum_{s\notin T}\sigma(s)>256\cdot2^{d^2} L^2\). The choice of \(d\) as a small constant multiple of \(\log G\) recovers (3) from these inequalities. [Finite model](Erdos142HistogramModel.lean) and [verified squared exponent](Erdos142HistogramGrowth.lean)

It suffices to consider \(\varepsilon\le1/2\). In this case \(m\ge R/2\), by counting the at most \(R\) witnesses of each sum. Behrend's lower bound \(r_3(n)\ge n\exp(-C\sqrt{\log n})\) for large \(n\) gives \(G\le (2/c)\exp(C\sqrt{\log N})\). Choose
\[
 K=\lfloor\exp(\lambda(\log G)^2)\rfloor,\qquad
 H=\lfloor N/(2K)\rfloor
\]
with an absolute \(\lambda>0\) small enough that \(K\le\sqrt N\) and \(K/r_3(K)\le\sqrt G\) for sufficiently large \(N\) and \(G\). Then \(K/G\to\infty\) and \(H\le 64m\).

The independent digit construction gives \(r_k(N)\ge r_3(K)r_k(H)\). Indeed take all \(x+2Hy\) with \(x\) in a \(k\)-free set in \([0,H)\) and \(y\) in a three-free set in \([0,K)\). In any progression the second differences of the low digits are divisible by \(2H\) and have absolute value smaller than \(2H\). Both digit sequences would therefore be affine and would have to be constant. It follows that
\[
 \frac{r_k(H)}H \le \frac{4K}{c\,r_3(K)}\frac RN
              \le \frac{4\sqrt G}{c}\frac RN
              < \frac{R}{256m}
\]
for sufficiently large \(G\). The restricted-sumset corollary to (1) now gives \(\varepsilon H R^2>(64m)^2/16\). Since \(H\le N/(2K)\), the number of misses exceeds \(512NK/G^2\), which implies (3), for instance with \(\gamma=\lambda/2\). In the case \(\varepsilon>1/2\), half the total number of pairs gives (3) directly.

## Independent endpoints and additive energy

Let \(A\subset[0,N)\) have size \(R\ge c\,r_k(N)\), and put \(\alpha=R/N\). The additive energy \(E(A)=\sum_s\sigma(s)^2\) satisfies, for each fixed \(\epsilon>0\),
\[
 E(A)\ll_{c,\epsilon} R^3\alpha^{1/(8+\epsilon)}.                               \tag{4}
\]
For independent uniformly distributed \(X,Y\in A\), Cauchy–Schwarz consequently gives
\[
 \sup_{|T|\le CR}\Pr(X\pm Y\in T)
 \ll_{c,C,\epsilon}\alpha^{1/(16+2\epsilon)}.                                  \tag{5}
\]
The difference multiplicities have the same squared sum by rearranging the equation defining additive energy. For \(k=3\), applying (5) with \(T=2A+1\) and \(T=2A-1\) controls the mixed midpoint triples created by replacing every \(a\) with \(2a\) and \(2a+1\). The upper bound on their count, of order \(R^2\alpha^{1/(16+2\epsilon)}\), does not give deletions of order \(o(R)\).

For the proof of (4), write \(K=R^3/E(A)\). Reiher and Schoen give a subset \(D\subset A\) of size at least \(R/(2\sqrt K)\) and satisfying \(|D-D|\ll K^4|D|\). Plünnecke's inequality applied with summand \(-D\) gives \(|D+D||D|\le |D-D|^2\). Thus \(|D+D|\ll K^8|D|\). [Christian Reiher and Tomasz Schoen, *Note on the theorem of Balog, Szemerédi, and Gowers*](https://arxiv.org/abs/2308.10245).

Set \(v=|D|/R\). The exact sumset model, digit packing, and Behrend's bound imply, for every fixed \(\delta>0\),
\[
 |D+D| \gg_{c,\delta} N v^{1+\delta}.
\]
Indeed write \(w=32|D+D|\) and suppose \(w<N/4\), the other case being immediate. Take \(J=\lfloor N/(2w)\rfloor\), so \(J\ge N/(4w)\). The digit bound shows \(r_k(N)\ge r_3(J)r_k(w)\). The exact model gives \(r_k(w)\ge|D|/2\), whence \(r_3(J)\le 2/(cv)\). Behrend's estimate gives \(r_3(J)\gg_\delta J^{1/(1+\delta)}\). Rearrangement proves the lower bound on \(|D+D|\). Comparing it with the upper bound and using \(v\ge1/(2\sqrt K)\) now gives \(1/\alpha\ll_{c,\delta}K^{8+\delta/2}\), proving (4). This argument uses the published Balog–Szemerédi–Gowers bound in addition to the two verified finite modeling theorems.

## Repeated matchings with forbidden sums

The missed-pair estimate also controls the joint law of pairs selected to avoid a prescribed small set of sums. Fix \(\eta>0\). For \(T\) of size \(N/G\) with \(G\to\infty\), every subset \(B\subset A\) with \(|B|\ge\eta R\) has at least
\[
  F=C_{\eta,c}\min\{(\eta R)^2,\ N\exp(\gamma(\log G)^2)\}
\]
ordered pairs whose sum lies outside \(T\), by (3). Pair vertices greedily, discarding loops and every edge used in earlier rounds. In the first \(\lfloor F/(4R)\rfloor\) rounds at most \(R+F/4\) ordered pairs are excluded in each remaining subset. Since \(F/R\to\infty\), each resulting matching covers all but \(\eta R\) vertices. Its edge transpositions, completed by fixed points, give a permutation of \(A\). Choose a round uniformly and a uniform source vertex. Both marginals are exactly uniform, at most \(\eta\) of the mass uses fixed points, every other pair avoids \(T\), and the mass on any ordered pair of distinct vertices is at most \(O(1/F)\). The associated edges form actual matchings; the larger graph of all pairs across doubled layers can still contain mixed progressions.

## Smoothing by independent summands at a sublinear power of the density loss

Embed a fixed-fraction extremizer \(A\subset[0,N)\) in \(\mathbb F_p\), with \(2N\le p\le4N\). For a probability on this group use its density with respect to normalized counting measure. Write \(f_0=(p/R)1_A\), \(h=\log(p/R)\), and let \(F_\ell\) be the squared \(L^2\) norm of the density of the sum of \(\ell\) independent uniform samples from \(A\). For every
\[
 \gamma>\frac{\log 2}{\log(16/7)}
\]
there is \(C_{c,\gamma}\) such that \(F_\ell\le C_{c,\gamma}\) for \(\ell\ge C_{c,\gamma}(1+h)^\gamma\). For \(2\ell\) independent summands each individual residue then has probability at most \(C_{c,\gamma}/p\), by Cauchy–Schwarz. The estimate is uniform in \(k\ge3\). The following derivation uses the published energy theorem and the kernel-checked bounded strong spectrum in [Erdos142ExtremalSpectrum.lean](Erdos142ExtremalSpectrum.lean).

For any probability density \(f=f_0*\lambda\), where \(\lambda\) is an arbitrary probability density, and any \(D\subset\mathbb F_p\), the preceding hereditary sumset bound gives
\[
 \mathbb E[1_D f]\le C_{c,\delta}\big(|D+D|/p\big)^{1/(1+\delta)}.               \tag{6}
\]
Indeed each translate of \(D\) meets \(A\) in a subcap. Sums of elements of \(A\) reduce injectively modulo \(p\), so the integer sumset of that intersection has cardinality at most \(|D+D|\). Average the bound over translations.

Put \(F=\mathbb E f^2\), and fix \(0<\delta<1\) and \(b=(8+\delta/2)^{-1}\). On any nonempty level \(B=\{t\le f<2t\}\) for dyadic \(t>0\), let \(\beta=|B|/p\) and \(m=t\beta\). Put \(K=|B|^3/E(B)\). The Reiher–Schoen theorem applies in the prime field as well. It gives \(D\subset B\) of relative size \(v\ge 1/(2\sqrt K)\) with \(|D+D|\ll K^8|D|\). Since the mass on \(D\) is at least \(mv\), (6) gives
\[
 K\gg_{c,\delta}(t m^\delta)^b.
\]
For \(f_t=f1_B\) and normalized convolution this implies
\[
 \|f_t*f_t\|_2^2\le16t^4 E(B)/p^3
       \ll_{c,\delta} t^{1-b}m^{3-\delta b}.
\]
By Parseval \(\|f_t*f_t\|_2^{1/2}=\|\widehat f_t\|_4\). In summing these fourth-root bounds on dyadic \(t\le F\) use \(m\le1\) and sum the increasing geometric series in \(t^{(1-b)/4}\). On \(t>F\) use \(m\le F/t\) and sum the decreasing geometric series in \(t^{(-2-b+\delta b)/4}\). Both parts are \(O(F^{(1-b)/4})\). The triangle inequality for the Fourier \(L^4\) norm proves \(\|f*f\|_2^2\le C F^{1-b}\). Applying this inequality to each convolution power of \(f_0\) gives \(F_{2^j}\le C^{1/b}\exp(h(1-b)^j)\).

For the normalized Fourier transform of \(f_0\), at most \(C_c\) frequencies have absolute value exceeding \(4/5\). The bound follows by applying the cited strong-spectrum theorem to the set of all such frequencies, with a fixed integer parameter depending only on \(c\). All other modes contract by a factor \((4/5)^{2(n-2^j)}\) between \(F_{2^j}\) and \(F_n\). Thus \(n=2^j+O(1+h(1-b)^j)\) gives \(F_n=O_{c,\delta}(1)\). Balancing the two terms gives the exponent \(\log 2/\log(2/(1-b))\), which approaches \(\log 2/\log(16/7)\) as \(\delta\downarrow0\). This concerns the sum of many independent samples; the progression constraints in a doubled interval can involve only two endpoints.

### Reflection-symmetric subsets improve the exponent

For every fixed $c>0$ and every
\[
             \gamma>\frac{\log 2}{\log(8/3)}=0.706695\ldots ,
\]
one has $F_n=O_{c,\gamma}(1)$ whenever $n\ge C_{c,\gamma}(1+h)^\gamma$. The constants are uniform in $k\ge3$. The same argument strengthens (4) to $E(A)\ll_{c,\epsilon}R^3\alpha^{1/(4+\epsilon)}$ and strengthens the exponent in (5) to $1/(8+2\epsilon)$.

Here is the required extraction for any finite set $B$ in an abelian group. Write $b=|B|>0$, $r(w)=|B\cap(w+B)|$, $s(d)=|B\cap(d-B)|$ and $K=b^3/E(B)$, where $E(B)=\sum_w r(w)^2=\sum_d s(d)^2$. There is a subset $V\subset B$ with $|V|\ge b/(4K)$ and
\[
                 |V+V|=|V-V|\le 65536 K^4 |V|.
                 \tag{7}
\]
The construction keeps the reflection symmetry of an intersection in the proof of Reiher and Schoen's Lemma 3.1. [Reiher and Schoen, Section 3](https://arxiv.org/html/2308.10245v2#S3)

Put $B_d=B\cap(d-B)$ and $P=\{d:s(d)\ge b/(2K)\}$. Since $\sum_d s(d)=b^2$,
\[
          \sum_{d\in P}|B_d|^2\ge b^3/(2K).
\]
Call a pair $(x,y)\in B^2$ bad if $r(x-y)<b/(64K)$. The number of $d$ with $x,y\in B_d$ is at most $r(x-y)$, because $d\mapsto(d-y,d-x)$ gives distinct representations of $x-y$. Summing first over bad pairs gives at most $b^3/(64K)$ incidences. Some $d\in P$ therefore has at most $|B_d|^2/32$ bad ordered pairs in $B_d^2$. Remove points with more than $|B_d|/4$ bad partners there. The remaining $V$ has at least $|B_d|/2$ points. Both $B_d$ and $V$ are invariant under $x\mapsto d-x$, because $B_d=B\cap(d-B)$ and $r(w)=r(-w)$. Hence $V+V=d+(V-V)$.

For fixed $x,y\in V$, at least $|B_d|/2$ points $z\in B_d$ give $r(x-z),r(y-z)\ge b/(64K)$. Each yields at least $(b/(64K))^2$ tuples $(a_1,a_2,a_3,a_4)\in B^4$ with $a_1-a_2=x-z$ and $a_3-a_4=y-z$. Distinct $z$ give disjoint tuples, since $z=x-a_1+a_2$. For each value of $x-y$, choose one pair $x,y$ realizing it. Tuples from distinct difference values are disjoint because $a_1-a_2-a_3+a_4=x-y$. Thus
\[
 |V-V|\le \frac{8192 K^2 b^2}{|B_d|}
       \le 65536 K^4 |V| ,
\]
using $|B_d|\ge b/(2K)$ and $|V|\ge |B_d|/2$.

For any level $B=\{t\le f<2t\}$ in the preceding proof, let $v=|V|/|B|$ and $m=t|B|/p$. The mass assigned to $V$ is at least $mv$. Applying (6) and (7) gives
\[
        (mv)^{1+\delta}\ll_{c,\delta}K^4 v |B|/p,
        \qquad K^{4+\delta}\gg_{c,\delta}t m^\delta,
\]
where $v\ge1/(4K)$. The dyadic argument above now applies with $b_0=1/(4+\delta)$ in place of $1/(8+\delta/2)$ and gives $F_{2n}\le C_{c,\delta} F_n^{1-b_0}$ for every positive $n$. With $f=f_0$, one has $F_1=p/R$ and $F_2=pE(A)/R^4$, giving the stated energy bound. Applying Cauchy–Schwarz gives the new exponent in (5). Iterating from $n=1$ and using the strong-spectrum estimate gives the stated mixing exponent by taking $\delta$ small.

The endpoint $\gamma_0=\log 2/\log(8/3)$ follows by retaining the Behrend error in (6). More precisely, for a finite set $V$, write $u=|V+V|/p$. The compression estimate and digit product give
\[
          \mathbb E[1_V f]\le C_c u\exp\big(C_c\sqrt{1+\log(1/u)}\big).
\]
This first holds for each translate of $f_0$, and hence for $f=f_0*\lambda$ by averaging. The right side admits an increasing majorant of the same form after enlarging $C_c$, as follows by splitting off the range $\log(1/u)\le C_c^2$. For a level as above, the left side is at least $mv$, while $u\le\min(1,65536 K^4 v m/t)$. Consequently
\[
 K^{-1}\ll_c t^{-1/4}\exp\big(C_c\sqrt{1+\log^+ t}\big)\,m^{-1/2}.
\]
Indeed one may assume $t>1$ and $K<t^{1/4}$. The logarithm of the inverse of the displayed upper bound for $u$ is at most $O(1+\log t+\log(1/m))$ since $v\ge1/(4K)$. The square root splits across the two logarithms, and $\exp(C_c\sqrt{\log(1/m)})\ll_c m^{-1/2}$. For $t\le1$ or $K\ge t^{1/4}$ the estimate is immediate.

For each level the fourth power of the Fourier $L^4$ norm is now bounded by
\[
  C_c t^{3/4}m^{5/2}\exp\big(C_c\sqrt{1+\log^+t}\big).
\]
In the region $t\le F$ use $m\le1$. In the region $t>F$ use $m\le F/t$ and $\sqrt{1+\log t}\le\sqrt{1+\log F}+\sqrt{\log(t/F)}$. After taking fourth roots both dyadic sums converge geometrically, with the second sum absorbing $\exp(C_c\sqrt{\log(t/F)})$. This gives
\[
 F_{2n}\le C_c F_n^{3/4}\exp\big(C_c\sqrt{1+\log F_n}\big).
\]
In particular $E(A)\ll_c R^3\alpha^{1/4}\exp(C_c\sqrt{1+h})$. For $x_j=\log F_{2^j}$ the recurrence implies $\sqrt{1+x_{j+1}}\le\sqrt{3/4}\sqrt{1+x_j}+C_c$ by squaring the right side. Iteration yields $x_j\le C_c(1+(3/4)^jh)$. Choosing $j$ with $(8/3)^j$ comparable to $1+h$ and using the strong-spectrum estimate gives $F_n=O_c(1)$ as soon as $n\ge C_c(1+h)^{\gamma_0}$.
