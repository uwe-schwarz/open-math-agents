# Affine digit systems and entropy of progression-free sets

Let $q$ be a prime, let $E\subseteq\mathbb F_q$ have $k>0$ points, and put $\alpha=k/q$. Write $g(x)=ax+b$ for a uniform random affine map with $a\ne0$. For a fixed system of digit coordinates $U,V$, simultaneous large mutual information in many such systems is compatible with an actual progression-free set.

## A two-point calculation

Let $W$ be any statistic with $s$ nonempty fibers on the field. Write $Q_W$ for the law of $W$ at a uniform point of the field and $P_W^g$ for its law at a uniform point of $gE$. Then
\[
 \mathbb E_g\chi^2(P_W^g\|Q_W)
 =\frac{(s-1)(q-k)}{k(q-1)}.
\]
Indeed, for a fiber of relative size $w$, the number of points of $gE$ inside has variance $kw(1-w)(q-k)/(q-1)$. This follows from the transitivity of the affine group on ordered pairs of distinct points. Divide by $k^2w$ and sum over the fibers. The expected relative entropy satisfies the same upper bound because $D(P\|Q)\le\chi^2(P\|Q)$.

Take $U=x\bmod L$ and $V=\lfloor x/L\rfloor$ on the standard representatives $0\le x<q$. Since these jointly determine $x$, their mutual information under $P^g$, the uniform law on $gE$, satisfies
\[
 I_{P^g}(U;V)=\log(1/\alpha)-D(P^g_U\|Q_U)-D(P^g_V\|Q_V)
 +\mathbb E_{P^g}\log\frac{1/q}{Q_U(U)Q_V(V)} .
\]
Each $U$-fiber has at most $\lceil q/L\rceil$ points and each $V$-fiber at most $L$. The last term is therefore at least $-\log(1+L/q)$. Its expected value over $g$ is the mutual information under the uniform reference law.

Fix any $R$ affine changes of coordinates $h_1,\ldots,h_R$. Since $h_i g$ is uniform for every $i$, the expected sum over all $R$ systems of the two displayed relative entropies is at most
\[
 R\big(L+\lceil q/L\rceil-2\big)\frac{q-k}{k(q-1)}.
\]
When this bound is at most $\epsilon$, one affine image $gE$ satisfies
\[
 I_{h_i gE}(U;V)\ge\log(1/\alpha)-\epsilon-\log(1+L/q)
 \quad\text{for every }1\le i\le R .
\]
With $L$ closest to $\sqrt q$ this allows $R\gg\epsilon\alpha\sqrt q$ prescribed systems, up to an absolute constant. If $E$ is a cyclic cap, every image here is still a cyclic cap. For example, embedding a Behrend subset of $[0,\lfloor q/2\rfloor)$ gives densities $\exp(-O(\sqrt{\log q}))$ and hence $q^{1/2-o(1)}$ systems with almost the same entropy deficit. Consequently adding these individual mutual informations cannot provide a valid extra penalty for progression avoidance.

## Exact pairwise independence on cyclic caps

Write $c(q)$ for the maximum size of a cyclic three-term-progression-free set in $\mathbb F_q$, where $q$ is odd. The largest $p$ for which a random cyclic cap has pairwise independent Bernoulli-$p$ membership indicators is exactly
\[
 \frac{c(q)-1}{q-1}.
\]
If $K$ is its size, pairwise independence gives $\mathbb E K(K-1)=q(q-1)p^2$, while $K(K-1)\le(c(q)-1)K$. This proves the upper bound. For the lower bound take a uniform affine image of a maximum cap of size $k=c(q)$ and, independently, keep that image with probability $q(k-1)/(k(q-1))$. Use the empty set otherwise. Transitivity makes the single-point and pair-inclusion probabilities $p$ and $p^2$ exactly.

For an interval $[0,L)$, define $\rho_2(L)$ by the same random-subset condition using ordinary progression avoidance. For $L\ge2$ and any odd prime $q\ge2L-1$,
\[
 \frac{r_3(L)-1}{q-1}\le\rho_2(L)\le\frac{r_3(L)-1}{L-1}.
\]
The size-moment inequality proves the upper bound. To prove the lower, embed an interval extremizer in $\mathbb F_q$, apply the affine randomization and independent emptying just described, and restrict the resulting law to the first $L$ sites. The embedding creates no cyclic progression because every integer midpoint defect has absolute value at most $2L-2<q$. Taking a prime $q=(2+o(1))L$ shows that independent two-point marginals together with actual progression-free support allow densities within a factor $2+o(1)$ of the true interval optimum.

## All proper projections of the genuine midpoint defect can be uniform

Let $A\subseteq[0,N)$ have cardinality $k\ge N\exp(-K\sqrt{\log N})$, with $K$ fixed. Put $s=\log N$ and $d=\lfloor c\sqrt{s/\log s}\rfloor$, for a sufficiently small absolute $c>0$. For large $N$ there are $d$ distinct odd primes $p_i\in[B,B(1+d^{-2})]$, $B=(2N)^{1/d}$, with the following property. Draw $X,Y,Z$ independently and uniformly from $A$ and put $W=X+Z-2Y$. On every proper subproduct $M=\prod_{i\in I}p_i$,
\[
 \max_{h\bmod M}\big|M\Pr(W\equiv h\bmod M)-1\big|
 \le \exp(-c'\sqrt{s\log s})
\]
for an absolute $c'>0$. For a progression-free $A$, however, the full product $P=\prod_i p_i$ satisfies
\[
 P\Pr(W\equiv0\bmod P)=P/k^2=N^{-1+o(1)} .
\]
Thus the joint midpoint congruence on all but one chosen coordinate is uniformly distributed to vanishing relative error for each omitted coordinate, even for actual interval extremizers.

Write $F(\theta)=\sum_{a\in A}\exp(2\pi i a\theta)$ and
\[
 E_M=k^{-2}\sum_{\substack{1\le b<M\\ (b,M)=1}} |F(b/M)|^2 .
\]
Choose $d$ distinct primes uniformly without replacement from $[B,B(1+d^{-2})]$. Its prime count $J$ is $\gg B/(d^2\log B)$ because $\vartheta(x)=x+O(x/\log^2x)$ and $d=o(\log B)$. [Dusart, Theorem 5.2](https://arxiv.org/abs/1002.0442) For every fixed selection of $j$ positions, their product is uniform over $\binom{J}{j}$ distinct integers of size at most $(2B)^j$. The reduced fractions across these distinct denominators have spacing at least $(2B)^{-2j}$ modulo one. By the additive large sieve applied to $1_A$ their total squared exponential sum is at most $(N+(2B)^{2j})k$. Consequently
\[
 \mathbb E E_M\le \frac{N+(2B)^{2j}}{k\binom{J}{j}}
 \le \exp\big(K\sqrt s+j\log(Cj d^2\log B)+2j\log 2+O(1)\big)
      \big(B^{-j}+B^{-(d-j)}\big).
\]
The last inequality uses $B^d=2N$ and $\binom{J}{j}\ge (J/j)^j$. For $1\le j<d$, its logarithm is at most $-\log B+K\sqrt s+2d\log(Cs)+O(d)$. Since $\log B\sim \sqrt{s\log s}/c$ and $d\log(Cs)\sim c\sqrt{s\log s}$, even the sum of the expectations over all $2^d-2$ nonempty proper subsets is at most $\exp(-c_1\sqrt{s\log s})$. Fix a tuple of primes for which the same upper bound holds on the sum. [Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For a proper divisor $M$ of $P$ the normalized energy over all its nonzero frequencies equals $\sum_{M'\mid M,\;M'>1} E_{M'}$, by reducing fractions. Write this sum as $e_M$. Fourier inversion and the fact that doubling permutes the nonzero residues modulo odd $M$ give
\[
 \max_h\big|M\Pr(W\equiv h\bmod M)-1\big|
 \le\sum_{b\ne0}|F(b/M)/k|^2|F(2b/M)/k|\le e_M^{3/2}.
\]
This proves all proper-projection estimates at once. On the full product, $2N\le P\le2N(1+d^{-2})^d=2N(1+O(1/d))$, so $W\equiv0$ is precisely the integer equation $W=0$. Its only solutions in a progression-free $A$ are the $k$ diagonal triples. The claim follows. The same calculation shows that the entire negative Fourier sum at the full modulus comes, up to $\exp(-c_1\sqrt{s\log s})$ in normalized units, from the primitive frequencies. In fact, with $f_b=F(b/P)/k$ one has
\[
 \sum_{(b,P)=1} f_b^2\overline{f_{2b}}
   = -1+P/k^2+O(\exp(-c_1\sqrt{s\log s})).
\]
The imprimitive nonzero frequencies contribute at most the $3/2$ power of their total normalized squared mass because doubling preserves their gcd with $P$.

The same primes can be chosen to work for all interval restrictions simultaneously. Replace $|F(\theta)|^2$ inside the large sieve by
\[
 \max_{I\subseteq[0,N)\text{ interval}}
 \left|\sum_{a\in A\cap I}e^{2\pi i a\theta}\right|^2 .
\]
This multiplies the upper estimate by $O(\log^2(2N))$. To see this, pad $[0,N)$ to the next power of two. Each interval is a disjoint union of at most two dyadic blocks per level. Cauchy–Schwarz bounds its squared sum by $O(\log(2N))$ times the sum of the squared sums over all dyadic blocks. At one fixed level the blocks are disjoint, so their large-sieve estimates total $O((N+Q^2)k)$ for denominator cutoff $Q$. Summing over levels gives the claimed loss. It is absorbed by slightly decreasing $c_1$. For every three intervals $I,J,K$ each containing at least $k\exp(-c_2\sqrt{s\log s})$ points of $A$, normalize the three transforms by their respective intersection sizes. If $c_2$ is sufficiently small then each proper-subproduct nonzero energy is still at most $\exp(-c_3\sqrt{s\log s})$. The mixed cubic Fourier sum is bounded by the product of the square roots of the three energies, by Cauchy–Schwarz and the maximum coefficient bound. Thus all shifts have the same relative flatness for $X_I+Z_J-2Y_K$, where the variables are independently sampled from the three respective restrictions of $A$. At the full modulus the probability of zero is exactly
\[
 \frac{|A\cap I\cap J\cap K|}{|A\cap I|\,|A\cap J|\,|A\cap K|}
\]
for a progression-free set.

## A variance gap from the doubling recurrence

Let $A\subseteq[0,N)$ be three-term-progression-free and let $k=|A|\ge N\exp(-K\sqrt{\log N})$, with $K$ fixed. For all sufficiently large $N$ there exists a prime $q\in[2N,4N]$ for which the following holds. Write $\alpha=k/q$, $R(s)=\#\{(x,z)\in A^2:x+z=s\bmod q\}$, and use uniform expectation in $s$. Then
\[
 \mathbb E_s (qR(s)/k^2-1)^2\ \ge\
 \frac{\alpha}{1-\alpha}(1-q/k^2)^2+
 c_K\,\frac{\alpha^3}{\log(2/\alpha)} .
\]
The first term alone is the variance forced by $R=1$ on $2A$. The positive second term comes from jointly testing Fourier coefficients at consecutive doubled frequencies. It has lower order at small density.

To select $q$, put $s=\log N$, $\alpha_0=k/(4N)$, $A_0=\log(2/\alpha_0)$, $T=\lceil C\alpha_0^{-3}\rceil$, and $h=\max(1,\lfloor c_K' A_0\rfloor)$ with sufficiently small $c_K'>0$. Choose a prime in the stated interval dividing none of the nonzero integers
\[
 \sum_{\ell=1}^h 2^{j_\ell}-\sum_{\ell=1}^h 2^{i_\ell},\qquad 0\le i_\ell,j_\ell\le T.
\]
There are at most $(T+1)^{2h}$ such expressions. Each nonzero value has absolute value at most $h2^T$ and has $O((T+\log(2h))/s)$ prime divisors in the interval. Since $A_0\le K\sqrt s+O(1)$, the number of excluded primes is $O_K(N^{1/2}/s)$ with the constant $c_K'$ chosen small and $N$ large. The prime number theorem provides $\gg N/s$ available primes. In particular the multiplicative order of $2$ modulo any selected $q$ exceeds $T$, since choosing identical terms on both sides except $2^j$ and $1$ tests $2^j-1$ for each $1\le j\le T$.

Put $b_t=k^{-1}\sum_{x\in A}\exp(2\pi i tx/q)$. For each $t\ne0$ and every interval $J$ of at most $T$ consecutive exponents, we claim
\[
 \sum_{j\in J}|b_{2^j t}|^2\ll_K \log(2/\alpha).
\]
Absorb the first power into $t$. For any complex coefficients $c_j$, expand the $2h$-th moment of $\sum_j c_j\exp(2\pi i\,2^jtx/q)$ at uniform $x$ modulo $q$. By the chosen prime, precisely the same terms survive as for $\sum_j c_j\exp(2\pi i\,2^j u)$ at uniform real $u\in[0,1)$. The latter has $L^{2h}$ norm at most $C\sqrt h(\sum_j|c_j|^2)^{1/2}$. Indeed, conditional on $\exp(2\pi i\,2^{j+1}u)$, the value of $\exp(2\pi i\,2^j u)$ is equally likely to be either square root. Iterating $\cosh v\le\exp(v^2/2)$ bounds the exponential moment of the real and imaginary parts by $\exp(\lambda^2\sum_j|c_j|^2/2)$. Integrating the resulting Gaussian tail gives the claimed norm. Hölder’s inequality against the density $1_A/\alpha$ on the finite group adds the factor $\alpha^{-1/(2h)}=O_K(1)$. Duality in the $c_j$ proves the claim.

Now let $\lambda=k(k-1)/(q-k)$, the mean of $R$ outside $2A$. For $t\ne0$ set $v_t=k b_t/(1-\lambda)$ and $u_t=|v_t|$. The size assumption ensures $\lambda>1$ for large $N$. Parseval gives
\[
 M=\sum_{t\ne0}u_t^2=\frac{k(q-k)}{(\lambda-1)^2}\asymp\alpha^{-3},
 \qquad
 \sum_{s\notin 2A}(R(s)-\lambda)^2=\frac{(\lambda-1)^4}{q}\,E,
 \quad E=\sum_{t\ne0}|v_t^2-v_{2t}|^2 .
\]
For the second identity subtract $\lambda+(1-\lambda)1_{2A}$ from $R$ and take its Fourier transform. Choose the absolute constant in $T$ so that $T>4M$.

In the permutation $t\mapsto2t$ of the nonzero frequencies, call a site high when $u_t\ge1/2$. Each cycle has more than $4M$ sites, so every high run has a predecessor with $u<1/2$. Each entering edge costs at least $(1/2-1/4)^2$ in $E$. There are at most $16E$ runs, and each has at most $4M$ sites. Each run has squared $u$-mass $O_K(\alpha^{-2}\log(2/\alpha))$ by the lacunary estimate and the factor $k^2/(\lambda-1)^2$. For a low site following another low site the inequality $u_{2t}\le u_t/2+|v_t^2-v_{2t}|$ applies. At the remaining low sites, one per high run, $u<1/2$. Thus by the triangle inequality the $\ell^2$ norm on all low sites is at most half that same norm plus $\sqrt E+\frac12\sqrt{16E}$. The total squared low mass is at most $36E$. Summing the high and low masses shows
\[
 E\gg_K \frac{1}{\alpha\log(2/\alpha)} .
\]
The variance of the two conditional means on $2A$ and its complement is the displayed main term. The excess variance is $(\lambda-1)^4E/k^4\asymp\alpha^4 E$, which proves the result.

## A stronger gap on primes selected for the actual set

The same excess variance is at least
\[
 \frac{c\,\alpha}{\log(2/\alpha)+\log\log(3N)}
\]
on a proportion $1-o(1)$ of the primes $q\in[2N,4N]$. The constant $c>0$ is absolute. The prime selection in this argument uses $A$. Since an actual progression-free set satisfies $\log(2/\alpha)\gg(\log N/\log\log N)^{1/6}$ for large $N$, the denominator can be replaced by $\log(2/\alpha)$ after adjusting the absolute constant. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v1)

To prove this, use the continuous exponential sum $F(\theta)=\sum_{a\in A}e^{2\pi i a\theta}$. Write $\alpha_0=k/(4N)$ as above and put $\tau=\alpha_0/8$. The set $U=\{\theta:|F(\theta)|\ge\tau k\}$ meets at most
\[
 W\ll N/(\tau^3 k)\ll\alpha_0^{-4}
\]
grid intervals of length $1/N$ on the circle. In fact $|F'|\le2\pi Nk$ and $\int_0^1 |F|^2=k$. Around one witness in every occupied grid interval there is an arc of length $\gg\tau/N$ on which $|F|\ge\tau k/2$. These arcs have bounded multiplicity because their radii are below $1/N$.

For any integer $h$ with $1\le2^h\le N$, $U\cap 2^{-h}U$ is covered by $O(W^2)$ intervals of length at most $1/(N2^h)$. For each initial and terminal grid interval, the initial interval stretches to length at most one under multiplication by $2^h$. It therefore intersects at most two integer translates of the terminal interval before reducing modulo one. The fractions $a/q$ with $1\le a<q$ and prime $2N\le q\le4N$ are spaced by at least $1/(16N^2)$. At most $O(W^2(1+N/2^h))$ such fractions belong to the intersection.

Let $h_0=\lceil\log_2(C(W+1)^2\log^2(3N))\rceil$. Since $k\ge N\exp(-K\sqrt{\log N})$, we have $W=N^{o(1)}$ and $2^{h_0}<N$ for large $N$. Sum the preceding bound over $h_0\le h\le\lfloor\log_2N\rfloor$. At most
\[
 O(W^2\log N+W^2 N/2^{h_0})=o(N/\log N)
\]
primes can have $a/q$ and $2^h a/q$ both in $U$ for even one $a\ne0$ and one such $h$. For each remaining prime, two strong Fourier coefficients cannot be separated by any of these doubling distances. This simultaneous exclusion also applies to arbitrary sets $A$ of the stated size.

Use $u,v,E,M$ from the preceding argument. For large $N$, $u_t\ge1/2$ implies $|F(t/q)|/k\ge(\lambda-1)/(2k)\ge\tau$. Consequently every high run has at most $h_0$ terms. No cycle is entirely high because a high site on such a cycle would be high again after $h_0$ steps. As before there are at most $16E$ runs and the total low mass is at most $36E$. To control high amplitudes set $w_t=(u_t-1)_+$. Then
\[
 2w_t\le (u_t^2-1)_+\le w_{2t}+|v_t^2-v_{2t}|,
\]
so $\sum w_t^2\le E$ by the $\ell^2$ triangle inequality and the fact that doubling permutes frequencies. There are at most $16h_0 E$ high sites, each with $u_t^2\le 2+2w_t^2$. Adding the low contribution gives $M\ll h_0 E$. Since $M\asymp\alpha^{-3}$ and $h_0\ll\log(2/\alpha)+\log\log(3N)$, the stated variance gap follows from the Parseval identity above.

For an interval embedded in a group with $q\ge2N$, the support alone already gives an absolute lower bound for the global variance, independent of progression avoidance. Rotate the supporting semicircle to phases $Y\in[-\pi/2,\pi/2]$ and put $u=\mathbb E\cos Y\ge0$. If $u<1/3$, then $\mathbb E\cos(2Y)=2\mathbb E\cos^2Y-1\le2u-1<-1/3$. Hence at least one of $|b_1|,|b_2|$ is at least $1/3$, and Parseval gives global variance at least $1/81$. For sufficiently small $\alpha$, this geometric estimate dominates the preceding global variance inequalities. The group-order and lacunary proof also applies to arbitrary cyclic caps on its chosen primes, without a support restriction, because its prime selection uses only $N$ and the density threshold. The frequency exclusion in the set-dependent proof is a separate structural conclusion.

Here is a version of the Cauchy–Schwarz gap that allows frequencies to be discarded. Let $\Omega$ be any set of at most $c/\alpha$ nonzero frequencies, where $c>0$ is a sufficiently small absolute constant. Set
\[
 P_2=\sum_{t\ne0}|b_t|^2,\qquad C_\Omega=\sum_{t\ne0,\ t\notin\Omega}|b_t|^2|b_{2t}|,
 \qquad V_\Omega=\sum_{t\ne0,\ t\notin\Omega}|b_t|^4 .
\]
For any fixed $\epsilon>0$, in selecting the embedding primes use the stronger threshold $\tau=\min(1,\epsilon)\alpha_0/8$. On these primes, simultaneously for all such $\Omega$ with $C_\Omega\ge\epsilon$,
\[
 V_\Omega \ge \frac{C_\Omega^2}{P_2}
 \left(1+\frac{c_\epsilon}{\log(2/\alpha)+\log\log(3N)}\right).
\]
Indeed put $\eta=C_\Omega/P_2$ and $u_t=|b_t|/\eta$. Completing the square gives
\[
 E=\sum_{t\ne0}(1_{t\notin\Omega}u_t^2-u_{2t})^2
   =\eta^{-4}(V_\Omega-C_\Omega^2/P_2).
\]
Now $u_t\ge1/2$ implies $|b_t|\ge \tau$, since $P_2\le1/\alpha$. The run count and low-mass estimates apply unchanged, because replacing a predecessor’s $u_t^2$ by zero can only strengthen the estimates at an entrance from a low site. For $t\notin\Omega$ the excess $w_t=(u_t-1)_+$ satisfies $2w_t\le w_{2t}+|1_{t\notin\Omega}u_t^2-u_{2t}|$. Thus $\|w_{\Omega^c}\|_2\le\|w_{\Omega}\|_2+\sqrt E$. Also $\sum_{t\in\Omega}u_t^2\le|\Omega|/\eta^2$. The preceding mass argument now gives
\[
 P_2/\eta^2=\sum_{t\ne0}u_t^2\le C h_0 E+C|\Omega|/\eta^2 .
\]
Since $P_2=\alpha^{-1}-1\ge(2\alpha)^{-1}$, the exceptional term is absorbed by taking $c$ small. Substitution proves the inequality.

For any cap as above with $|\Omega|\le6$, the lower threshold $C_\Omega\ge1/4-o(1)$ holds unconditionally. For any unit-modulus random variable $Z$,
\[
 |\mathbb E Z^2-(\mathbb E Z)^2|\le 1-|\mathbb E Z|^2 .
\]
Consequently $\Re(b_t^2\overline{b_{2t}})\ge |b_t|^2(2|b_t|^2-1)\ge-1/8$ at each frequency. Since progression avoidance gives $\sum_{t\ne0} b_t^2\overline{b_{2t}}=-1+q/k^2$, removing six frequencies can account for at most $3/4$ of this negative mass. In particular one may apply the inequality after removing $\pm1,\pm2,\pm3$.
