# What occupancy tests on arithmetic windows can detect

Let \(r_k(n)\) be the largest size of a \(k\)-term-progression-free subset of \([0,n)\). An arithmetic window \(\{a,a+q,\ldots,a+(h-1)q\}\) contains at most \(r_k(h)\) sites of any such subset. The following constructions examine the upper bound obtained by imposing many of these necessary constraints. The two constructions below produce different sets.

## Every long stride at an actual density drop

Fix \(k\ge3\) and \(0<\epsilon<1\). Suppose an unbounded sequence of \(N\) satisfies
\[
 \frac{r_k(2N)}{2N}\le(1-\epsilon)\alpha,\qquad \alpha=\frac{r_k(N)}N .
\]
Let \(n=2N\) and let \(D=o(N)\) be any prescribed cutoff. For each sufficiently large \(N\) on the sequence one can construct a set in \([0,n)\) with more than \(r_k(n)\) sites meeting all three conditions below.

* It avoids every \(k\)-term progression of positive common difference at most \(D\).
* It also avoids all progressions at an arbitrarily specified menu of \(o(\alpha^{1-k})\) common differences greater than or equal to \(P\), where \(P=O_\epsilon(D+\alpha^{-1})\).
* Simultaneously, each arithmetic window of \(h\) sites and stride \(q\ge1\) inside \([0,n)\) contains at most \(r_k(h)\) selected sites whenever \(h\le\epsilon N/16\) and
  \[
  \frac{\epsilon^2\alpha h}{1+\lfloor(P-1)/q\rfloor}\ge 2000\log(2n).
  \tag{1}
  \]

For \(k=3\) the window condition holds on a larger range. For every fixed \(\eta>0\), **every** arithmetic window with stride \(q\ge P\) and length \(h\ge(\log N)^{5/6+\eta}\) satisfies the true threshold \(r_3(h)\). The conclusion applies simultaneously to all starts, strides and lengths in that range. The density-drop hypothesis is conditional. These estimates give no assertion that such a sequence exists.

### Independent shifts with a fixed total count

Take \(B=\lceil100(D+1/\alpha)/\epsilon\rceil\), \(P=B+D\), and \(w=P+D\). Here \(B=o(N)\), and \(P\to\infty\) by density Szemerédi. Covering \([0,N)\) with \(\lceil N/B\rceil\) translates of a \(B\)-interval gives \(r_k(B)\ge \alpha B/(1+B/N)\). Therefore
\[
 t=\lfloor(1-\epsilon/4)\alpha P\rfloor\le r_k(B),
 \qquad (1-0.26\epsilon)\alpha\le \lambda=t/P\le(1-\epsilon/4)\alpha
\]
eventually. Take exactly \(t\) sites from a true \(B\)-site extremizer and pad with \(D\) zeros to obtain a cyclic word of length \(P\). Partition the first \(\lfloor n/w\rfloor w\) sites into cells of length \(w\). In the first \(P\) sites of each cell place a uniform random cyclic shift of that word, independently between cells. Leave the last \(D\) sites of each cell and the unused remainder empty. No step at most \(D\) can cross a seam, either in the cyclic word or between cells. Every realization has exactly \(t\lfloor n/w\rfloor\ge(1-\epsilon/2)\alpha n\) sites for all sufficiently large \(N\). The marginal on each active site is exactly \(\lambda\).

Fix one arithmetic window as in (1). Its occupied count is a sum of independent cell contributions \(X_i\) satisfying \(0\le X_i\le L=1+\lfloor(P-1)/q\rfloor\), and \(\mu=\sum_i\mathbb E X_i\le\lambda h\). By the convex chord bound for the exponential on \([0,1]\),
\[
 \mathbb E\exp(\theta\textstyle\sum_iX_i/L)
 \le \exp((e^\theta-1)\mu/L)\quad(\theta\ge0).
\]
The true threshold satisfies \(r_k(h)\ge\alpha h/(1+h/N)\). In the range of (1) this exceeds \((1+\epsilon/8)\lambda h\). Taking \(\theta=\log(1+\epsilon/8)\), and using \((1+v)\log(1+v)-v\ge v^2/3\) for \(0\le v\le1\), gives failure probability at most \(\exp(-\epsilon^2\lambda h/(192L))\). Since \(\lambda\ge0.74\alpha\), (1) makes the sum of these probabilities over at most \(n^3\) windows tend to zero.

For a menu of \(m\) prescribed differences \(q\ge P\), any candidate progression either meets a blank position or visits \(k\) distinct cells. Its probability of being occupied is therefore at most \(\lambda^k\). The expected number of offending progressions is at most \(mn\lambda^k=o(n\alpha)\). Markov's inequality shows that with probability tending to one there are at most \(\epsilon n\alpha/4\) offenders. Delete one site from each. Deletion can only improve every upper occupancy test. The finite \(k\)-th-power estimate for the direction menu alone has a separate Lean proof. [Independent cyclic shifts](Erdos142DirectionPhases.lean)

### Polylogarithmic window lengths for three-term progressions

Write \(L_0=\log(1/\alpha)\). The sixth-root upper bound implies \(L_0\ge(\log N)^{1/6-o(1)}\). For \(q\ge P\), every sampled active site lies in a different cell, so the occupied count is dominated by a binomial variable of mean \(\lambda h\). Put \(T=\lceil3000\log(2n)/(\epsilon^2\alpha)\rceil\). For \(h\ge T\), (1) applies, since \(h\le1+n/P=o(N)\). For \((\log N)^{5/6+\eta}\le h<T\), Behrend's bound gives
\[
 \log\frac{r_3(h)}{e\lambda h}\ge L_0-O(\sqrt{\log h})-1\ge L_0/2
\]
eventually: \(\log T=O(L_0+\log\log N)=o(L_0^2)\). Monotonicity and the same lower bound at the bottom of the range give \(r_3(h)\ge(\log N)^{5/6+\eta-o(1)}\). Thus the binomial upper-tail bound \((e\lambda h/r_3(h))^{r_3(h)}\) is \(o(n^{-3})\) uniformly. Summing over all windows proves the claim. [Integer sixth-root upper bound](Erdos142KMResultSix.lean) · [Behrend's 1946 construction](https://doi.org/10.1073/pnas.32.12.331)

## All strides at bounded to polylogarithmic pattern lengths

There is a separate unconditional obstruction for three-term progressions. Fix \(C>0\). For every sufficiently large \(n\) there is a set \(S\subset[0,n)\) with density at least
\[
 \exp\!\left(-O_C\big((\log n)^{1/8}(\log\log n)^{7/8}\big)\right)
 \tag{2}
\]
such that **every** progression of at most \((\log n)^C\) sites, of any positive stride, meets \(S\) in at most \(128\) sites. The seven ternary digits from \(\{0,1\}\) form a cap of size \(128\) in \([0,1094)\). Consequently \(S\) satisfies every genuine occupancy constraint \(r_3(h)\) for \(1094\le h\le(\log n)^C\). The ratio \(|S|/r_3(n)\) tends to infinity by the sixth-root upper bound.

The same conclusion holds with the additional requirement that \(S\) be genuinely 3AP-free for all steps \(1,\ldots,D\), whenever \(\sqrt{\log(2+D)}=o(\log(n/r_3(n)))\). Repeat a true cap of length \(D+1\) with a guard of \(D\) zeros. Its density is \(\exp(-O(\sqrt{\log(2+D)}))\) by Behrend. Intersect the first set with a translate of this periodic word. Some translate retains at least the product of the two densities. The retained points inherit the short-pattern upper constraints.

### Interpolation at arbitrary selected times

Here is a proof of (2) with \(H=\lfloor(\log n)^C\rfloor\) and \(t=129\). It uses the polynomial induction in Rankin's construction and allows every choice of \(t\) distinct sample times in \(\{0,\ldots,H-1\}\). [Rankin's construction](https://doi.org/10.1017/S0080454100017726) · [O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057)

For \(D=1,2,4,\ldots,128\), call an integer set admissible at degree \(D\) if the following holds. For every \(t\) distinct times \(u_i\in[0,H)\), any real polynomial of degree at most \(D\) whose \(t\) values all lie in the set has constant values on those sites. Denote the maximum size of such a set in \([0,X)\) by \(F_D(X)\). A singleton is admissible at every degree.

For \(D\le64\) put \(W=1+(D+2)H^{D(D+1)/2}\). Make \(d\)-digit integers in base \(Wb\) from digits in \([0,b)\). If \(t\) such integers are the values of a degree-\(D\) polynomial at the sample times, their individual digit coordinates also interpolate with degree at most \(D\). Indeed, for any \(D+2\) sample times the signed maximal minors of the Vandermonde matrix with columns \(1,u,\ldots,u^D\) give a zero-sum integer relation on the sampled values. Each minor has magnitude at most \(H^{D(D+1)/2}\), by the Vandermonde product formula. The relation on the lowest digits has absolute value strictly smaller than \(Wb\), and is divisible by \(Wb\). It therefore vanishes. Remove this digit and divide to repeat through the word. Applying these relations to a chosen \(D+1\) times and each additional time forces the interpolating polynomial of each digit coordinate to fit every sampled value.

Take \(Y=d(b-1)^2+1\) and an admissible set of \(F_{2D}(Y)\) possible squared radii. A translate of that set selects at least \(b^dF_{2D}(Y)/(2Y)\) digit vectors: count pairs consisting of a digit vector and one allowed radius, and partition by the difference between its squared norm and that radius. There are fewer than \(2Y\) differences. The squared norms of any candidate digit trajectory interpolate with degree at most \(2D\). Admissibility of the translated radius set forces all sampled norms equal. Since \(t>2D\), this norm polynomial is constant identically. Each component polynomial is bounded on the entire real line by the constant norm, so every component is constant. The selected integers are thus admissible at degree \(D\). [Verified integer digit reflection and radius count](Erdos142PolynomialRadix.lean)

For the parameter bounds, let \(T=\log(2H)+\log(2+\log n)\), which is fixed throughout the recursion, and put \(L=\log X\) for \(X\le n\). After \(j\) digit lifts, starting from the singleton bound at degree 128, the logarithmic loss is at most
\[
 C_j\big(T+T^{j/(j+1)}L^{1/(j+1)}\big).
\]
For \(j=0\) this follows from the singleton. For the \(j\)-th lift choose \(d=\lceil(L/T)^{1/(j+1)}\rceil\), and \(b=\lfloor X^{1/d}/W\rfloor\). When \(L\le C'_jT\) the singleton bound suffices. Otherwise \(d\ge3\), \(b\ge X^{1/d}/(2W)\), \(Y\le X\), and \(\log Y\le2L/d+\log(2d)\le2L/d+O(T)\). The new digit loss is at most \(d\log(2W)+\log 2=O_j(dT)\), plus the previous loss evaluated at \(\log Y\). Substituting \(d\) gives the displayed induction. Seven lifts from degree 128 down to degree one give (2). A nonconstant affine progression sampled at \(t\) different indices would violate degree-one admissibility.

## A single set passes every tested length up to a near-linear cutoff

There is an unconditional subsequence on which the short-pattern construction and independent site thinning cover all strides and an unbroken range of lengths on the same set. Fix \(0<\tau<1/24\). Put \(T=\log n\) and \(M=\lfloor n\exp(-T^{1-\tau})\rfloor\). For infinitely many increasing \(n\) there are sets \(A\subset[0,n)\) with
\[
 \frac{|A|}{r_3(n)}\longrightarrow\infty,\qquad
 |A\cap\{a,a+q,\ldots,a+(h-1)q\}|\le r_3(h)
 \quad\text{for every }1094\le h\le M
\]
and every positive stride and start whose window lies in the interval. This tests complete windows at every stride \(q\ge n/M+1\). For any \(\tau<1/6\) the same conclusion holds with a larger fixed starting length depending only on \(\tau\).

To prove this, write \(L(n)=\log(n/r_3(n))\). Fix \(b>1/8\) with \(b+\tau<1/6\). There are arbitrarily large \(n\) with \(L(n)-L(M)\ge T^b\). Otherwise iterate the reverse step \(n\mapsto M\) until a fixed lower cutoff. In the variable \(T\), the decrease per step is at least \(T^{1-\tau}\), so \(T^\tau\) drops by at least \(\tau\) at each step by concavity. There are at most \(O_\tau(T^\tau)\) steps, each costing at most \(T^b\) in logarithmic density, which would give \(L(n)=O(T^{b+\tau})\). This contradicts the sixth-root upper bound. Integer rounding only increases the backward step. [Related unbounded density-drop theorem](Erdos142DirectionLimit.lean)

Use (2) with \(H=\lfloor T^2\rfloor\). Independently retain every member of its set \(S\) with probability \(\theta=r_3(M)/(4M)\). For any fixed \(h\le M\), subadditivity gives \(r_3(h)\ge h\,r_3(M)/(2M)\). The expected count in any specified \(h\)-window is at most \(\theta h\le r_3(h)/2\), even when the underlying set \(S\) is very nonuniform. The standard exponential Markov bound at twice the mean gives probability at most \(\exp(-c r_3(h))\) of exceeding the threshold, where \(c=\log 2-1/2>0\). For \(h>H\), Behrend and monotonicity give \(r_3(h)\ge T^{2-o(1)}\), which handles all \(n^3\) windows at once. The constraints for shorter \(h\ge1094\) hold before the thinning. The retained count is at least \(\theta|S|/2\) with probability tending to one, since its mean grows unboundedly. Along the selected subsequence it exceeds \(r_3(n)\) by a factor at least
\[
 \frac18\exp\big(T^b-O(T^{1/8}(\log T)^{7/8})\big)\longrightarrow\infty .
\]
In the same construction one can additionally forbid any prescribed list of \(o((M/r_3(M))^2)\) exact 3AP differences of any size. For each positive listed difference, there are at most \(|S|\) candidate progressions in \(S\), each occurring after the thinning with probability \(\theta^3\). Their total expected count is \(o(\theta|S|)\). With probability tending to one deleting one site per offender costs \(o(\theta|S|)\) and preserves all upper occupancy constraints. This works for a prescribed menu; it makes no probabilistic assertion about directions chosen after seeing the sampled sites.

One may also require genuine local 3AP-freeness for all steps up to \(D\) by pre-intersecting with the translated periodic cap above, as long as \(\sqrt{\log(2+D)}=o(T^b)\).

For the general value of \(\tau<1/6\), use \(t=2^s+1\) selected positions in the interpolation construction, with \(s\) fixed large enough that \(1/(s+1)+\tau<1/6\). There are \(s\) degree-doubling lifts and the loss is \(O_s(T^{1/(s+1)}(\log T)^{s/(s+1)})\). The \(s\)-digit ternary cap supplies \(r_3((3^s+1)/2)\ge2^s\). The same proof now applies with this fixed starting length.

These estimates do not use a failure of doubling. They leave unrestricted the short windows below the fixed lower threshold and the windows with more than \(M\) sampled sites. In particular, testing all three-site windows at every stride would impose the original three-term restriction directly. The first construction, which assumes an actual bad doubling, additionally tests true short steps for any sublinear \(D\) and controls all the sufficiently long-stride windows with a polylogarithmic lower length cutoff.
