# Progression-free subsets of arbitrary finite sets of integers

Let \(r_k(m)\) be the largest size of a subset of \(\{0,\ldots,m-1\}\) without a nonconstant \(k\)-term arithmetic progression. For finite \(B\subset\mathbb Z\), let \(r_k(B)\) denote the corresponding maximum inside \(B\). Write \(\phi_k(m)=\min_{|B|=m} r_k(B)\).

There is an absolute constant \(C\) such that for all sufficiently large \(k\) and every \(m\ge1\),

\[
 \left(1-\frac C{\log k}\right)r_k(m)\ \le\ \phi_k(m)\ \le\ r_k(m).
\]

Every \(B\) with at most \(m\) elements admits a random \(k\)-AP-free subset in which each element has inclusion probability at least \((1-C/\log k)r_k(m)/m\). Taking an expectation gives the corresponding bound for every system of nonnegative site weights. In particular \(\phi_k(m)/r_k(m)\) tends to one as \(k\to\infty\), uniformly in \(m\). For \(k=3\) the construction in the final sections gives a uniform factor of \(23/96\). The asymptotic of the interval maximum for fixed \(k\) remains open.

Komlós, Sulyok and Szemerédi proved a constant-factor comparison for arbitrary sets and systems of linear equations. O'Bryant gives a construction involving the number of progressions in the input. Semchankau's Theorem 1 gives a factor \(1/4+o(1)\) along a sequence of lengths for each fixed \(k\), and the paper gives a five-point example with \(\phi_3(5)=3<4=r_3(5)\). The argument here concerns every length and pointwise inclusion probabilities. These comparisons refer to the cited papers. [O'Bryant, *Thick Subsets That Do Not Contain Arithmetic Progressions*](https://math.colgate.edu/~integers/n18/n18.pdf) · [Semchankau, *Maximal subsets free of arithmetic progressions in arbitrary sets*](https://arxiv.org/pdf/2010.04490)

## Two independent starting phases

Write \(\{s\}\in[0,1)\) for the fractional part of \(s\). Choose integers \(1\le Q<k\) and \(M=\operatorname{lcm}(1,\ldots,Q)\). Set
\[
 t=\frac{Q}{Q+1},\qquad h=\frac{Mt}{k-1},\qquad v=1-h,
\]
and assume \(h<1\). If \(\{a+jd\}\in[0,t)\) and \(\{b+jMd\}\in[0,v)\) for \(0\le j<k\), then the second sequence is ordinary affine in \(j\), for any starting phase \(b\).

Indeed the first cut gives \(1\le q\le Q\) and \(z\in\mathbb Z\) with \((k-1)|qd-z|\le qt\). To see this, put \(g=1-t\). If \(\|d\|_{\mathbb T}\le g\), no signed step of least absolute value can cross the omitted arc, and the full track gives the claim with \(q=1\). Otherwise Dirichlet gives \(q\le Q\) and \(|e|=|qd-z|\le1/(Q+1)=g\). The \(q\)-step tracks starting at indices 0 and 1 both make \(L=\lfloor(k-2)/q\rfloor\) ordinary steps of size \(e\) inside \([0,t)\). Their starts have real separation at least \(\|d\|_{\mathbb T}>g\ge |e|\). The two tracks together have span at least \((L+1)|e|\), so \((L+1)|e|\le t\). Now \(k-1\le q(L+1)\). Multiplying the slope estimate by \(M/q\) gives \(|Md-(M/q)z|\le h\). Consecutive folded readings in \([0,1-h)\) therefore differ by this same signed real step. Half-open arcs give uniqueness also at equality. [Kernel-checked slope and no-wrap lemmas](Erdos142Synchronizer.lean)

## Random integer labels

Choose \(\theta,\beta_0,\beta_1,\beta_2\) independently with Haar probability on \(\mathbb R/\mathbb Z\). For each \(x\in B\) define
\[
 U_x=\{\theta x+\beta_0\},\qquad V_x=\{M\theta x+\beta_1\},\qquad
 Z_x=V_x/v,\qquad W_x=\{m Z_x/M+\beta_2\}.
\]
Keep \(x\) as a candidate when
\[
 U_x<t,\qquad V_x<v,\qquad W_x<t,\qquad \{mZ_x\}<v,\qquad
 J_x=\lfloor mZ_x\rfloor\in S,
\]
where \(S\subset\{0,\ldots,m-1\}\) is a fixed \(k\)-AP-free set of size \(r_k(m)\).

For a fixed \(x\), the vector \((\theta,U_x,V_x,W_x)\) has the product Haar law. Conditional on \(\theta\), the first two starting phases translate independent uniforms. Conditional on \(\theta,U_x,V_x\), the last starting phase translates a third independent uniform. Consequently, conditional on \(V_x<v\), \(Z_x\) is uniform on \([0,1)\). Its integer label \(J_x\) and residual \(\{mZ_x\}\) then have independent uniform laws on \(\{0,\ldots,m-1\}\) and \([0,1)\), respectively. The exact candidate probability is
\[
 (tv)^2\,\frac{r_k(m)}m .
\]

For a \(k\)-AP of candidates, apply the two-phase statement to \(U_x,V_x\) along the progression. It makes \(V_x\), and thus \(Z_x\), ordinary affine on the whole progression. Apply the statement again to \(W_x,\{mZ_x\}\), whose circle slopes are in the required ratio \(1:M\). The residual \(\{mZ_x\}\) is ordinary affine as well. Therefore \(J_x=mZ_x-\{mZ_x\}\) is an integer arithmetic progression. By the choice of \(S\) it is constant.

Give candidates independent continuous random priorities. Retain the first \(k-1\) candidates in each label, or all of them when there are fewer. This rules out every nonconstant \(k\)-AP. To bound the loss for a particular \(x\), condition on its readings \((U_x,V_x,W_x)\) making it a candidate. The conditional law of \(\theta\) stays Haar by the product-law calculation. For each \(y\ne x\),
\[
 V_y=\{V_x+M(y-x)\theta\}
\]
is uniform under this conditioning, since \(M(y-x)\) is a nonzero integer. To compete with \(x\), \(V_y\) must belong to \([vJ_x/m,v(J_x+1)/m)\). Hence the expected number of competitors is at most \((|B|-1)v/m\le1\). No joint independence of the competitors is needed. Discarding \(x\) requires at least \(k-1\) competitors. Markov's inequality gives conditional survival at least \(1-1/(k-1)\). Every point has inclusion probability at least
\[
 c_k(Q)\frac{r_k(m)}m,\qquad c_k(Q)=(tv)^2\left(1-\frac1{k-1}\right).
\]
The interval itself gives \(\phi_k(m)\le r_k(m)\).

For the stated rate take \(Q=\lfloor\log k/(2\log 16)\rfloor\) for sufficiently large \(k\). The estimate \(\operatorname{lcm}(1,\ldots,Q)\le16^Q\) follows by rounding \(Q\) up to a power of two. In a doubling \(n\mapsto2n\), any prime whose exponent in the lcm increases has a power in \((n,2n]\), its exponent increases only once, and it divides \(\binom{2n}{n}\) by the factorial valuation formula. The product of the binomial bounds on dyadic doublings up to \(2^j<2Q\) is at most \(2^{2^{j+1}}\le16^Q\), with \(Q=1\) immediate. Thus \(M\le\sqrt k\), \(h=O(k^{-1/2})\), and \(c_k(Q)\ge1-O(1/\log k)\).

## A finite constant for three terms

For \(t_0\ge1\) choose a largest progression-free \(S_0\subset\{0,\ldots,t_0-1\}\). Put \(P=2t_0-1\), \(w=1/(2P)\), and draw independent Haar \(\theta,\beta\). Map \(x\) to \(\{\theta x+\beta\}\). Keep candidates in the half-open intervals of width \(w\) centered at the circle points \(s/P\) with \(s\in S_0\). Keep up to two candidates per interval by independent continuous priority.

For any three-term progression of candidates with labels \(s_0,s_1,s_2\), the integer \(s_0-2s_1+s_2\) is within strictly less than \(2wP=1\) of a multiple of \(P\). Indeed the three signed bin errors lie in \([-w/2,w/2)\), so their second difference lies in \((-2w,2w)\). The label defect is a multiple of \(P\) and has absolute value at most \(2t_0-2<P\). It vanishes. All three labels coincide by the choice of \(S_0\), which is precluded among the retained points.

Given a candidate site's exact circle image, \(\theta\) stays Haar and each other site's image is uniform. If \(D\) counts competitors in the same bin then \(\mathbb E D\le(m-1)w\). With \(d\) competitors the priority rule discards the site with probability \(\max(0,(d-1)/(d+1))\le d/6\) for every nonnegative integer \(d\). For \(d\ge1\) the latter bound is equivalent to \((d-2)(d-3)\ge0\). Every site therefore survives with probability at least
\[
  w r_3(t_0)\big(1-(m-1)w/6\big).
\]
For \(t_0=m\), \(mw\ge1/4\) and \((m-1)w\le1/4\). The probability is at least \(23r_3(m)/(96m)\) at every length. The same construction applies to longer progressions by taking \(S_0\) to be \(k\)-AP-free and applying the label identity to each consecutive triple.

## Upper bounds from local inequalities

Let \(P_k(B)\) be the convex hull of the indicator vectors of \(k\)-AP-free subsets of \(B\). On an interval of length \(N\), consider the linear relaxation maximizing \(\sum_i p_i\) with \(p|_B\in P_k(B)\) for every configuration of at most \(m\) sites. It includes weighted inequalities pulled back from arbitrary affine or polynomial sample patterns whenever the inequality is valid on the sample configuration and involves only individual site marginals.

The constant vector of value \(c_k(Q)r_k(m)/m\) is feasible. Each local distribution gives marginals at least this value, and further independent thinning can reduce every marginal to the target exactly. Thus this relaxation returns at least \(c_k(Q)N r_k(m)/m\). For \(k=3\) one can use \(23/96\) in place of \(c_k(Q)\). Partitioning into full \(m\)-site intervals and a remainder bounds the relaxation above by \(\lceil N/m\rceil r_k(m)\) when \(m\le N\). Higher joint moments and consistency of the local distributions beyond their individual marginals fall outside this calculation.

## Consistency of higher joint moments at fixed order

Fix an integer \(s\ge1\). For every \(m\ge2\) and every ground interval \([0,N)\) there are numbers \(y_T\) indexed by its subsets of at most \(s\) sites such that every \(B\subset[0,N)\) with \(|B|\le m\) supports a random three-term-progression-free set \(I_B\) with
\[
 \Pr(T\subset I_B)=y_T\qquad (T\subset B,\ |T|\le s).
\]
Consequently the local laws agree on their restrictions to intersections of at most \(s\) sites. They agree on all moments of order at most \(s\) even on larger intersections. Their common one-site density \(p\) satisfies
\[
 p\ge c_s\left(\frac{r_3(m)}m\right)^{s+1}
\]
for some \(c_s>0\) independent of \(m,N\). For \(s\ge2\) all distinct-site second moments have the same value. The resulting full matrix of second moments can therefore be taken positive semidefinite, even when \(N>m\). This statement only imposes local support and bounded-order moment consistency. It says nothing about positivity of higher-degree moment matrices on the full ground interval.

Use the centered bins of the preceding section at scale \(t_0=\lceil K_s m^{s+1}\rceil\), where \(K_s\) is a sufficiently large constant specified below. Write \(H\) for the random set of candidates on the full ground interval, before capping any bin occupancy, and \(q_0=w r_3(t_0)\) for its one-site density. Define
\[
 a_T=\begin{cases}
 \Pr(T\subset H) & T\text{ is progression-free},\\
 0 & \text{otherwise}.
 \end{cases}
\]
For a given \(B\) let \(H_B\) be the priority-capped version on \(B\). Its local moments \(a^B_T=\Pr(T\subset H_B)\) obey
\[
 0\le a_T-a^B_T\le \delta:=s q_0(m-1)w\qquad (|T|\le s,\ T\subset B).
\]
For progression-free \(T\), a difference requires some \(x\in T\) to have qualified and encountered another site of \(B\) in its bin. For each ordered pair \(x\ne z\) the probability of \(x\) qualifying and \(z\) sharing its bin is \(q_0w\), by pairwise independence of the raw circle readings. The union bound proves the estimate. Both moments vanish on dependent \(T\), and the empty-set moments equal one.

A small auxiliary distribution allows us to correct all these errors exactly. Set \(u_T=(4m)^{-|T|}\) on progression-free \(T\) of size at most \(s\), and zero on the others. On the family \(\mathcal F_B\) of free subsets of \(B\) of size at most \(s\), put atomic weights
\[
 b_B(T)=\sum_{\substack{U\in\mathcal F_B\\T\subseteq U}}(-1)^{|U|-|T|}u_U.
\]
The family is closed under taking subsets, so Boolean Möbius inversion shows its moments equal \(u_T\), including total mass \(u_\varnothing=1\). With \(j=|T|\), the sum of the absolute values of all terms apart from \(U=T\) is at most \((4m)^{-j}(\exp(1/4)-1)\). In particular \(b_B(T)\ge(4m)^{-j}(2-\exp(1/4))>0\).

Start with the half-and-half mixture of the actual law of \(H_B\) and these auxiliary atoms. On \(T\in\mathcal F_B\) add the signed atomic correction
\[
  d_B(T)=\frac12\sum_{\substack{U\in\mathcal F_B\\T\subseteq U}}
        (-1)^{|U|-|T|}(a_U-a^B_U).
\]
Its absolute value is at most \(\tfrac12(s+1)\delta m^{s-j}\). Since \(q_0\le1\), \(w=1/(4t_0-2)\le1/(2t_0)\) and \(m\ge2\), we have \(\delta\le s/(2K_s m^s)\). Taking, for example, \(K_s=4^{s+1}s(s+1)\) gives \(|d_B(T)|\le b_B(T)/2\) for all \(T\). The corrected measure stays nonnegative and its moments, again by inversion, equal
\[
 y_T=\tfrac12(a_T+u_T).
\]
The empty moment gives mass one. Each point has density at least \(q_0/2\). For distinct \(x,y\) we have \(a_{\{x,y\}}=q_0^2\) by pairwise independence. The singleton and pair targets therefore also equal the first and second marginals of the global mixture of iid Bernoulli fields with respective densities \(q_0\) and \(1/(4m)\). This supplies the claimed positive semidefinite matrix including the constant monomial.

For the quantitative density comparison, use \(s+1\) radix-\(2m\) digits from a largest progression-free subset of \([0,m)\). The resulting \(r_3(m)^{s+1}\) numbers are progression-free. In a midpoint equation each low digit has defect of magnitude strictly less than \(2m\), so the digit defect vanishes, and induction clears each higher digit. They belong to \([0,(2m)^{s+1})\subset[0,t_0)\) for the stated \(K_s\). Thus \(q_0/2\ge r_3(m)^{s+1}/(8t_0)\), proving the estimate.

In particular, bounds using only these local conditions need samples of size at least \(\exp(\Omega_s((\log N)^{1/3}/(\log\log N)^2))\) even to reach an upper density of \(\exp(-c(\log N)^{1/6}/\log\log N)\) for a fixed \(c>0\). This follows by combining the feasible density with the Behrend lower bound \(r_3(m)/m\ge\exp(-O(\sqrt{\log m}))\). Global positivity at higher degree, broader support and density increments are separate issues. [Raghavan's interval upper bound](https://arxiv.org/abs/2603.27045) · [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331)

There are also global positivity constraints with arbitrarily many coefficients. Assume \(m\ge s\ge3\), fix a set \(T\) of at most \(s-2\) sites, and put \(X_T=\prod_{x\in T}X_x\). Interpret the common moments as a linear functional \(\mathcal E(X_U)=y_U\) on square-free monomials, with \(X_x^2=X_x\). For every affine-linear polynomial \(L\) on all \(N\) sites,
\[
 \mathcal E(X_T L^2)\ge0.
\]
If \(T\) contains a progression this is immediate. Otherwise erase from \(L\) all sites \(i\) for which \(T\cup\{i\}\) is dependent, since their contributions vanish. Absorb the coefficients on \(T\) into the constant. Among the remaining distinct indices \(i,j\notin T\), the only entries lost by setting dependent moments to zero are pairs completing a progression with some site of \(T\). This graph has maximum degree \(3|T|\), since any two fixed distinct integers lie in at most three three-term progressions. Each such entry of the raw-plus-buffer mixture before zeroing is at most
\[
 \tfrac12(q_0w+b^{|T|+2}),\qquad b=1/(4m).
\]
Indeed all three raw readings of a qualifying progression lie in the same bin, so the pairwise bin collision bound applies. The mixture before zeroing has nonnegative quadratic form, with the iid component alone furnishing a lower bound of \(\tfrac12 b^{|T|+1}(1-b)\sum_{i\notin T}l_i^2\) from the conditional variance, where \(l_i\) are the remaining coefficients. A graph with maximum degree \(D\) and edge entries of absolute value at most \(u\) changes a quadratic form by at most \(Du\sum_i l_i^2\). Here \(3|T|b\le3/4\), \(1-b\ge7/8\), and
\[
 \frac{3|T|q_0 w}{b^{|T|+1}}
 \le \frac{3s\,4^{s-1}}{2K_s m^2}<\frac18.
\]
The variance covers the change. For one negative literal, \(\mathcal E((1-X_x)L^2)\ge0\) follows as well. In this case insert \(X_x=0\) in \(L\), start with the raw-plus-buffer mixture weighted by \(1-X_x\), and add the same edge entries on the degree-three graph of pairs completing an AP with \(x\). The iid variance margin is \(\tfrac12 b(1-b)^2\sum_{i\ne x}l_i^2\), which exceeds the possible edge error \(\tfrac32(q_0w+b^3)\sum_{i\ne x}l_i^2\) by the preceding estimates.

For comparison, Sjöland's Corollary 2.4 proves a cardinality threshold of at least \((p+3)/4\) in a specified degree-three optimization for fixed cardinality in a cyclic group of prime order \(p\). Here the objective is free-set size, the ambient interval has arbitrary length, and the same moment vector must also be realized on every \(m\)-site integer sample. [Sjöland, *Enumeration of three term arithmetic progressions in fixed density sets*](https://arxiv.org/pdf/1408.1063)

## Full degree-four positivity at constant density

For this separate assertion only, omit the requirement of realization on arbitrarily large samples \(B\). On any finite set of distinct integers there is a Boolean pseudoexpectation of degree four with one-site density \(p=10^{-6}\), vanishing on every nonconstant three-term AP monomial and all its multiples up to degree four. Its full quadratic moment matrix is positive semidefinite. Consequently a degree-four sum-of-squares bound based only on the Boolean equations and the forbidden triple equations cannot show \(r_3(N)<10^{-6}N\). Additional equations imposing a fixed cardinality on every assignment would be a different relaxation.

Let \(F(u)=1+2\cos(2\pi u)-\cos(4\pi u)\), so \(|F|\le4\), \(\int F=1\), and \(\int F^2=7/2\). Draw independent Haar \(\theta,\beta\) and set \(f_i=p F(i\theta+\beta)\). Initially assign each square-free moment on a set \(T\) the number \(\mathbb E\prod_{i\in T}f_i\), reducing exponents by the Boolean relations. The Fourier coefficients of \(F\) at \(0,\pm1,\pm2\) are \(1,1,-1/2\) respectively. Therefore
\[
 \mathbb E F(a\theta+\beta)F((a+d)\theta+\beta)F((a+2d)\theta+\beta)
 = \sum_n\widehat F(n)^2\widehat F(-2n)=0
\]
for nonzero integer \(d\), since \(a\theta+\beta,d\theta\) are independent Haar.

For a real multilinear \(L\) of degree at most two, write \(l_{ij}\) for its coefficient on \(X_iX_j\), \(i<j\). The initial value of the Boolean reduction of \(L^2\) is
\[
 \mathbb E L(f)^2+
 \sum_i\mathbb E\big[f_i(1-f_i)(\partial_i L(f))^2\big]+
 \sum_{i<j}l_{ij}^2\mathbb E[f_i(1-f_i)f_j(1-f_j)].
\]
For a direct algebraic proof, expand \(L\) in the centered formal variables \(X_i-f_i\) with the \(f_i\) fixed. Conditional formal multiplication uses the Boolean reduction and replaces square-free monomials by \(\prod f_i\), so different centered monomials are orthogonal and a centered square has formal value \(f_i(1-f_i)\). This polynomial identity permits negative \(f_i\).

Conditional on \(u=i\theta+\beta\), \(\theta\) is uniform. In \(\partial_i L(f)\), write the centered part as \(p\sum_{j\ne i}l_{ij}(F(u+(j-i)\theta)-1)\), taking \(l_{ji}=l_{ij}\). Its conditional mean is zero. Each nonzero Fourier frequency in \(\theta\) occurs at most four times, since its representations are \(n(j-i)\) with \(n=\pm1,\pm2\). Parseval and Cauchy–Schwarz bound its conditional mean square by \(4p^2\sum_{n\ne0}|\widehat F(n)|^2\sum_j l_{ij}^2=10p^2\sum_j l_{ij}^2\). The conditional mean of \(\partial_i L(f)\) is constant in \(u\), and its square contributes nonnegatively since \(\mathbb E f_i(1-f_i)=p(1-7p/2)>0\). Also \(|f_i(1-f_i)|\le5p\). The total potentially negative contribution of the single-index terms is therefore at most \(100p^3\sum_{i<j}l_{ij}^2\). Two distinct circle readings are independent. The pair term contributes exactly \(p^2(1-7p/2)^2\sum_{i<j}l_{ij}^2\).

Finally set every four-distinct-site moment containing a progression to zero. For sites \(a,a+d,a+2d,y\) the initial moment can differ from zero only if \(y=a+rd\) for
\[
 r=-(n_1+2n_2)/n_3,\qquad n_1,n_2\in\{-2,-1,0,1,2\},\quad n_3\in\{-2,-1,1,2\}.
\]
Indeed the \(n_3=0\) contribution vanishes in the cubic identity. Orthogonality in the two Haar variables gives the displayed resonance for the remaining terms. There are at most 100 values of \(r\). Given any distinct fixed pair of sites and \(r\), there are at most 12 placements of the ordered pair in the four distinct positions of the template \(\{0,1,2,r\}\). Each placement fixes the affine copy uniquely. Thus each row in the pair-indexed quadratic Gram matrix has at most 1200 altered entries. Each has magnitude at most \(4^4 p^4\). The change in the form is at most \(307200p^4\sum_{i<j}l_{ij}^2\). The pair variance margin exceeds this quantity plus the preceding \(100p^3\) loss for the stated \(p\). This proves positivity for every quadratic \(L\). All forbidden triple multiples have the required zero values, including those with a repeated site after Boolean reduction.
