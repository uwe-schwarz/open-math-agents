# Product tests for one-dimensional progression-free sets

Throughout, \(p\) is an odd prime and the scalar Fourier transform uses normalized counting measure on \(\mathbb F_p\).

## A product times a low-degree function

Let \(X_i\) be independent variables and \(u_i(X_i)\in\mathbb F_p\). Partition the coordinates into \(r\ge4k+2\) nonempty blocks. Put \(Y_j=\sum_{i\in B_j}u_i(X_i)\) and \(D_j=p\max_a\Pr(Y_j=a)\). Suppose that \(L(X)\) has \(L^2\)-norm at most one and Efron–Stein degree at most \(k\). This means its orthogonal decomposition into functions of coordinate subsets has zero components above size \(k\). For any factors \(g_i\) of \(L^2\)-norm at most one, every \(b\in\mathbb F_p\) and every scalar function \(G\),
\[
 \left|\mathbb E\,G\!\left(b+\sum_i u_i(X_i)\right)L(X)\prod_i g_i(X_i)\right|
 \le \|\widehat G\|_\infty \prod_{j=1}^r\sqrt{D_j}. \tag{1}
\]
In particular the constant is one when every block sum is uniform. This includes nonzero linear maps of independent uniform field coordinates. In that case the bound is attained for a single Fourier character and a suitable product.

For the proof, regard each whole block as one variable. The degree of \(L\) in the blocks is still at most \(k\). Put \(P_j=\prod_{i\in B_j}g_i\) and discard zero-norm cases. Let \(n_j=\|P_j\|_2\) and
\[
 q_{j,\xi}=|\mathbb E P_j e^{2\pi i\xi Y_j/p}|^2/n_j^2 .
\]
Each lies in \([0,1]\). Parseval applied to the function of \(a\) obtained by conditioning \(P_j\) on \(Y_j=a\), followed by Cauchy–Schwarz, gives \(\sum_\xi q_{j,\xi}\le D_j\). For fixed \(\xi\), expand each block factor \(P_j e^{2\pi i\xi Y_j/p}\) into its constant and mean-zero parts. The squared norm of the projection of their product onto block degree at most \(k\), divided by \(\prod_j n_j^2\), equals the probability of at least \(r-k\) successes for independent Bernoulli trials with probabilities \(q_{j,\xi}\).

Reducing each success probability to \(q_{j,\xi}/D_j\) lowers the probability of any such event by at most the multiplicative factor \(\prod_jD_j\). Indeed for every individual outcome, a success costs \(D_j\) and a failure costs at most one when comparing its old probability to its new probability. In each block now sample an independent label with probabilities \(q_{j,\xi}/D_j\) for the field frequencies and the remaining mass on an unused label. At least \(r-k\) copies of \(\xi\) imply that \(\xi\) has strict majority in each of two halves of sizes \(\lfloor r/2\rfloor,\lceil r/2\rceil\). The halves are independent, and in each half the majority events for different \(\xi\) are disjoint. Cauchy–Schwarz gives
\[
 \sum_\xi\sqrt{\Pr(\xi\text{ is a majority in both halves})}\le1 .
\]
Fourier inversion of \(G\), orthogonal projection against \(L\), and \(\prod n_j\le1\) give (1).

### Simultaneously over restrictions

Fix \(H\) lists of nonzero scalars \(s_{t,i}\in\mathbb F_p\), \(0<\lambda\le1\), and choose \(g_1,\ldots,g_d\) independently and uniformly in \(\mathbb F_p\). For sufficiently large absolute \(C\), if
\[
 d\ge C(r/\lambda)^3\log(2pHr),\qquad p\ge C r/\lambda ,
\]
there exists a choice of the \(g_i\) that works for all these lists, all offsets, and every restriction fixing at most \((1-\lambda)d\) coordinates. On the remaining axes, use independent fair Bernoulli digits with coefficients \(s_{t,i}g_i\). The active axes can be split into \(r\) blocks with \(D_j\le1+1/r\), giving the factor \(\sqrt e\) in (1). The same conclusion holds with digits distributed as the sum of two independent fair Bernoulli variables.

Put \(n=\lfloor\lambda d/r\rfloor\). For each \(\xi\ne0\) and list \(t\), the number of coordinates with \(\|\xi s_{t,i}g_i/p\|\le c n/d\) is binomial of mean at most \(n/4\), for sufficiently small absolute \(c\) and \(p\ge C d/n\). The notation takes centered representatives divided by \(p\). By Chernoff and a union bound over the \(H(p-1)\) pairs, some choice has fewer than \(n/2\) such coordinates for all pairs. Every block of at least \(n\) axes then has Bernoulli-sum Fourier coefficients at nonzero frequencies bounded by \(\exp(-c'n^3/d^2)\), because each factor has modulus \(|\cos(\pi\xi s_{t,i}g_i/p)|\). Fourier inversion gives \(D_j\le1+(p-1)e^{-c'n^3/d^2}\le1+1/r\). The binomial-digit characteristic function has the square of the Bernoulli modulus, so the same bounds hold.

### The inverse theorem and its loss

A fixed alphabet with exact integer midpoint relations is available if the endpoint and midpoint codings differ. Draw independent fair bits \(U_i,V_i\) and use the digit triple \((2U_i,U_i+V_i,2V_i)\). Its three pair projections are connected. All projected samples \(b+\sum_i g_i(\cdot)\), using these three codings, satisfy the midpoint equation. For a progression-free set in \([0,N)\), working in a prime group of order \(p>2N\) preserves absence of nonconstant progressions.

For a fixed pairwise-connected three-variable law, Bhangale, Khot, Liu and Minzer prove that a correlation at least \(\varepsilon\) of three 1-bounded functions gives product correlation at least \(\delta=\exp(-\varepsilon^{-O(1)})\) on a random restriction leaving a \(\delta\) fraction of coordinates, with probability at least \(\delta\). Their global witness is a product times an \(L^2\)-bounded function of degree \(\mathrm{poly}(1/\delta)\), with correlation \(2^{-\mathrm{poly}(\log(1/\delta))}\). Equation (1) converts witnesses on sufficiently mixed restricted charts to scalar Fourier bias. These quantitative statements are from [Bhangale, Khot, Liu and Minzer, On Approximability of Satisfiable k-CSPs VI](https://arxiv.org/abs/2411.15133).

In the fixed bit law, suppose the endpoint sum \(S=\sum_i g_i U_i\) has point masses between \((1-\eta)/p\) and \((1+\eta)/p\) for \(\eta\le1/4\). If \(A\) is a cyclic cap of density \(\alpha\), true triples with both independent endpoints in \(A\) and midpoint in \(A\) must have equal projected endpoints. Their probability is at most \((1+\eta)^2\alpha/p\). Each projected endpoint belongs to \(A\) with probability at least \((1-\eta)\alpha\), so balancing the midpoint function by subtracting \(\alpha\) gives absolute correlation at least \((1-\eta)^2\alpha^3-(1+\eta)^2\alpha/p\). For \(p\gg\alpha^{-2}\) this supplies \(\varepsilon\asymp\alpha^3\) as an input lower bound. The local inverse theorem therefore guarantees a witness only at \(\exp(-\alpha^{-O(1)})\). With \(h=\log(1/\alpha)\), the resulting coordinate budget for uniform control of the restrictions can be as large as \(\exp(\exp(O(h)))\log p\).

For comparison, direct Fourier expansion already gives \(\max_{\xi\ne0}|\widehat{1_A}(\xi)|\ge\alpha^2-1/p\) from the uniform cyclic progression count. The new inequality removes the cost of translating a product witness to a scalar coefficient. The available correlation bound at density \(e^{-h}\) still fails to strengthen the integer density increment.

## Optimal alphabet for a common coding

Suppose the same alphabet and scalar labeling are used at all three positions. A finite relation \(R\subseteq\Sigma^3\) contains all diagonals and maps to midpoint triples in \(\mathbb F_p\). Its *endpoint graph* joins two label values if they occur as endpoints of one of its triples. If this graph is connected and the labeling is nonconstant, there are at least
\[
 1+\lceil\log_2 p\rceil
\]
distinct label values. This number suffices, with both orientations of every triple and all three pair projections connected.

Identify equal label values first and let \(m\) be the number of values. Use the integer matrix with a row \(e_x+e_z-2e_y\) per nonconstant triple. Every rational null vector is constant. Otherwise clear denominators, subtract a common value, and divide out the greatest common divisor of the differences. Endpoints of every edge have the same parity, which by connectedness forces all differences even, a contradiction. The rational rank is \(m-1\). The distinct field labeling and the constant vector give two linearly independent null vectors modulo \(p\), so \(p\) divides a nonzero order-\((m-1)\) minor. Write each row as \((e_x-e_y)+(e_z-e_y)\) and expand by multilinearity. The resulting \(2^{m-1}\) directed-incidence minors are each \(0,1,-1\). This follows by expanding any column or row with at most one nonzero entry until all remaining rows have both entries, when their sum against the all-ones column is zero. Thus \(p\le2^{m-1}\).

For the matching construction start at \(a_1=(p+1)/2\) and let \(a_{j+1}=\lceil a_j/2\rceil\) until \(a_\ell=1\), where \(\ell=\lceil\log_2 p\rceil\). Use the \(\ell+1\) values \(0,a_1,\ldots,a_\ell\). Include \((0,a_1,1)\) and \((a_j,a_{j+1},c_j)\) for \(1\le j<\ell\), where \(c_j=a_j\bmod2\). Add reversed triples and every diagonal. Each noncore endpoint joins 0 or 1, and the wrap triple joins 0 to 1. Diagonals identify the two copies of each symbol in any pair-projection graph, and a midpoint gives a path connecting its two endpoints in the remaining two projections.

For a common labeling into any abelian group, subtract its value at zero. If \(e\) is then the value at 1, backward recurrence gives the exact value \(a_j e\) at each \(a_j\). The wrap gives \(pe=0\). More generally, for three separate maps into one abelian group whose sum vanishes on the support, swapping endpoints and using connectedness shows that their two endpoint maps differ by a constant. The diagonals then determine the midpoint map. Consequently the only nonconstant additive embeddings, after allowing coordinate constants, are obtained from the scalar \(\mathbb F_p\) labeling.

A related classical notion requires every symbol to have a nonconstant balancing pair as a midpoint. Nedev and Quas review the earlier Browkin–Diviš–Schinzel \(1+\log_2p\) determinant bound for balanced sets. Their condition differs from connectedness of the endpoint graph. Their example at \(p=13\) has minimal balanced size six, whereas the endpoint-connected alphabet here has five symbols. [Nedev and Quas, Balanced sets and the vector game](https://web.uvic.ca/~aquas/papers/paper31.pdf)

### Stability of the chain equations

Let \(\theta(0)=0\) and suppose a circle-valued label \(\theta\) satisfies each displayed chain and wrap equation up to circle distance \(\epsilon\). Then for some \(t\in\mathbb F_p\),
\[
 \max_{x\in\Sigma}\|\theta(x)-tx/p\|\le3\epsilon.
\]
Indeed denote \(\theta(1)\) by \(e\), take real representatives of the circle labels, and let \(r_0,r_j\) be the centered residuals in \(2\theta(a_1)-e\) and \(2\theta(a_{j+1})-\theta(a_j)-c_j e\). Solve for real corrections by the same inhomogeneous equations. The solution running forward has the form
\[
 \Delta_j=\gamma_j\Delta_e+E_j,\qquad
 \gamma_j=a_j-p/2^j\in[0,1),\quad |E_j|\le\epsilon.
\]
This follows by induction using division by two at each stage. At the last index \(\Delta_\ell=\Delta_e\), and \(1-\gamma_\ell=p/2^\ell>1/2\); hence \(|\Delta_e|\le2\epsilon\) and \(|\Delta_j|\le3\epsilon\). Subtracting the corrections leaves an exact circle labeling, classified above. If three phase functions satisfy all the diagonal and reversed relations to error \(\epsilon\), their endpoint phases differ by a constant up to \(O(\epsilon)\), since the endpoint graph has bounded diameter. The same argument then applies with an absolute constant.

### Stationary probabilities

For \(p\ge7\), enlarge the alphabet by the negatives of all chain values. It has \(m\le2\lceil\log_2 p\rceil+1\) elements. For each nonzero midpoint \(y\) take the nonconstant endpoint pair from the chain or its reflection. This has an endpoint in \(C=\{0,1,-1\}\), and at \(y=\pm1\) one endpoint is zero. At midpoint zero choose the opposite pair \(v,-v\) with \(v\) uniform on the nonzero symbols. Order every pair randomly. The analogous claim at \(p=3,5\) follows using the whole group with a uniform nonzero step.

The chain going from each midpoint to a uniformly chosen endpoint is irreducible. From any nonzero state one can reach \(C\), then zero, in at most two steps; zero can reach every nonzero state. Its stationary law \(\pi\) satisfies \(\pi(C)\ge(1-\pi_0)/2\) and \(\pi(C\setminus\{0\})\le2\pi_0\), so \(\pi_0\ge1/7\) and \(\pi_y\ge1/(7(m-1))\) for all nonzero \(y\). Drawing the midpoint from \(\pi\) gives equal marginals at all three positions and a nonzero field step almost surely. Mixing half this law with its all-equal diagonal counterpart puts probability \(\gg1/m\) on every supported triple. Adding the opposite pairs at zero preserves the universal group calculation by forcing \(\theta(-v)=-\theta(v)\) for a normalized common additive label.

There is also a uniform-marginal test with a constant probability of nonzero projected step. Give field value \(y\) exactly \(n_y=\lceil m\pi_y\rceil\) formal copies, with \(M=\sum_y n_y\le2m\), and put \(\mu_y=n_y/M\). Then \(\mu_y\ge\pi_y/2\) and \(\mu_y\ll\pi_y\). Draw the midpoint value from \(\mu\) and activate the stationary transition at \(y\) with probability \(\pi_y/(4\mu_y)\), repeating \(y\) otherwise. The active submeasure has mass \(1/4\) and preserves the starting marginal, so all three value marginals are \(\mu\). Choose each occurrence of each value uniformly and independently among its copies. The resulting symbol marginals are uniform, diagonal triples are supported, and every supported atom has probability \(\gg m^{-4}\). This construction allows distinct formal symbols to encode the same field value.


## Direct inverse inequality on whole projected triples

The \(L\)-times-product estimate is useful when the witness is given on the digit space. For the actual three scalar observables one can obtain a stronger estimate directly.

Let \((U,W,V)\) be a one-coordinate law in \(\mathbb F_p\) with \(U+V=2W\), and suppose its endpoint pair support is not contained in an affine line. Let \(\kappa\) be a lower bound on its positive endpoint pair masses. Fix \(H\) lists \(s_{t,i}\ne0\) as above, \(0<\eta,\lambda\le1\), and suppose
\[
 d\ge C\kappa^{-2}\lambda^{-3}\log(2pH/\eta),\qquad p\ge C/\lambda .
\]
There exist common coefficients \(g_i\) such that on every listed branch and every restriction leaving at least \(\lambda d\) independent axes, the sum of endpoint pairs \(s_{t,i}g_i(U_i,V_i)\) has pointwise probability between \((1-\eta)/p^2\) and \((1+\eta)/p^2\). Arbitrary fixed offsets at both endpoints are allowed, with their midpoint added at the middle position.

For a nonzero dual pair \(w\in\mathbb F_p^2\), noncollinearity supplies two support pairs \(z,z'\) with \(w\cdot(z-z')\ne0\). A uniform \(g_i\) makes the phase difference \(s_{t,i}g_i w\cdot(z-z')\) uniform. Whenever its distance modulo one is at least \(c\lambda\), the square of the single-coordinate Fourier modulus is at most \(1-c'\kappa^2\lambda^2\), by expanding it as the expectation of the cosine of a difference. With the same Chernoff argument as before, simultaneously for all \(H(p^2-1)\) choices at most \(\lambda d/2\) axes fail this phase-separation test. Any surviving chart therefore has nonzero Fourier moduli at most \(\exp(-c''\kappa^2\lambda^3 d)\), which gives the pointwise claim by Fourier inversion.

Let \(X,Y,Z\) be a projected triple on any such chart. For scalar functions \(|f|\le1\) and any \(g,h\), it follows that
\[
 |\mathbb Ef(Y)g(X)h(Z)|
 \le \|\widehat f\|_\infty\|g\|_2\|h\|_2+\eta\|g\|_1\|h\|_1 .
\]
Indeed, replacing the endpoint law by independent Haar marginals incurs at most the second term. In the remaining expression \(Y=(X+Z)/2\) and the first term follows by scalar Fourier inversion and Cauchy–Schwarz. In particular if \(A\) is a cap of density \(\alpha\), choose \(f=1_A-\alpha,\ g=h=1_A\). Pair flatness gives
\[
 \|\widehat{1_A-\alpha}\|_\infty
 \ge (1-\eta)\alpha^2-\eta\alpha-(1+\eta)/p .
\]
To recover the uniform constant up to a small relative error, take \(\eta\ll\alpha\); this costs \(O(\log(1/\alpha))\) in the chart dimension. This direct inverse inequality uses exact midpoint equations and applies across all the chosen restrictions. Every surviving chart also preserves each scalar set density to within the same \(1\pm\eta\) factor. Thus choosing more restrictions within this fully mixed family cannot itself provide a fixed density increment.

