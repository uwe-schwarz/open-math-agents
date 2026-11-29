# Quadratic phases on finite windows and scalar projections

Let \(p\) be an odd prime and \(x_i\) independent and uniform in \([M]=\{0,\ldots,M-1\}\), \(M\ge8\). Write \(e(t)=e^{2\pi it}\), \(e_p(a)=e(a/p)\), and \(\phi(x)=\sum_i g_i x_i\bmod p\). A mixed coordinate block here means that every point probability of its scalar sum is at most \(D/p\), for an absolute \(D\). The simultaneous mixing argument in [Product tests](Erdos142CylinderTests.md) gives such blocks for Bernoulli digits; for general \([M]\), use the factor from a pair of adjacent input values, or check the mixing hypothesis directly. Translation of the boxes or their scalar sums can be absorbed into the linear and constant terms.

## Recovering a common frequency from a product phase

Suppose \(|F|\le1\) on \(\mathbb F_p\), \(P(x)=\prod_i P_i(x_i)\) with \(|P_i|=1\), and
\[
 |\mathbb E F(\phi(x))P(x)|\ge\tau .
\]
If the axes split into two mixed blocks, some scalar frequency \(\xi\) satisfies both
\[
 |\widehat F(\xi)|\ge c_D\tau,\qquad
 \prod_i|\mathbb E P_i(x_i)e_p(\xi g_i x_i)|\ge c_D\tau^2 . \tag{1}
\]
Our Fourier convention is \(F(t)=\sum_\xi\widehat F(\xi)e_p(\xi t)\). To see (1), let \(u_{j,\xi}\) denote the absolute block-factor expectation. Parseval and Cauchy–Schwarz give \(\sum_\xi u_{j,\xi}^2\le D\), so \(w_\xi=u_{1,\xi}u_{2,\xi}\) has \(\sum_\xi w_\xi\le D\). Fourier inversion gives \(\sum_\xi|\widehat F(\xi)|w_\xi\ge\tau\). Frequencies with \(|\widehat F(\xi)|<\tau/(4D)\) contribute at most \(\tau/4\). Frequencies with \(w_\xi<\tau^2/(16D)\) contribute at most \((\sum_\xi|\widehat F(\xi)|^2)^{1/2}(\sum_{w_\xi<\tau^2/(16D)}w_\xi^2)^{1/2}\le\tau/4\). This proves the claim. The same proof permits arbitrary within-block phase functions when the full phase factors between the two blocks.

For a linear phase of one digit,
\[
 c\min(1,M^2\|s\|^2)\le1-|\mathbb E_{u\in[M]}e(su)|
\]
with absolute \(c>0\). More generally,
\[
 \min(1,M^4\|a\|^2+M^2\|b\|^2)
 \le C\left(1-\left|\mathbb E_{u\in[M]}e\!\left(a\binom u2+bu\right)\right|\right). \tag{2}
\]
For completeness, let the deficiency on the right be \(\epsilon\). After multiplication by a unit scalar the mean squared distance of the phase from one is \(2\epsilon\). For \(1\le v\le M/4\), average first and second multiplicative differences over the available \(u\); each translated interval has relative mass at least \(1/2\). The triangle inequality in \(L^2\) gives \(\|a v^2\|\le C\sqrt\epsilon\), since the second difference equals the constant \(e(av^2)\). For small enough \(\epsilon\), successively taking \(v=1,2,4,\ldots\) forces \(\|a\|\le C\sqrt\epsilon/M^2\): if \(\|t\|,\|4t\|\le s<1/5\), then \(\|t\|\le s/4\). Choose the centered representative of \(a\) and remove \(a\binom u2\) pointwise at cost \(O(\sqrt\epsilon)\). The remaining linear phase still has \(L^2\)-distance \(O(\sqrt\epsilon)\) from a constant. Its first differences over powers of two give \(\|b\|\le C\sqrt\epsilon/M\) in the same way. When \(\epsilon\) exceeds the fixed threshold, (2) follows after increasing \(C\).

Consequently, if a diagonal quadratic \(Q=\sum_i a_i\binom{x_i}{2}+b_i x_i\) has \(|\mathbb E F(\phi)e(Q)|\ge\delta\), there is one scalar frequency \(\xi\) with
\[
 \sum_i\min(1,M^4\|a_i\|^2+M^2\|b_i+\xi g_i/p\|^2)
 \le C_D(1+\log(1/\delta)).
\]
This follows by summing (2) and using \(1-u\le-\log u\) in (1). An arbitrary scalar phase \(e_p(\beta\phi^2)\) multiplying \(e(Q)\) may first be absorbed into \(F\).

## A mixed quadratic Hessian

Let \(I,J\) partition the axes and let
\[
 Q(x,y)=Q_I(x)+Q_J(y)+B(x,y),\qquad B(x,y)=\sum_{j\in J}B_j(x)y_j,
\]
where the \(B_j\) are circle-valued linear forms on the integer \(I\)-coordinates. Assume \(J\) has two mixed blocks and \(|\mathbb E F(\phi_I x+\phi_J y)e(Q(x,y))|\ge\delta>0\). Define
\[
 \rho_M(v)=\left(\sum_{j\in J}\min(1,M\|v_j\|)^2\right)^{1/2},
 \qquad u_J=(g_j/p)_{j\in J}.
\]
Then one can fix \(x_0\in[M]^I\) and find \(H\subseteq[M]^I-x_0\) of relative density \(\ge c_D\delta^2\) such that for every \(h\in H\) there is \(\xi_h\in\mathbb F_p\) with
\[
 \rho_M(B_\bullet(h)+\xi_h u_J)^2\le C_D(1+\log(1/\delta)),
 \qquad |\widehat{\Delta_{\phi_I h}F}(\xi_h)|\ge c_D\delta^2 . \tag{3}
\]
Here \(\Delta_t F(s)=F(s+t)\overline{F(s)}\).

Apply Cauchy–Schwarz to the outer \(y\)-average after expressing the correlation as the \(y\)-average of an inner \(x\)-average times \(e(Q_J(y))\). Expanding the resulting square and taking absolute values gives
\[
 \delta^2\le\mathbb E_{x,x'}
 \left|\mathbb E_y F(\phi_J y+\phi_I x)
       \overline{F(\phi_J y+\phi_I x')}\,e(B(x-x',y))\right|.
\]
The two scalar factors are translates of one scalar derivative. For at least \(\delta^2/2\) of all pairs, the inner absolute value is at least \(\delta^2/2\). Fix a favorable \(x'=x_0\) by averaging. Apply (1) to this linear product phase on \(J\); the translation of the scalar derivative preserves its Fourier magnitudes. Summing the linear case of (2) proves (3).

If the signatures of distinct scalar frequencies have mutual \(\rho_M\)-distance greater than \(4\sqrt{C_D(1+\log(1/\delta))}\), the frequencies in (3) are unique. Moreover
\[
 h_1+h_2=h_3+h_4,\quad h_i\in H
 \quad\Longrightarrow\quad
 \xi_{h_1}+\xi_{h_2}=\xi_{h_3}+\xi_{h_4}.
\]
Indeed \(\rho_M\) satisfies the triangle inequality and the four linear forms cancel. Random scalar generators on a large block satisfy the separation condition with high probability: uniformly in nonzero \(\xi\), a positive fraction of \(\xi g_j/p\) have circle distance at least a fixed constant, by Chernoff and a union bound when \(|J|\gg\log p+\log(1/\delta)\).

There is a way to pass these exact frequency relations to the scalar group with a cost independent of \(|I|\). Suppose \(I=I_1\sqcup I_2\), both blocks mixed. Put
\[
 \mathcal G=\{(\phi_I h,\xi_h):h\in H\}\subseteq\mathbb F_p^2,\qquad
 \gamma=|H|/M^{|I|}.
\]
Then \(|\mathcal G|\le C_D\delta^{-4}p\) and its additive energy is at least \(c_D\gamma^4p^3\). The size bound follows from (3) and Parseval on each scalar derivative. For the energy bound, sample independent rows \(u,u'\) on \(I_1\) and columns \(v,v'\) on \(I_2\), inside the translated box defining \(H\). Repeated Cauchy–Schwarz gives probability at least \(\gamma^4\) that all four corners belong to \(H\). Their \((\phi,\xi)\)-labels form a parallelogram by the preceding implication. Each prescribed scalar quadruple of corner sums has probability at most \(D^4/p^3\), since among four independent row/column hashes with point masses \(\le D/p\), fixing a parallelogram of sums leaves only one free field parameter. Counting distinct quadruples proves the energy bound. The Balog–Szemerédi–Gowers theorem therefore gives a subset of the scalar graph of cardinality \(\delta^{O_D(1)}p\) and doubling \(\delta^{-O_D(1)}\). This controls the actual projected slopes from (3). Identifying them with a single field-linear function \(t\mapsto\beta t\) requires further information.

## Direct transfer to the scalar uniformity norm

If the axes instead split into three blocks whose scalar sums have pointwise distributions \((1\pm\eta)/p\), then for every quadratic \(Q\) and \(|F|\le1\),
\[
 |\mathbb E F(\phi)e(Q)|^8\le \|F\|_{U^3(\mathbb F_p)}^8+O(\eta).
\]
A quadratic phase is a product of three bounded functions, each missing one whole block. Three successive Cauchy–Schwarz steps bound its correlation by the box norm of \(F(Y_1+Y_2+Y_3)\). Replacing the six independent block sums by independent field-uniform variables changes the resulting eightfold expectation by \(O(\eta)\). Under the latter law it equals the usual scalar \(U^3\) moment, since the base point and the three coordinate increments are independent uniform field values. More generally the same argument applies to degree \(k\) and \(k+1\) mixed blocks, with \(2^{k+1}\) in place of eight and an error \(O_k(\eta)\).

This estimate identifies the scalar observable to which an inverse theorem can be applied. General inverse theorems over cyclic groups allow a locally quadratic phase or a nilsequence. A single global field-quadratic phase is a stronger conclusion. [Green and Tao, An inverse theorem for the Gowers \(U^3\)-norm](https://doi.org/10.1017/S0013091505000325)


## Separated row sums and a finite residual range

Write \(r_0=1+\log(1/\delta)\), \(R=\sqrt{C_Dr_0}\) and let \(V=\mathbb T^J/\langle u_J\rangle\) with the quotient of \(\rho_M\). The class of \(B_\bullet(x-x_0)\) lies in the radius-\(R\) ball with probability at least \(\gamma\gg_D\delta^2\). For arbitrary integers \(1\le s_i\le M/2\), all the vectors \(s_i[B_\bullet(e_i)]\) lie within distance \(2R\) of the \(\{-1,0,1\}\)-span of \(O_D(r_0)\) of them.

Indeed choose a maximal sublist whose subset sums are pairwise more than \(2R\) apart. For a single digit and step \(s_i\), the paths along residue classes modulo \(s_i\) each have at least two vertices. Pair successive vertices, leaving at most one singleton per path. Thus with probability at least \(1/2\) a uniform digit supplies a fair binary increment of size \(s_i\) after conditioning on the chosen pair or singleton. Conditional on all other data, at most one choice of the active binary increments from the separated sublist can land in the ball. A sublist of size \(r\) therefore gives \(\gamma\le(3/4)^r\). Maximality now proves the claim. If \(M\) is a power of two, all independent binary digits at all scales may instead be used in a single separated sublist.

There is a stronger conclusion when concentration is at one exact group element. In any abelian group, if \(S=\sum_i\epsilon_i v_i\) with independent fair bits has a point mass at least \(\rho=e^{-h}\), then
\[
 |\operatorname{supp} S|\le \exp(C(h+1)^2).
\]
A maximal list of \(v_i\) with distinct subset sums has length \(r\le h/\log 2\), by conditioning as above. Write every \(v_i\) as a ternary combination of the list, fixing the same combination for repeated elements. There are at most \(3^r\) types. A type of order \(q\) occurring \(n\) times contributes a binomial law on its cyclic subgroup, of maximum mass at most \(1/q+C/\sqrt n\). For finite \(q\), Fourier inversion proves this by summing \(|\cos(\pi j/q)|^n/q\) and comparing with a Gaussian integral. For infinite order use the ordinary central binomial bound. Convolution cannot increase maximum mass. Thus types of order greater than \(2/\rho\) each occur at most \(C/\rho^2\) times. Their sums have all ternary-basis coefficients bounded by \(3^rC/\rho^2\), yielding \(\exp(O((h+1)^2))\) possibilities.

For the other types take a maximal rationally independent set of their ternary representatives in \(\mathbb Z^r\). The lattice generated by that sublist has index at most \(r^{r/2}\) in its saturation by Hadamard's determinant bound on a nonzero full-rank minor. The image of the sublattice has size at most \((2/\rho)^r\) since each of its chosen generators has small order. The image of the saturation therefore has size at most \(r^{r/2}(2/\rho)^r\) and contains all sums of the remaining types. The case \(r=0\) is immediate.

## Independent axis dilations

Suppose now that \(B(x,y)=e_p\)-phase coefficients are specified by a fixed field matrix \(C\), so that the exponential of the mixed part is \(e_p(\sum_j (Cx)_j y_j)\). Replace the \(J\)-side digits and hash directions by \(\lambda_j y_j,\lambda_jg_j\), with independent \(\lambda_j\) uniform on \(\mathbb F_p^\times\), and \(2\le M\le p\). Suppose the average over the dilations of the absolute correlation is at least \(\delta\), and the probability of the two needed \(J\)-blocks failing the mixing bound is at most \(c\delta^2\). The pure \(I\)- and \(J\)-terms may vary with the branch. Assume \(g_j\ne0\). With one fixed scalar observable \(F\), there exists a vector \(w\) such that
\[
 \operatorname{rank}_{\mathbb F_p}(C-g_J w^{\mathsf T})\le C_D(1+\log(1/\delta)).
\]
Here \(C\) has rows indexed by \(J\). For \(M<8\), only the elementary linear version of (2) is required. The same statement permits different scalar observables on different branches if \(|J|\ge C_D(\log p+\log(1/\delta))\).

The proof of (3), averaged over branches before fixing an anchor, gives positive probability \(\gg_D\delta^2\) of an \(I\)-difference \(h\) and branch with
\[
 \sum_j\min(1,M^2\|\lambda_j((Ch)_j+\xi g_j)/p\|^2)\le C_Dr_0 .
\]
For fixed \(h\) and fixed \(F\), \(\xi\) ranges over \(O_D(\delta^{-4})\) choices from the scalar derivative by Parseval. For every nonzero residual entry, the dilated residue is uniform over the nonzero field values, giving a contribution bounded below by an absolute constant with probability bounded below by an absolute constant, independently in the nonzero entries. Chernoff and a union bound show that with probability \(\gg_D\delta^2\) over \(h\), some \(\xi_h\) has at most \(r=C_Dr_0\) nonzero residual entries. With varying \(F\) use all \(p\) choices instead: at most one \(\xi\) can have fewer than \(|J|/2\) nonzero entries, and the other choices cost at most \(p\exp(-c|J|)\). This proves the asserted alternative.

If \(|J|\le2r\), the rank bound is immediate. Otherwise, fix one coordinate \(j_0\) agreeing on at least half the good \(h\), then fix the second \(I\)-point by averaging. For \(w=C_{j_0,\bullet}/g_{j_0}\), the matrix \(C-g_J w^{\mathsf T}\) sends at least \(\gamma\gg_D\delta^2\) of the vectors of a translated uniform digit box to Hamming weight at most \(r\). Any specified \(s\) independent output equations hold with probability at most \(M^{-s}\), by conditioning on all except pivot coordinates. If the matrix has rank \(R_1\ge r\), consider \(R_1\) independent rows. Then
\[
 \gamma\le \sum_{u=0}^r \binom{R_1}{u}M^{-(R_1-u)} .
\]
For \(R_1\ge20r\) this decays exponentially in \(R_1\), uniformly in \(M\ge2\), by the binomial entropy bound. The stated rank conclusion follows.

### Short dilations in a larger parent interval

A parent box \([L]^J\) admits a dimension-independent sampling by exact child marginals. For \(L\ge8M\) choose each \(\lambda_j\) independently and uniformly between 1 and \(K=\lfloor L/(4M)\rfloor\). In each full consecutive block of \(M\lambda_j\) parent sites, partition the block into \(\lambda_j\) progressions of length \(M\) and step \(\lambda_j\). Partition the final incomplete block into singletons. Choose a class with probability proportional to its size, independently for each axis. A uniform point of the selected product chart is exactly uniform in the parent. Each axis has a full progression with probability at least \(3/4\) conditional on its step. One may leave the \(I\)-axes at their full parent width. Basepoint changes produce pure terms and a shift of the scalar argument, which preserves magnitudes of Fourier coefficients of each scalar derivative.

For a scalar circle coefficient \(z\),
\[
 \mathbb E_\lambda \min(1,M^2\|\lambda z\|^2)\gg \min(1,L^2\|z\|^2).
\]
For \(K\|z\|\le1/M\) this follows directly by taking \(\lambda\) between \(K/2\) and \(K\). Otherwise, if more than nine tenths of all \(\lambda\) had \(\|\lambda z\|<c/M\), then for every integer \(1\le v\le K/2\) some pair \(\lambda,\lambda+v\) would be good, implying \(\|vz\|<2c/M\). Dyadic doubling would force \(\|z\|\le Cc/(KM)\), a contradiction for small \(c\). Bounded \(K\) can be handled using \(\lambda=1\).

For a fixed vector of residuals \(z_j\), the active child contributions are independent numbers in \([0,1]\) with total mean \(\gg\sum_j\min(1,L^2\|z_j\|^2)\). Their lower tail is exponentially small in this mean by Chernoff. Thus when child hash blocks are mixed outside a set of mass \(o(\delta^2)\), the derivative-spectrum union bound gives (3) at the parent precision \(1/L\). The expected number of inactive axes can be proportional to \(|J|\); the proof only uses independent constant-probability activation. This avoids shrinking the longest step by \(|J|\).

## A global phase-density increment for a rank-one mixed part

Suppose that the mixed phase is \(e_p(\psi_I(x)\phi_J(y))\) with \(\psi_I(x)=\sum_{i\in I}u_i x_i\), \(x\) uniform on \([L]^I\), \(L\le p\), and arbitrary pure phases on \(I\) and \(J\). Assume both \(I\) and \(J\) each split into two mixed blocks, the \(J\)-side signature separation in (3) is large enough to identify its unique scalar slope, and \(|\mathbb E F(\phi)e(Q)|\ge\delta\). Then there are absolute powers of \(\delta\), with constants depending only on the mixing bound \(D\), giving \(\gamma=\delta^{O_D(1)}\) up to an absolute multiplicative constant and a set \(B_0\subseteq\mathbb F_p\) with \(|B_0|\ge\gamma p\) such that
\[
 \forall b\in B_0\quad \exists a_b\in\mathbb F_p,\qquad
 \sum_{i\in I}\min(1,L^2\|(a_b g_i+b u_i)/p\|^2)\le C_Dr_0. \tag{4}
\]
Indeed (3) gives a positive \(\gg_D\delta^2\) fraction of the translated input box on which \(-\psi_I h\) belongs to the \(c_D\delta^2\)-spectrum of \(\Delta_{\phi_Ih}F\). Since (in this case) the exact slope already realizes zero signature error, uniqueness identifies it. Each scalar argument allows at most \(O_D(\delta^{-4})\) such slopes. The joint law \(\nu\) of \((\phi_I x,\psi_I x)\) therefore gives mass \(\gg_D\delta^2\) to a translate of a set of size \(O_D(p\delta^{-4})\). By Cauchy–Schwarz its collision probability is at least \(c_D\delta^8/p\). For the normalized digit characteristic function \(K_L\), set
\[
 W_{a,b}=\prod_{i\in I} |K_L((a g_i+b u_i)/p)|^2.
\]
Parseval gives \(\sum_{a,b}W_{a,b}=p^2\sum_v\nu(v)^2\gg_D\delta^8p\). For each \(b\), the two mixed \(I\)-blocks give \(\sum_a\sqrt{W_{a,b}}\le D\) by the block Parseval bound and Cauchy–Schwarz. In particular \(\sum_a W_{a,b}\le D\). Thus for \(\gg_D\delta^8p\) values of \(b\), some \(a_b\) has \(W_{a_b,b}\gg_D\delta^{16}\). Taking logarithms and applying the linear case of (2) gives (4).

There is a stronger conclusion under high redundancy. Assume \(\gamma p\ge4,\ L\ge C/\gamma\) and every nonzero signature \((a g_i/p)_{i\in I}\) has \(\rho_L\)-norm greater than \(10\lceil 2/\gamma\rceil\sqrt{C_Dr_0}\). Then \(u_i=\beta g_i\) outside at most \(O_D(r_0)\) axes, for some \(\beta\in\mathbb F_p\).

To prove this, (4) enforces every balanced additive relation involving at most \(6\lceil2/\gamma\rceil\) elements of \(B_0\) on their \(a_b\)-labels, by the triangle inequality and the signature separation. Put \(k=\lceil2/\gamma\rceil\). Cauchy–Davenport gives \(k(B_0-B_0)=\mathbb F_p\). On a sum of \(k\) differences define the label as the corresponding sum of label differences. Comparing two representations uses at most \(4k\) elements, and checking additivity uses at most \(6k\). Thus the labels extend to a homomorphism on the whole field group, so \(a_b=-\beta b+c\) on \(B_0\). Subtraction in (4) now gives, for every \(b\in B_0-B_0\),
\[
 \sum_{i\in I}\min(1,L^2\|b(u_i-\beta g_i)/p\|^2)\le4C_Dr_0.
\]
On averaging over that difference set, each nonzero \(u_i-\beta g_i\) contributes at least an absolute positive constant since the set has at least \(\gamma p\) distinct elements and \(L\ge C/\gamma\). This proves the claim.

Suppose the \(I\)-hash is still mixed to the same bound after deleting these \(O_D(r_0)\) axes; a robustly mixed random hash has this property. Freeze their digit values so the original absolute correlation is still at least \(\delta\), by averaging. On the remaining axes the mixed phase is exactly \(\beta\phi_I\phi_J/p\) up to pure terms and scalar shifts. Subtracting \(\beta(\phi_I+\phi_J)^2/(2p)\), with division by 2 in the field, leaves a product of two pure phase functions. The two-block proof of (1) thus gives
\[
 \exists v\in\mathbb F_p,\qquad
 \left|\mathbb E_{t\in\mathbb F_p} F(t)e_p(\beta t^2/2+vt)\right|\ge c_D\delta .
\]
The frequency may absorb the previously frozen values. For \(F=1_A-\alpha\) with \(\alpha=|A|/p\), this already implies a genuine global phase-cell increment. Divide the circle into intervals of diameter at most \(c_D\delta/(4\alpha)\) in chordal distance. Replacing the exponential by its value at a representative of each interval changes the correlation by at most \(c_D\delta/2\), since \(\|F\|_1\le2\alpha\). The signed deviations of these cells sum to zero, and their absolute values sum to at least \(c_D\delta/2\). The positive deviations therefore sum to at least \(c_D\delta/4\). At least one nonempty cell of the scalar quadratic has density at least \(\alpha+c_D\delta/4\). This is conditional on a rank-one mixed Hessian with the stated redundant chart parameters. An arbitrary progression-free set has not been shown to supply such a witness at the correlation needed for a fixed relative gain.


## Arbitrary mixed Hessians with a highly redundant hash

The preceding rank-one increment extends to arbitrary quadratic \(Q\) if the \(J\) block is sufficiently large relative to \(I\) and the parent width. Under the conditions below there is a global scalar quadratic Fourier coefficient of \(F\) of size \(\gg_D\delta\). In particular the loss need not be a power of \(\delta\).

Use side length \(L\) on both blocks, write \(r_0=1+\log(1/\delta)\), assume \(L\le p\), and keep the previous two-block mixing hypotheses on each of \(I,J\). Let \(\gamma_0=c_D\delta^2,\ \gamma_1=c'_D\delta^8\) with sufficiently small fixed constants. Require \(L\ge C_D/\gamma_1\), \(\gamma_1 p\ge4\), and let
\[
 T=20(1+|I|L)\lfloor 4/\gamma_0\rfloor! .
\]
Assume the minimum nonzero scalar signature norm on \(J\) exceeds \(T\sqrt{C_Dr_0}\), and that on \(I\) it exceeds \(10\lceil 2/\gamma_1\rceil\sqrt{C_Dr_0}\). Assume also that after deletion of \(C_Dr_0\) arbitrary \(I\)-coordinates its remaining scalar sum still has point masses at most \(D/p\). The constants in these hypotheses can be enlarged. For independent uniform generators, signature norms are \(\gg\sqrt{|I|}\) and \(\gg\sqrt{|J|}\) simultaneously for nonzero frequencies with high probability once each block has size \(\gg\log p\). The needed dimensions can therefore be very large.

Write \(t_h=\phi_I h\),
\[
 U_\xi(h)=|\widehat{\Delta_{t_h}F}(\xi)|,\qquad
 W_\xi(h)=|\mathbb E_y e(B(h,y))e_p(\xi\phi_Jy)|.
\]
On the **whole** difference box \([-(L-1),L-1]^I\), declare a pair \((h,\xi)\) significant when \(U_\xi(h)\ge c_D\delta^2\) and \(W_\xi(h)\ge c_D'\delta^4\). For each \(h\), the total contribution \(\sum_\xi U_\xi(h)W_\xi(h)\) from insignificant pairs is \(\le\delta^2/4\): use \(\sum_\xi W_\xi\le D\) for the first threshold and Cauchy–Schwarz with \(\sum_\xi U_\xi^2\le1\) for the second. The linear digit estimate implies \(\rho_L(B_\bullet(h)+\xi u_J)\le\sqrt{C_Dr_0}\) on significant pairs. Thus at most one \(\xi_h\) is significant, and every balanced integer relation among at most \(T\) elements of their domain holds for their \(\xi_h\)-labels. Here the length counts terms with multiplicity. The domain is symmetric, with \(\xi_{-h}=-\xi_h\) because conjugation and scalar translation preserve the corresponding magnitudes.

The Cauchy–Schwarz calculation leading to (3) shows that the domain has density at least \(\gamma_0\) on some anchored translate of \([L]^I\). For each \(i\in I\), choose a fiber of this subset parallel to coordinate \(i\) with at least \(\gamma_0 L\) elements. Two of these differ by \(n_i e_i\) for a positive \(n_i\le 4/\gamma_0\), by ordering the fiber and using its smallest gap. Write \(n_i e_i=h_i^+-h_i^-\) and define \(w_i=(\xi_{h_i^+}-\xi_{h_i^-})/n_i\in\mathbb F_p\). All \(n_i<p\). For a fixed point \(h_0\) in the domain and every other point \(h\) of the **whole** domain, put \(n_*=\operatorname{lcm}_i n_i\). Then
\[
 n_*(h-h_0)=\sum_i \frac{n_*(h-h_0)_i}{n_i}(h_i^+-h_i^-).
\]
This balanced relation has length at most \(T\), since \(n_*\le\lfloor4/\gamma_0\rfloor!\) and every coordinate difference has absolute value at most \(2L\). It therefore holds for the labels. Division by \(n_*\) is legitimate modulo \(p\), as each \(n_i\) is coprime to \(p\). The resulting identity is \(\xi_h=w\cdot h+c\) throughout the domain. Symmetry forces \(2c=0\), hence \(c=0\).

The argument for (4) only used a positive fraction of a translated uniform \(I\)-box on which \((\phi_I h,\psi_I h)\) lies, up to a sign, in the derivative spectrum. Applying it here to \(\psi_I h=w\cdot h\) shows \(w_i=\beta g_i\) off an exceptional set \(E\) of size at most \(C_Dr_0\). Freeze the coordinates in \(E\) by averaging the **original** phase correlation, retaining absolute value at least \(\delta\). A scalar translation of \(F\) preserves all derivative Fourier magnitudes and can be absorbed into the final linear coefficient. For every difference in the surviving axes, extend it by zeros on \(E\). Every significant original frequency for that difference now equals \(\beta t_h\).

Replace \(F\) by \(G(t)=F(t)e_p(-\beta t^2/2)\) and absorb the inverse twist into \(Q\). The mixed part changes to \(B'(x,y)=B(x,y)+\beta\phi_I(x)\phi_J(y)/p\), with the interpretation in the field. This shifts every significant frequency to zero, since the Fourier magnitudes of \(\Delta_{t_h}G\) are those of \(\Delta_{t_h}F\) with frequency shifted by \(-\beta t_h\), and the same shift applies to the digit weights. For each surviving \(h\), the total absolute contribution of all nonzero frequencies to the inner derivative average is therefore at most \(\delta^2/4\).

In the **signed** Cauchy–Schwarz expansion of the squared correlation, retain only the zero scalar derivative frequency. With \(R_y(x)=e(Q'_I(x)+B'(x,y))\), the result is
\[
 \delta^2
 \le \delta^2/4+
 \mathbb E_{x,x',y} R_y(x)\overline{R_y(x')}\,
                \widehat{\Delta_{\phi_I(x-x')}G}(0)
 =\delta^2/4+
 \sum_a|\widehat G(a)|^2\,
          \mathbb E_y|\mathbb E_x R_y(x)e_p(a\phi_I x)|^2 .
\]
The zero flux above is the ordinary scalar autocorrelation by Fourier inversion; no sign is discarded in this term. The sum over \(a\) of the final expectations is \(\le D\), by Parseval and the retained \(I\)-hash bound. Consequently \(\|\widehat G\|_\infty\ge c_D\delta\), as claimed. The argument controls the original scalar coefficient even when the unexplained part of the mixed Hessian has large algebraic rank.

### An interval increment from a global quadratic coefficient

Suppose \(F=1_A-\alpha\) and \(|\mathbb E F(t)e_p(a t^2+b t)|\ge\kappa>0\). If \(0<\epsilon=c\kappa/\alpha\le1/10\) with a sufficiently small absolute \(c\), one obtains a modular progression of length at least \(c'\epsilon^{3/4}p^{1/8}\) on which the density of \(A\) is at least \(\alpha+c'\kappa\), whenever this lower bound on length is at least a sufficiently large absolute constant.

Choose \(v\ne0\) with a centered representative of \(a v^2\) of absolute value at most \(2\sqrt p+2\). The claim is immediate for \(a=0\) and for a nonzero \(a\) of the same quadratic character as \(1\) or \(-1\). In the remaining case \(-1\) is a square and \(a\) a nonsquare. Some positive integer at most \(2\sqrt p+2\) is a nonsquare: otherwise every nonzero field element would be a ratio of two squares, because Dirichlet approximation represents it as \(n/m\) with \(1\le m\le\lceil\sqrt p\rceil\) and \(0<|n|\le2\sqrt p+2\). Choose the small nonsquare representative and divide by \(a\) to obtain a square.

Order the field cyclically using step \(v\) and divide it into consecutive blocks of lengths between \(L_0\) and \(2L_0\), with \(L_0\asymp\epsilon^{1/2}p^{1/4}\) and a sufficiently small constant. Inside each block the quadratic phase is a constant times a linear phase up to angular error \(O(\epsilon)\), by expanding about its initial point and using the bound on \(av^2\). For each block choose \(1\le s\le R\) with its linear coefficient times \(s\) within \(1/R\) of an integer, where \(R\asymp\sqrt{L_0/\epsilon}\). Each \(s\)-residue chain in the block has length at least a small multiple of \(\epsilon R\). Partition it into subprogressions of length between \(n\) and \(2n\), with \(n\) a small integer multiple in scale of \(\epsilon R\). On each part the linear phase, and hence the original quadratic phase, varies by \(O(\epsilon)\). Replacing the phase by a representative per part and using \(\|F\|_1\le2\alpha\) leaves correlation at least \(\kappa/2\). As the deviations from global density sum to zero, at least one part has the claimed density increase. For an integer cap embedded in a prime group of order greater than twice the interval length, the indices of this selected modular progression give an ordinary integer cap at the smaller scale.


## A simultaneous Wiener approximation

Under the redundancy and mixing hypotheses of the arbitrary-Hessian result, at accuracy \(0<\varepsilon<1/10\) in place of \(\delta\), write
\[
 \mu_Q(t)=p\,\mathbb E[1_{\phi(X)=t}\,e(Q(X))].
\]
Either \(\|\mu_Q\|_1\le\varepsilon\), or there is a single \(b\in\mathbb F_p\) and a function \(V\) on the scalar group for which
\[
 \|\widehat V\|_1\le\sqrt D,\qquad
 \|\mu_Q-e_p(bt^2/2)V\|_1\le\varepsilon.                    \tag{5}
\]
Here norms on the group use uniform probability, while the Fourier \(\ell^1\) norm is a sum. The signs in (5) use \(\mathbb E F(\phi)e(Q)=\mathbb E_t F(t)\mu_Q(t)\). The constants governing required block sizes may depend on \(D\).

To see this, define the domain of digit slopes by \(W_\xi(h)\ge\theta\) alone, with \(\theta=\varepsilon^4/(16D)\). This enlarged domain has exactly the same uniqueness, symmetry, and high-order additive relations as before, since the norm estimate used only \(W\). Calibrate with the absolute-value-one test \(F_0=\overline{\mu_Q}/|\mu_Q|\) where \(\mu_Q\ne0\). When \(\|\mu_Q\|_1>\varepsilon\), its jointly significant pairs give the required dense subset and identify a vector \(w\), followed by a scalar \(\beta\) and exceptional axes \(E\). The coordinate-basis argument applies to the entire enlarged domain. Thus \(W_\xi(h)\ge\theta\) and \(h|_E=0\) force \(\xi=\beta\phi_I h\), without any condition on a subsequent test function.

For any \(F\), condition on each possible frozen digit pattern on \(E\) and apply the signed Cauchy–Schwarz computation to the twist \(G=F e_p(-\beta t^2/2)\). Translating the scalar input preserves the twisted Fourier sup norm, since the extra phase from the quadratic twist is linear. The nonzero-frequency error per difference is at most \(\sqrt{D\theta}\|F\|_\infty^2\) by Parseval and \(\sum_\xi W_\xi\le D\). The zero-frequency part is at most \(D\|\widehat G\|_\infty^2\). Taking square roots and averaging all frozen patterns proves, with \(b=-\beta\),
\[
 |\mathbb E F\,\mu_Q|
 \le\sqrt D\|\widehat{F e_p(bt^2/2)}\|_\infty
            +\varepsilon\|F\|_\infty .
\]
Finite-dimensional separation of convex balanced balls gives (5): the support function of the ball of functions with Fourier \(\ell^1\) norm at most \(\sqrt D\) is \(\sqrt D\|\widehat F\|_\infty\), and that of the \(L^1\) error ball is \(\varepsilon\|F\|_\infty\).

If \(\|\mu_Q\|_1\ge\kappa\) and \(D\varepsilon\le\kappa^2/2\), (5) also gives a scalar chirp with actual digit overlap
\[
 \max_\xi|\mathbb E e(Q(X))e_p(-b\phi(X)^2/2+\xi\phi(X))|
 \ \ge\ \kappa^2/(2\sqrt D).
\]
Indeed \(\|\mu_Q\|_\infty\le D\) and \(\|\mu_Q\|_2^2\ge\kappa^2\); pair (5) against \(\overline{\mu_Q}\). A different leading coefficient has overlap at most \(\sqrt{D/p}+\varepsilon\) by the ordinary quadratic Gauss bound applied to (5).

## Leading coefficients of cubic differences

Here is an application when the redundant chart is sufficiently large in a hierarchy of blocks. Write the axes as \(I,J\) and let \(Q(x,y)\) have degree at most three, allowing arbitrary real coefficients. Assume every application of (5) to a quadratic on \(J\) satisfies its stated mixing and signature conditions at accuracy \(\varepsilon\), where \(\kappa=\delta^2/8\) and \(D\varepsilon\le\kappa^2/8\). Choose a coordinate \(j\in J\) with \(g_j\ne0\), and a disjoint \(K\subset J\) with very large scalar signature separation, specified below. Suppose \(|\mathbb E F(\phi)e(Q)|\ge\delta\), \(\|F\|_\infty\le1\), and \(p>3\).

For \(x,x'\in[L]^I\), put \(h=x-x'\) and \(P_{x,x'}(y)=Q(x,y)-Q(x',y)\), omitting an arbitrary constant term. This is quadratic in \(y\); its mixed \(j,K\) coefficient vector \(T(h,e_j,\bullet)\) is linear in \(h\), independently of the base \(x'\). Let \(H\) contain every difference \(h\) admitting even one pair with \(\|\mu_{P_{x,x'}}\|_1\ge\kappa\). Assign the \(b_h\) from (5) for any such pair. The following calculation proves that the assignment is independent of the pair.

By the scalar-chirp overlap, after removing \(b_h\phi_J(y)^2/2+\xi\phi_J(y)\) from \(P_{x,x'}\), the residual digit phase has unweighted mean of absolute value \(\gg_D\kappa^2\). Freeze every axis except \(j,K\), retaining that bias. The resulting phase has the form \(U(z)+V(v)+z\,C_h(v)\), where \(z\) is the \(j\)-digit, \(v\) is the \(K\)-vector, and the slope vector of \(C_h\) is
\[
 t_h=T(h,e_j,\bullet)-b_h g_j (g_\ell/p)_{\ell\in K}.
\]
Cauchy–Schwarz over \(v\) gives, on a fraction \(\gg_D\kappa^4\) of some translated \(j\)-interval, differences \(s\) for which \(\rho_L(s t_h)\le C_D\sqrt{\log(2/\kappa)}\). This uses the product bound for the linear \(K\)-phase. If \(L\ge C_D\kappa^{-4}\), consecutive such integers yield \(1\le n_h\le C_D\kappa^{-4}\) and \(\rho_L(n_h t_h)\le 2C_D\sqrt{\log(2/\kappa)}\). Put \(m_*=\operatorname{lcm}(1,\ldots,\lceil C_D\kappa^{-4}\rceil)\), taking \(p>\lceil C_D\kappa^{-4}\rceil\).

For an integer relation \(\sum_i c_i h_i=0\), the \(T\) contributions cancel after scaling by \(m_*\). Therefore
\[
 \rho_L\left(m_* g_j\left(\sum_i c_i b_{h_i}\right)(g_\ell/p)_{\ell\in K}\right)
 \le 2 C_D m_*\left(\sum_i|c_i|\right)\sqrt{\log(2/\kappa)}.
\]
Whenever the right-hand side is below the least nonzero scalar signature on \(K\), the same relation holds for the \(b_{h_i}\) in the field. This includes two labels for the same \(h\), and uses \(g_j\ne0\) and \(p\nmid m_*\). Take the separation large enough for relations up to length \(20(1+|I|L)\lfloor4/\gamma\rfloor!\), with \(\gamma=c_D\delta^2\). Cauchy–Schwarz over \(y\) in the original correlation gives an anchored \(I\)-box with at least \(\gamma\) fraction of differences whose joint scalar-derivative and digit-phase correlation is \(\ge2\kappa\). The coordinate-basis argument now gives \(b_h=w\cdot h\) on all of \(H\). Symmetry follows by conjugating the difference phase.

For the dense jointly correlating differences, (5) gives an actual scalar quadratic coefficient \(\gg_D\kappa\) of \(\Delta_{\phi_I h}F\) with prescribed leading coefficient \(-b_h/2\), allowing an arbitrary linear term. For each fixed scalar argument, there are \(O_D(\kappa^{-2})\) possible leading coefficients when \(p\gg_D\kappa^{-4}\). Indeed, pick one large-overlap unit chirp per leading coefficient. Distinct such chirps have mutual inner-product magnitude \(p^{-1/2}\). The Gram matrix bound for any \(m\) of them gives \(m(c_D\kappa)^2\le1+(m-1)p^{-1/2}\). Applying the dual collision calculation from (4) to \((\phi_I h,w\cdot h)\), with its required \(I\)-separation and sufficient \(L\), yields \(w_i=\theta g_i\) outside \(O_D(\log(2/\delta))\) exceptional coordinates for a single \(\theta\in\mathbb F_p\).

Freeze those coordinates in the original correlation. Set \(G(t)=F(t)e_p(\theta t^3/6)\) and absorb the inverse twist into the digit phase. Every surviving difference satisfies either \(\|\mu_{P_{x,x'}}\|_1<\kappa\), or its quadratic leading coefficient on \(J\) is \(b_h=\theta\phi_Ih\). A scalar cubic twist subtracts precisely this coefficient from the digit difference; the lower-order terms contribute only a scalar linear phase and constant. Thus, for each large daughter, (5) after twisting bounds the resulting derivative correlation by \(\sqrt D\|\widehat{\Delta_{\phi_Ih}G}\|_\infty+\varepsilon\). For the small daughters use \(\kappa\). Translations from frozen digits preserve the \(U^3\) norm of the final twist, because their remaining discrepancy is a scalar quadratic phase. Cauchy–Schwarz in the original expression now gives
\[
 \delta^2\le \kappa+\varepsilon+
 \sqrt D\,\mathbb E_{x,x'}\|\widehat{\Delta_{\phi_I(x-x')}G}\|_\infty .
\]
The surviving \(I\)-hash has point masses at most \(D/p\), so its difference distribution does too. Passing to field-uniform \(t\), and using \(\|G\|_{U^3}^8=\mathbb E_t\sum_\xi|\widehat{\Delta_tG}(\xi)|^4\), proves
\[
 \max_{\theta\in\mathbb F_p}\|F(t)e_p(\theta t^3/6)\|_{U^3}\gg_D\delta .
\]
The hypothesis is correlation with a classical cubic polynomial on a sufficiently redundant digit chart. The bound does not furnish such a witness for an arbitrary set without a progression.


## Polynomial dimension by conditioning on residue classes

The factorial separation used above can be replaced throughout by axis budgets polynomial in the reciprocal correlation and linear in \(\log p\). This refinement uses translated subprogressions of the input digits. It requires the scalar mixing hypotheses also on the resulting subprogressions. Independent random scalar generators supply the stronger hypotheses simultaneously.

For the quadratic argument, choose the two points of the dense anchor fiber for each \(i\) as above. Put \(m_i e_i=h_i^+-h_i^-\), \(m_i\le C_D\varepsilon^{-2}\), and \(q_i=\xi_{h_i^+}-\xi_{h_i^-}\). The kernel certificates and triangle inequality give
\[
 \rho_L(B(m_i e_i,\bullet)+q_i u_J)\le 2R,\qquad R=C_D\sqrt{\log(2/\varepsilon)} .
\]
Partition each \(I\)-interval by residue modulo its own \(m_i\). On every resulting product chip write \(x_i=a_i+m_i z_i\), with independent uniform integer \(z_i\) in intervals of lengths at most \(M_0\). The daughter difference has \(h_i=m_i v_i,\ v_i=z_i-z'_i\). All \(v_i\) have mean zero and second moment at most \(M_0^2\). For any circle vectors \(v^{(i)}\) with \(\rho_L(v^{(i)})\le R_0\),
\[
 \mathbb E\rho_L\!\left(\sum_i v_i v^{(i)}\right)^2
 \le (1+M_0^2)|I|R_0^2 .                                  \tag{6}
\]
Indeed the union of coordinates where some \(L\|v^{(i)}_j\|>1\) has at most \(|I|R_0^2\) elements. On the remaining coordinates lift each component to its centered real representative, bound the squared circle distance by the squared real sum, and use the vanishing cross terms. This works just as well after any subset of the \(z_i\) is frozen.

Consequently outside \(\eta\) probability of pairs, their combined row error is \(\le 2R\sqrt{(1+M_0^2)|I|/\eta}\). If the least nonzero scalar signature on \(J\) exceeds that plus \(R\), every large daughter weight at such a pair has exactly the label \(\sum_i q_i v_i\). The original calibrating correlation is retained on at least one chip; repeat its Cauchy–Schwarz on this chip with \(\eta\ll_D\varepsilon^2\). A positive fraction of ordered pairs both have the correct label and satisfy the joint derivative-spectrum threshold, hence so does an anchored translated chip. The dual collision and Cauchy–Davenport argument now applies with row labels \(q_i\) and scalar generators \(m_i g_i\) on the chip. It gives \(q_i=\beta m_i g_i\) off \(O_D(\log(2/\varepsilon))\) axes. These identities depend only on the original row data, so apply on every chip. In the functional estimate, condition on an arbitrary chip and exceptional digit pattern. Good pairs contribute as in (5); the bad-pair contribution to the squared correlation is at most \(\eta\|F\|_\infty^2\). Reducing \(\eta,\theta\) by absolute constants gives the same Wiener approximation with error \(\varepsilon\).

For cubic daughters let \(N_0=\lceil C_D\kappa^{-4}\rceil\), and keep the individual \(n_h\le N_0\) certificates from the preceding proof. Two labels for a single \(h\) agree when the \(K\) separation exceeds \(2N_0^2R\), by multiplying their two certificates crosswise. Use dense anchor pairs \(h_i^+-h_i^-=\ell_i e_i\), \(\ell_i\ll_D 1/\kappa\), and put
\[
 m_i=\ell_i n_{h_i^+} n_{h_i^-},\qquad
 q_i=n_{h_i^+}n_{h_i^-}(b_{h_i^+}-b_{h_i^-}).
\]
Then \(\rho_L(T(m_i e_i,e_j,\bullet)-q_i g_j u_K)\le2N_0R\). On a chip modulo the \(m_i\), apply (6). Multiplying the resulting combined error by the individual \(n_h\) costs at most another \(N_0\). For all but \(\eta\) probability of pairs with significant daughters this identifies \(b_h=\sum_i q_i v_i\), whenever
\[
 \operatorname{sep}_K> R+2N_0^2 R\sqrt{(1+M_0^2)|I|/\eta}.
\]
The dual argument on a good calibrating chip, followed by averaging or freezing as appropriate, finishes as above. Changes on the exceptional \(\eta\) fraction in the final squared correlation cost at most \(\eta\). Thus the linear-amplitude lower bound for the twisted \(U^3\) norm still holds.

For clarity about simultaneous mixing, let \(1\le m_i\le B<p\) be permitted, with no independence required between these choices and the random \(g_i\). For a fixed nonzero scalar frequency \(a\), the probability over a uniform \(g_i\) that \(\|a m g_i/p\|\le 2/L_0\) for some \(1\le m\le B\) is at most \(B(4/L_0+1/p)\). Take \(L_0,p\gg B\). With \(n\gg\log p\) independent axes in a designated mixed block, a union bound and Chernoff ensure on at least half the axes of that block that every allowed \(m\) works, simultaneously for all \(a\ne0\). Each such axis of side length \(\ge L_0\) contributes at most \(1/8\) in the absolute Fourier transform by the geometric-sum bound, and at least one to the squared separation. Deleting \(O_D(\log(2/\varepsilon))\) axes still leaves \(n/3\) of them if \(n\) is large enough. Fourier inversion gives a bounded point-mass ratio on every chip, and the minimal signature is \(\gg\sqrt n\).

One may take \(L\) a polynomial in \(1/\delta\) large enough that the shortest chipped side exceeds \(L_0\) and all earlier dual concentration thresholds. If the given parent is longer, partition each axis first into intervals with lengths between \(L\) and \(2L\); use a favorable translated product for an individual-correlation assertion, and apply the functional lemma to a polynomial on each given short chart. Taking \(|I|\ge \delta^{-O_D(1)}(1+\log p)\), and each successive required larger block at a polynomial-in-\(1/\delta\) multiple of its predecessor, then suffices by (6). There are only a fixed number of nested blocks for quadratic or cubic phases. This yields total dimension \(\delta^{-O_D(1)}(1+\log p)\) and requires \(p\ge C_D\delta^{-C_D}\). A simultaneous single coefficient across arbitrary long-parent chips would additionally require gluing the separate chip calibrations.


## A carry example and a lower bound on the required dimension

Let \(\bar t\in[0,p)\) denote the standard representative and take \(F_p(t)=e(\sqrt2\,\bar t^2/p)\). Then
\[
 \|F_p\|_{U^3}\gg 1,\qquad
 \max_{a,b\in\mathbb F_p}|\mathbb E_t F_p(t)e_p(-a t^2-bt)|\ll p^{-1/6}.
\]
This gives an explicit finite-window instance of the distinction between local and global quadratic phases in [Green and Tao, Example 2.4](https://arxiv.org/abs/math/0503014).

For the first estimate take a triangular weight \(W\) supported in an interval of length less than \(p/3\), bounded below on a concentric interval of length \(\gg p\), with Fourier \(\ell^1\) norm one. A normalized autocorrelation of an interval of length \(\lfloor p/8\rfloor\), translated to the desired center, does this. On any field cube whose eight vertices lie in the support, the integer representatives have zero additive relation on each square face, provided the support is chosen away from the representative seam. Each face relation is a multiple of \(p\) of absolute value below \(p\). The integer representatives on the cube are therefore affine in its three binary parameters, and the third derivative of their square vanishes. All terms in the \(U^3\) moment of \(WF_p\) are nonnegative and a positive fraction are bounded below. Fourier expansion of \(W\), the norm triangle inequality, and invariance under linear phases imply \(\|WF_p\|_{U^3}\le\|F_p\|_{U^3}\).

For the global coefficient estimate put \(\beta=(\sqrt2-a)/p\), with integer \(a\). If the coefficient has absolute value \(\tau\), squaring the integer interval sum and grouping by differences gives at least \(c\tau^2p\) distinct integers \(h\in[-p,p]\) with \(\|2h\beta\|\le C/(\tau^2p)\). Here one uses the geometric bound \(\min(p,1/(2\|2h\beta\|))\) for the sum over the intersection of two intervals. The corresponding lattice points \((h,2h\beta-n)\), with \(n\) nearest to \(2h\beta\), belong to a symmetric rectangle of area \(O(\tau^{-2})\) in a determinant-one lattice. If they are noncollinear, triangulation of their convex hull using all the points gives at least \(c\tau^2p-2\) nondegenerate triangles of area at least \(1/2\). Therefore if \(\tau^4p\) exceeds a fixed constant, all points lie on a single line through zero. Its primitive lattice generator has the form \((q,2q\beta-n_0)\), where
\[
 1\le q\ll\tau^{-2},\qquad |2q\beta-n_0|\ll\tau^{-4}/p^2 ;
\]
these bounds follow by fitting \(\gg\tau^2p\) distinct multiples in the rectangle. It follows that \(\|2q\sqrt2\|\ll\tau^{-4}/p\). Since \(\|2q\sqrt2\|\gg1/q\), this implies \(\tau^6p\ll1\). The remaining case \(\tau^4p\ll1\) suffices too.

For every \(d\)-axis hash grid of side \(L\) with scalar point masses at most \(D/p\), a real quadratic digit polynomial nevertheless satisfies
\[
 \max_{Q:\,\deg Q\le2}|\mathbb E_X F_p(\phi(X))e(Q(X))|
 \ \gg_D\ (L\sqrt d)^{-1}                                     \tag{7}
\]
for \(p\) sufficiently large relative to \(D\). Take centered integer representatives \(\tilde g_i\), and put \(R=\sum_i\tilde g_i X_i\), so \(\operatorname{Var}(R)\le C L^2p^2d\). A Chebyshev window of length \(O(Lp\sqrt d)\) has probability at least \(7/8\). Bounded scalar point masses give probability at least \(7/8\) that the residue of \(R\) is at distance at least \(c_Dp\) from both ends of \([0,p)\). On a positive fraction both events occur. Pigeonhole among the \(O(1+L\sqrt d)\) possible carries to select a \(k\) with at least \(c/(L\sqrt d)\) mass away from the ends of \([kp,(k+1)p)\).

A triangular weight \(w(R)\) supported in this single carry interval and \(\gg_D1\) away from its ends has Fourier \(\ell^1\) norm one on a cyclic group large enough to contain the entire range of \(R\) and this carry interval without overlap under periodization. For odd \(p\), center the normalized autocorrelation of \([0,(p+1)/2)\cap\mathbb Z\) on the middle integer of the cell. On the support one has
\[
 F_p(\phi(X))\,e(-\sqrt2(R-kp)^2/p)=1 .
\]
Its weighted correlation is thus \(\ge c_D/(L\sqrt d)\). Expanding \(w\) into linear phases of \(R\) preserves this lower bound for at least one individual term, proving (7). This example forces any transfer which preserves the correlation up to a constant factor to account for \(d\) on the order of \((L\delta)^{-2}\) before it can apply uniformly at amplitude \(\delta\), for \(p^{-1/6}\ll\delta\). The single unresolved integer carry already witnesses the loss.

