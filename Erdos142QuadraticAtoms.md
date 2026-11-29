# Progression-free density on quadratic level sets

Write \(r_k(M)\) for the largest size of a subset of \([0,M)\cap\mathbb Z\) without a nonconstant \(k\)-term arithmetic progression. Let \(q\) be prime. Identify each \(x\in\mathbb F_q^D\) with the integer \(\sum_{i=0}^{D-1}q^i[x_i]_q\), where each representative belongs to \([0,q)\). For arbitrary quadratic polynomials \(P_1,\ldots,P_r\) take a common level set \(X\). If \(A\) is an integer \(k\)-progression-free set, \(K,M\ge1\), and

\[
 d_0=4(r+1)^2,\qquad D\ge d_0,\qquad q\ge (2d_0MK)^{3(r+1)},
\]

then

\[
 |A\cap X|\le (1+1/K)\frac{r_k(M)}M|X|.
\]

The threshold holds uniformly over all coefficients, levels and atom sizes. With \(K=1\) and \(k=3\), the formal sixth-root interval estimate gives

\[
 |A\cap X|\le 8|X|\exp\!\left(1-10^{-172}
 \left[\frac{\log M}{1+\log\log M}\right]^{1/6}\right)
\]

for \(M\) sufficiently large. This estimates the relative progression-free density on each atom using an independently bounded interval maximum. [Integer transfer](Erdos142QuadraticAtomResult.lean) · [Interval estimate](Erdos142KMResultSix.lean)

## Partition and integer lines

Write \(P_i(x)=B_i(x,x)+L_i(x)\), absorbing constants into the level values. Choose a maximal common isotropic subspace \(W\), on which every \(B_i(x,x)\) vanishes, and put \(w=\dim W\). Choose any linear complement of \(W\). In this complement impose the \(rw\) linear conditions \(B_i(x,u)+B_i(u,x)=0\) as \(u\) runs over a basis of \(W\). The kernel has dimension at least \(D-(r+1)w\). If that dimension exceeds \(2r\), Chevalley–Warning applied to the \(r\) homogeneous quadratics on the kernel gives a common nonzero zero. Its span extends \(W\), a contradiction. Thus \(D\le(r+1)w+2r\). This argument also works in characteristic two. [Isotropic subspace proof](Erdos142QuadraticAtoms.lean)

On a coset \(x+W\) the quadratic constraints become affine-linear in the variable from \(W\). Each nonempty intersection with \(X\) is therefore a whole affine flat of dimension at least \(w-r\). These flats partition \(X\). For a flat \(S\) with direction space \(U\) of dimension \(t\), the quotient has \(q^{D-t}\) cosets. If \((H+1)^D>q^{D-t}\) and \(H<q\), two vectors in \(\{0,\ldots,H\}^D\) lie in the same coset. Their difference gives a nonzero integer vector \(v\) of sup norm at most \(H\) with reduction in \(U\).

Use the integer lines in \([0,q)^D\) parallel to \(v\) to partition the canonical representatives of \(S\) into segments. A segment starts at \(y\in S\) only if \(y-v\) leaves the cube. For each \(i\) with \(v_i\ne0\), the \(i\)-th coordinate is uniform on \(S\) since its projection on \(U\) is onto. Consequently there are at most \(DH|S|/q\) segments. A segment of length \(n\) meets \(A\) in at most \(\lceil n/M\rceil r_k(M)\) points. Summing gives a factor \(1+MDH/q\). The Lean proof counts starts of length-\(M\) windows on complete modular lines, allowing both boundary strips, and gives \(1+2MDH/q\). Summing over the flats proves the bound for \(X\). For the displayed threshold one can take \(t_0=\lfloor D/[2(r+1)]\rfloor\) and \(H=\lfloor q/(2DMK)\rfloor\). These choices ensure \(t_0\le w-r\), \(D\le 3(r+1)t_0\), and \((H+1)^D>q^{D-t_0}\). [Flat counting](Erdos142DigitLines.lean) · [Dimension and height bounds](Erdos142QuadraticAtoms.lean)

The dependence on the ambient dimension can be removed by freezing the high digits. Set \(d_0=4(r+1)^2\) and fix all digits of index \(d_0\) and higher. The integer readout on the remaining digits differs from its original value by a constant. Restricting a quadratic equation leaves a quadratic equation in \(d_0\) variables, including the new linear and constant terms. Apply the bound with \(D=d_0\) to every lower-digit cube, translate the progression-free set by the corresponding integer offset, and sum over the disjoint cubes. This yields the alphabet threshold in the opening statement. [Digit slicing proof](Erdos142QuadraticSlices.lean)

## Uniform bound as the integer interval grows

Fix the number of equations \(r\) and progression length \(k\ge3\). For any \(\varepsilon>0\) there is one threshold \(N_0(r,k,\varepsilon)\) such that every integer progression-free set occupies at most an \(\varepsilon\) fraction of each nonempty fiber whenever \(D\ge4(r+1)^2\) and \(q^D\ge N_0\). Both \(q\) and \(D\) may vary. The theorem supplies the threshold using the Ackermann bound for Szemerédi's theorem. [Uniform theorem](Erdos142QuadraticUniform.lean)

For the small-base case, take any family of polynomials with sum of degrees less than \(b\), and a common zero \(x\) in \(\mathbb F_q^D\). Draw a uniform linear map \(g:\mathbb F_q^b\to\mathbb F_q^D\). Its pullback along \(z\mapsto x+g(z)\) has a zero at the origin. Chevalley–Warning gives at least \(q-1\) additional roots. For each nonzero \(z\), the point \(x+g(z)\) is uniform. Thus the original zero set \(X\) satisfies

\[
  (q^b-1)|X|\ge (q-1)q^D .
\]

For quadratics use \(b=2r+1\). First choose \(M\) making \(2r_k(M)/M<\varepsilon\). All bases above the sliced threshold obey the claim directly. For every smaller base the mass estimate bounds \(q^D/|X|\) by a common constant, so the unrestricted interval theorem suffices at large \(q^D\). [Polynomial zero count](Erdos142PolynomialFiberMass.lean) · [Two cases](Erdos142QuadraticUniform.lean)

For three terms put \(N=q^D\). There is \(C_r\ge1\), uniform in the coefficients, the prime base and the dimension, for which the verified estimate takes the form

\[
 \frac{|A\cap X|}{|X|}\le 8\exp\!\left(1-
  \left[\frac{\log N}{C_r(1+\log\log N)^7}\right]^{1/36}\right).
\]

To see how the powers arise, let \(u\ge1\) be the reciprocal of the occupied fraction and put \(h=1+\log(8u)\). The sixth-root interval theorem bounds the logarithm of a length admitting relative density \(1/(2u)\) by \(O(h^6(1+\log h))\). Choose the test length just above that limit. The sliced estimate then forces \(\log q\ll_r h^6(1+\log h)\). Applying the interval theorem to the original digit set, whose ambient density is at least \(1/(u q^{2r+1})\), gives \(\log N\ll_r h^{36}(1+\log h)^7\). The Lean proof retains a numerical logarithmic threshold before combining its factors. [Quantitative relative bound](Erdos142QuadraticRate.lean)

For arbitrary polynomial equations there is also a progression starting at a specified solution under a total-degree condition. Write \(s\) for the sum of their degrees. If \(J\ge1\), \(2JH<q\) and \(J(q-1)s<HD\), every solution is the initial term of a signed, ordinary integer progression of \(J+1\) solutions. In each digit, choose the sign pointing into a range with room for \(JH\) steps. An iterated finite difference of order \(H\) in each coordinate annihilates every polynomial of total degree less than \(HD\). Applying it to the product of the level-set indicator along the proposed progression gives a second nonzero evaluation in the box of step vectors. [Grid lemma](Erdos142GridDegree.lean) · [Progression through a prescribed root](Erdos142PolynomialStars.lean)

## Exact fibers of higher-degree digit polynomials

For \(r\) polynomials of total degree at most \(s\) over \(\mathbb F_q\), define

\[
 C_0=t,\qquad C_{j+1}=C_j+r(j+1)(C_j+1)^{j+1}.
\]

If \(D\ge C_s\), there is a partition of the entire digit space into affine flats of dimension at least \(t\), on each of which all the polynomials are constant. The field may have arbitrary prime characteristic. [Finite-field partition](Erdos142PolynomialFlats.lean) · [Ordinary multivariate polynomials](Erdos142PolynomialAtoms.lean)

To see this, first represent a degree-\(j\) polynomial as \(T((x,1),\ldots,(x,1))\), where \(T\) is \(j\)-linear. This follows by writing each monomial as a product of \(j\) linear forms on the augmented space, padding with the last coordinate. Symmetry of \(T\) is unnecessary. Build a jointly isotropic \(m\)-dimensional subspace for the top tensors by extending a basis one vector at a time. When the basis contains \(u\) vectors, use a complement of its span for the candidate vector \(v\). The required tensor entries are indexed by the \(r(u+1)^j\) ordered tuples of basis vectors and the fresh vector. They give polynomials in the coordinates of \(v\), each of degree at most \(j\), all zero at \(v=0\). Chevalley–Warning supplies a nonzero solution if the complement dimension exceeds \(rj(u+1)^j\). Multilinearity then gives vanishing on all tuples in the enlarged span. On each coset of the resulting subspace, every polynomial has degree at most \(j-1\). In its expansion a term with a fixed slot is represented by currying the tensor in that slot, and the term with all slots varying vanishes by isotropy. Induction on \(j\) now partitions every coset.

Take \(t=1\) and \(d=C_s\). Freezing all but the lowest \(d\) digits, applying this partition and counting along short integer digit directions gives, for any exact simultaneous level \(X\),

\[
 D\ge d,\quad q\ge(2dMK)^d
 \quad\Longrightarrow\quad
 KM|A\cap X|\le (K+1)r_k(M)|X|.
\]

This holds for every integer \(k\)-progression-free set \(A\), every \(s\ge0\) and every \(K,M\ge1\). The proved quadratic-specific threshold above gives a sharper alphabet dependence for degree two. [Relative integer bound](Erdos142PolynomialAtoms.lean)

## The sharp dimension threshold for a single quadratic

For a single quadratic equation, relative progression-free density tends uniformly to zero when \(D\ge4\). For instance, if \(q\ge(8M)^4\), the verified upper bound is

\[
 M|A\cap X|\le 8 r_k(M)|X|.
\]

Write \(f(x)=B(x,x)+L(x)\). For \(x\in X\) let \(S_x\) be the union of the affine lines through \(x\) lying entirely in \(X\). Each \(x\) lies on such a line. Its direction solves the linear tangent equation at \(x\) and the homogeneous quadratic equation. The linear kernel has dimension at least three, so Chevalley–Warning gives a nonzero common solution. If \(x,y\in X\) and \(v=y-x\) has \(B(v,v)\ne0\), the affine involution

\[
 z\longmapsto z-\frac{B(z,v)+B(v,z)+L(v)}{B(v,v)}v
\]

preserves \(f\), interchanges \(x,y\) and preserves lines. Hence \(|S_x|=|S_y|\). If those sizes differ, \(B(v,v)=0\) and the line through \(x,y\) lies in \(X\). If some two pencils have different sizes, their union therefore covers \(X\). If all sizes agree, summing the pencil estimates counts each point the same number of times because \(y\in S_x\) is symmetric in \(x,y\). Within one pencil the lines meet only at its center, and the correction for counting that point repeatedly is at most \(q/(q-1)\). Each line admits a short digit direction as in the full partition argument. Finally freeze all but four digits, and handle bounded alphabets by the polynomial mass bound. [Two-pencil proof and uniform theorem](Erdos142QuadraticPencils.lean)

For an arbitrarily small prescribed relative loss, the stronger checked estimate is

\[
 q\ge(16MK)^4,\quad D\ge4\quad\Longrightarrow\quad KM|A\cap X|\le (K+1)r_k(M)|X|.
\]

In odd characteristic there is either one pencil covering \(X\), or every pencil has the same size. If the quadratic has a stationary center \(o\), it has the form \(f(o)+Q(z-o)\). On the central level the pencil at \(o\) covers the level. On every other level, inversion about \(o\) preserves the level and \(Q(y-x)+Q(y-(2o-x))=4(c-f(o))\ne0\). Thus a reflection connects either \(x\) or its inverse to \(y\), giving equal pencil sizes. If there is no stationary center, the linear term \(L\) is nonzero on some vector \(v\) in the radical of the polar form. Along \(v\) the value changes by the constant slope \(L(v)\). For \(x,y\in X\), take \(w=x+y\), start from the affine inversion \(z\mapsto w-z\), and correct it by \((f(z)-f(w-z))v/L(v)\). The correction is affine-linear in \(z\). The resulting affine involution preserves \(f\) and interchanges \(x,y\). This removes the factor two for the two-pencil cover. [Sharp prescribed-error theorem](Erdos142QuadraticPencils.lean)

The cutoff \(D=4\) is sharp. For each odd prime choose a nonsquare \(\nu\). In the three-digit graph \(z=x^2-\nu y^2\), retain only \(0\le[x]_q,[y]_q\le(q-1)/2\). The two input digits have no midpoint carry; in any cyclic three-term progression the output digit would force \((\Delta x)^2=\nu(\Delta y)^2\), implying \(\Delta x=\Delta y=0\). For \(r\) independent consecutive blocks this gives an integer progression-free subset of relative density at least \(4^{-r}\) in a genuine \(q^{2r}\)-point quadratic fiber of dimension \(3r\). There is also a full-fiber obstruction in dimension \(2r\). When \(q\equiv5\pmod 8\), a midpoint in the two-digit graph \(y=x^2\) would satisfy \(2(\Delta x)^2\in\{-1,0,1\}\) modulo \(q\). Neither \(2\) nor \(-2\) is a square, so the whole graph is a cap even modulo \(q^2\). Independent graph blocks retain this cyclic property in dimension \(2r\). [Cyclic obstructions and cardinalities](Erdos142QuadraticObstructions.lean)

## The sharp dimension for polynomial levels and long progressions

The following ordinary proof gives a smaller qualitative cutoff than the formal flat-partition theorem. Fix degrees \(d_1,\ldots,d_r\), put \(b=\sum_i d_i(d_i+1)/2\), and read \(\mathbb F_q^D\) as the integers in \([0,q^D)\) by base-\(q\) digits, with \(q\) prime. If \(D>b\), the largest relative density of an integer \(k\)-progression-free set in a nonempty common level tends to zero uniformly as \(q^D\to\infty\), for each fixed \(k\ge3\). For \(k>\max_i d_i\) there are common levels in dimension \(b\) with progression-free subsets of positive relative density for arbitrarily large primes.

First fix an ambient dimension \(d\) and let \(q\to\infty\). Every affine \(\mathbb F_q\)-line contains \(o(q)\) points of an integer \(k\)-progression-free set, uniformly in the line and the set. Indeed, the line direction admits a nonzero multiple with signed digit coordinates of absolute value \(H=O_d(q^{1-1/d})\). The digit-line inequality bounds the occupied fraction by \((1+2dMH/q)r_k(M)/M\). Set \(M=\lfloor q^{1/(2d)}\rfloor\) and use Szemerédi's theorem. [Checked digit-line inequality](Erdos142DigitLines.lean) · [Checked short direction lemma](Erdos142QuadraticAtoms.lean)

We use the following incidence assertion for fixed ambient dimension and bounded numbers and degrees of defining equations. Let every rational point of a nonempty closed algebraic set \(X_q\) belong to an affine rational line contained in \(X_q\). There is a constant depending only on the ambient dimension and equation complexity such that every subset \(A_q\subseteq X_q(\mathbb F_q)\) satisfies

\[
 \frac{|A_q|}{|X_q(\mathbb F_q)|}\le C\max_{\ell\subseteq X_q}\frac{|A_q\cap\ell(\mathbb F_q)|}{q}.
\]

Here a rational line means one defined over \(\mathbb F_q\), and the maximum is over such lines.

To prove it, suppose the ratio of the two densities tends to infinity. The maximum line density is at least \(1/q\) whenever \(A_q\) is nonempty, whence \(q\to\infty\) and \(|A_q|\gg |X_q|/q\) with the implied ratio tending to infinity. Take a nonprincipal ultraproduct of the finite fields, obtaining a characteristic-zero field \(F\). The host equations give a finite-type affine variety \(X/F\) after reduction. Cover \(X(F)\) by a finite disjoint union of the rational points of smooth geometrically irreducible locally closed \(F\)-varieties. One obtains the cover by taking geometric irreducible components, removing their pairwise intersections and singular loci, and repeating on the discarded lower-dimensional set. A rational point on a component that is not defined over \(F\) also lies on a distinct Galois conjugate and so is included at a later stage. Combine strata with the same closure by retaining one dense open stratum and stratifying its complement. The same construction applies to quasi-projective parameter spaces.

All varieties, opens and morphisms subsequently chosen have finite presentations over \(F\). Transfer their coefficients along the ultraproduct. Rational-point covers are first-order. Geometric integrality, dimension and smoothness of these fixed finite presentations spread out after localizing their finitely generated coefficient ring. In detail, take this ring as a subring of \(F\); any finite list of its relations and nonvanishing requirements holds at almost every field of the sequence. Smoothness of each incidence map on its stated open spreads out over the whole inverse image by finite presentation and constructibility of the image of the nonsmooth locus. This only transfers properties of the algebraic families. The arbitrary sets \(A_q\) enter the subsequent finite counts directly.

By uniform Lang–Weil, the largest dimension \(e\) among the host strata gives \(|X_q|\asymp q^e\) along the ultrafilter. The lower-dimensional strata contain only \(O(q^{e-1})=o(|A_q|)\) selected points. A fixed stratum \(V\) of dimension \(e\) contains \(\gg |A_q|\) selected points. Discard the intersections of \(V\) with the closures of the other strata, losing \(O(q^{e-1})\) points. Every rational line through a remaining point that is contained in \(X_q\) is contained in \(\overline V\). Its rational points belong to the finite union of the stratum closures. Unless the entire line lies in one of those closures, each gives only boundedly many intersections by restriction of its defining equations to the line. At the selected point the only possible closure is \(\overline V\). [Ghorpade and Lachaud, uniform Lang–Weil estimates](https://arxiv.org/abs/0808.2169)

Parameterize affine lines in \(\overline V\) by the line Grassmannian of its projective closure, omitting lines at infinity. Stratify the rational points of this parameter space into finitely many smooth geometrically irreducible pieces \(Z_j\) as above. For each piece the incidence of its lines and their points is an open in a projective-line bundle. Restrict the point of incidence to \(V\); each nonempty source \(I_j\) is smooth and geometrically irreducible of dimension \(\dim Z_j+1\). Remove the closures of the images of nondominant maps \(I_j\to V\). By generic smoothness in characteristic zero, also shrink \(V\) so that each remaining map is smooth of relative dimension \(t_j=\dim Z_j+1-e\) on its whole inverse image. These deletions cost only \(O(q^{e-1})\) selected points. [Vakil, generic smoothness in the target, Theorem 3.3](https://virtualmath1.stanford.edu/~vakil/0506-216/216class5152.pdf#page=8)

Every remaining selected rational point has a rational line from some \(Z_j\). In the corresponding smooth fiber, a rational point lies on a unique geometric irreducible component: the geometric local ring at the point is regular, hence a domain. Frobenius fixes the point and thus fixes this component. The component is defined over \(\mathbb F_q\), has dimension \(t_j\) and has bounded complexity uniformly for all the fibers in question. Lang–Weil therefore gives \(\gg q^{t_j}\) rational lines in this family through the point, including the case \(t_j=0\). By finite pigeonhole one fixed piece accounts for \(\gg |A_q|\) selected points. Count incidences with its lines to obtain \(\gg |A_q|q^{t_j}\) incidences among only \(O(q^{e+t_j-1})\) lines. Some line contains \(\gg q|A_q|/|X_q|\) selected points, contradicting the assumed divergence of the density ratio.

For the stated polynomial levels, expand \(P_i(x+tv)-P_i(x)\) in \(t\). Its coefficient of order \(j\) is homogeneous of degree \(j\) in \(v\); the total degree cost of all nonconstant coefficients is at most \(b\). Chevalley–Warning gives a common nonzero zero when \(d>b\), since the zero vector is already a solution. This provides a rational line through every point. In fixed dimension, the incidence inequality gives relative density at most \(C r_k(M)/M\) for \(M=\lfloor q^{1/(2d)}\rfloor\). For varying ambient dimension fix the high digits and apply the argument in the lowest \(b+1\) digits. Restrictions preserve the degree bounds, and the integer readout changes by a translation. Summing the slice inequalities gives uniformity in \(D\) when \(q\to\infty\). For bounded \(q\) a nonempty fiber has density bounded below in terms of \(q\) and \(\sum_i d_i\) by the polynomial fiber-mass bound, so the ordinary Szemerédi theorem applies as \(q^D\to\infty\). [Checked fiber-mass bound](Erdos142PolynomialFiberMass.lean)

For sharpness assume positive degrees, take \(q>\max_i d_i\), and use \(d_i(d_i+1)/2\) digits per equation. In block \(i\) group these into variables \(z_j\in\mathbb F_{q^j}\) using a fixed basis for each \(1\le j\le d_i\), and set

\[
 P_i=\sum_{j=1}^{d_i}N_{\mathbb F_{q^j}/\mathbb F_q}(z_j).
\]

Each norm is a homogeneous degree-\(j\) polynomial over \(\mathbb F_q\), by its multiplication-matrix determinant, and vanishes only at zero. No common level in a block contains a nonconstant rational line. Take the largest \(j\) with nonzero direction in its \(z_j\) block. The coefficient of \(t^j\) after restricting to that line is the nonzero norm of its direction. Since the \(j=1\) norm is the identity, each level is a graph over all remaining digits. Place this graph output last in its block and retain only input digits from \([0,(q-1)/2]\). The joint fiber has \(q^{b-r}\) members and the retained part has at least \(2^{-(b-r)}\) of them.

In any ordinary integer progression of length \(k>\max_i d_i\) in the retained graph, the midpoint identities on the input digits of the first block hold with zero carry because sums of two retained digits are strictly below \(q\). The output digit therefore satisfies each midpoint identity modulo \(q\). The block coordinates form a finite-field progression, which has at least \(d_i+1\) distinct parameter values when its direction is nonzero. The level polynomial then vanishes identically along the line after subtracting its prescribed value, an impossibility. The whole block is constant, so its output also generates zero carry. Induction through all blocks proves that the ordinary progression was constant. The quadratic specialization of this obstruction is already formalized. [Verified quadratic obstruction](Erdos142QuadraticObstructions.lean)

## Buffered real polynomial phases on an interval

Here is a separate covering argument for real phases, given as an ordinary mathematical proof. Fix \(s\ge1\), real polynomials \(P_1,\ldots,P_r\) of degree at most \(s\), and \(0<\rho\le1\). Let \(X^-\) and \(X^+\) be subsets of \([0,N)\) such that \(x\in X^-\) and \(\max_i\|P_i(y)-P_i(x)\|_{\mathbb R/\mathbb Z}\le\rho\) together imply \(y\in X^+\). For all \(K,M\ge1\), a constant \(C_s\) depending only on \(s\) suffices in

\[
 \log N\ge C_s(r+1)^{2s-1}\log\!\big(C_s(r+1)KM/\rho\big)
 \quad\Longrightarrow\quad
 |A\cap X^-|\le (1+1/K)\frac{r_k(M)}M |X^+|.
\]

We build a random cover by ordinary \(M\)-term progressions so that every phase varies by at most \(\rho\) on each member and each site has expected multiplicity at most \(1+1/K\). For one row of length \(n=aM+b\), \(0\le b<M\), \(a\ge K\), use disjoint \(M\)-chunks when \(b=0\). Otherwise take \(a+1\) chunks and choose one of their \(a\) joins uniformly. At that join shift all subsequent chunks back by \(M-b\) sites. The \(a\) possible overlap strips are disjoint, giving the required multiplicity bound pointwise. Counting only members that intersect \(X^-\), and then taking expectations, gives the displayed inequality.

For degree one, simultaneous Dirichlet approximation supplies \(1\le e\le\lceil 2M/\rho\rceil^r\) with \(\max_i\|e P_i'\|\le\rho/(2M)\). Split the interval into its residue classes modulo \(e\). If \(N\ge K M\lceil2M/\rho\rceil^r\), every row has length at least \(KM\), and each \(M\)-chunk meets the phase condition.

For degree \(j\ge2\), let \(L\) be a sufficient integer threshold at degree \(j-1\) and tolerance \(\rho/2\). Write \(a_i\) for the coefficient of degree \(j\). Simultaneous monomial recurrence supplies \(1\le d\le Y\) with \(\|a_i d^j\|<\rho/[4(2L)^j]\) for every \(i\), provided

\[
 Y\ge [C_j(r+1)(2L)^j/\rho]^{C_j(r+1)^2}.
\]

For \(j=2\) this is the simultaneous quadratic recurrence of Green and Tao. The displayed fixed-degree form also appears as `simultaneous_monomial_recurrence` in the pinned OAI source. [Green and Tao, Proposition A.2](https://arxiv.org/abs/math/0610604) · [Pinned monomial recurrence](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Polynomial/PolynomialCoordinatePartition.lean#L861-L873)

Take \(N\ge 2LY\). Every residue class modulo \(d\) splits into consecutive blocks of lengths in \([L,2L]\). In a block parameterized by \(x_0+dt\), subtract from \(P_i(x_0+dt)\) its leading term \(a_id^jt^j\). Modulo one, the pointwise error from deleting that term is at most \(\rho/4\), since \(t<2L\) and the closest integer coefficient times \(t^j\) is integral. Apply the induction hypothesis to the remaining lower-degree polynomials on that block. Differences of the two endpoint errors cost at most \(\rho/2\), in addition to the lower-degree variation \(\rho/2\). Blocks in these preliminary partitions are disjoint, so only the terminal row covering contributes overlap. The base logarithmic cost is \(O((r+1)\log(C(r+1)KM/\rho))\). The displayed recurrence multiplies it by \(O_j((r+1)^2)\) at each of the \(s-1\) higher degrees, proving the stated exponent.

## Keeping the integer lifts of a triangular cell

The preceding cover supplies more than a bound on phase differences. In each final chart, for every input polynomial \(P_i\), it gives an integer polynomial \(I_i(t)\) of degree at most \(s\) and a real constant \(z_i\) with

\[
 |P_i(x_0+dt)-I_i(t)-z_i|\le \rho
 \qquad(0\le t<M).
\]

Indeed the top-degree reduction subtracts an *integer* monomial, plus a real error of size at most \(\rho/4\). In the degree-one case subtract the nearest integer slope times \(t\) and take the initial value as the constant. Record these polynomials throughout the proof. Restriction to any later chart composes them with an integer-affine map, preserving integrality and degree.

Consider \(s\) successive blocks of integer lifts \(m_1,\ldots,m_s\) and constraints

\[
 T_j m_j - P_j(n,m_1,\ldots,m_{j-1})\in B_j^-,
 \qquad 1\le j\le s.
\]

Here each \(T_j\) is real lower unitriangular. The components of \(P_j\) have weighted degree at most \(j\), with spatial weight one and weight \(i\) on \(m_i\). Each inner residual box \(B_j^-\) has its full \(\rho\)-neighborhood in the corresponding outer box \(B_j^+\). Assume every outer box has coordinate side lengths less than one. Then for fixed lower lifts there is at most one choice of \(m_j\) in the outer box, by successive determination in the triangular rows. The argument gives the same relative estimate between the inner and outer cells, with sufficient length

\[
 \log N \ge C_s(r+1)^{s^2}\log\!\big(C_s(r+1)KM/\rho\big),
\]

where \(r\) is the total number of scalar lifts. First reduce the strictly lower entries of every \(T_j\) to \([-1/2,1/2]\) by integral changes of coordinates of \(m_j\). In column \(b\), process rows \(a>b\) in increasing order and add an integer multiple of column \(a\) to column \(b\). The diagonal entry in row \(a\) is one and prior rows remain fixed. Substituting these integral changes into later polynomials preserves weighted degree. We now have \(\|T_j\|_{\infty\to\infty}\le r+1\).

Suppose the preceding lift blocks on a chart are already represented by integer polynomials of their respective weights. Substitution makes the components of \(T_j^{-1}P_j\) ordinary real polynomials of degree at most \(j\). Cover the chart using the integer readout above with accuracy \(\rho/[3(r+1)]\) and with every new chart long enough for the next layer. Discard any new chart missing the full inner set. In a retained chart choose an inner site \(t_*\) and put

\[
 m_j(t)=m_j(t_*)+I(t)-I(t_*).
\]

The difference of its residual from the true residual at \(t_*\) has sup norm at most \(2\rho/3\) at every site. Hence this formula satisfies the outer constraint throughout the chart. At every inner site, uniqueness identifies it with the true lift. Induction therefore preserves every old integer argument evaluated in a later polynomial. The final retained charts lie wholly inside the outer cell, and cover all inner sites. With the overlap parameter \(2sK\) at each layer, the expected multiplicity is at most \((1+1/(2sK))^s\le1+1/K\). Use the degree-\(j\) size estimate at each layer, scheduling the required lengths from the last layer backwards. The powers of \(r+1\) sum in the exponent to \(1+3+\cdots+(2s-1)=s^2\). This gives the claimed bound.

These terminal estimates bound progression-free density inside specified cells. An iterative upper bound for the original extremum would also need to return a newly detected increment from the sampled charts to a common cell while controlling its numerical parameters.

## Counting progressions with a further site in the cell

The terminal length bound also yields many progressions. Denote by \(T\) a sufficient threshold for the preceding cover at length \(M\), let \(B\subseteq X^-\), take \(N\ge4T\), and put

\[
 \sigma=|B|-(1+1/K)\frac{r_k(M)}M |X^+|.
\]

There are at least \(N\sigma/(8T^2)\) nonconstant integer \(k\)-progressions in \(B\). To see this, fix any \(1\le u\le\lfloor N/(2T)\rfloor\). Split each residue chain modulo \(u\) into consecutive blocks of lengths between \(T\) and \(2T\). The reindexing \(n=a+uj\) preserves all weighted degrees, widths and rank bounds. In each block delete one point per progression in \(B\) to obtain a progression-free set. The terminal inequality bounds its size, leaving at least \(\sigma\) progressions in total across the blocks for this \(u\). Their differences are \(uv\) for integers \(1\le v\le2T\). A fixed progression is counted for at most \(2T\) choices of \(u\), and there are at least \(N/(4T)\) choices.

For \(k=3\), the same estimate counts only triples admitting a fourth site in \(X^+\) in at least one direction, if \(T\) is taken at terminal chart length \(2M\). Each chart meeting \(X^-\) lies in \(X^+\). A triple within its first \(M\) sites extends forwards inside the chart, and a triple within its last \(M\) sites extends backwards. Once a point is deleted from each extendible triple, each half therefore retains at most \(r_3(M)\) sites. The covering multiplicity and the stride count give the same bound. In a four-progression-free set all the certified fourth sites lie outside \(B\).

There is also an absolute lower bound on the outer cell mass when \(X^-\) contains at least one site \(x\). Use the terminal covering threshold \(T\) at chart length two. For each \(u\) the unique block containing \(x\) has a chart through \(x\) with a second point \(y\in X^+\). Since \(1\le |y-x|/u\le 2T\), each \(y\) accounts for at most \(2T\) possible \(u\). Thus \(|X^+|\ge N/(8T^2)\) for \(N\ge4T\).
