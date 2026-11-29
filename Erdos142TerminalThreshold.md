# The last polynomial layer at a power of two

A degree-$D$ trajectory on $2D+1$ equally spaced samples is rigid under the common squared-norm slab and separation hypotheses in [the polynomial slab theorem](Erdos142PolynomialSlab.lean). With $2D$ samples there are counterexamples even at the separation scale used to optimize the lower bound. A modular parabola gives an unconditional improvement to the density of the degree-four input at length eight. A stronger arithmetic question could supply another full layer for seven- and eight-term progressions.

## A modular parabola for eight samples

Let $p$ be a sufficiently large prime. Take $U\subset[0,p/16)$ with no nonconstant three-term progressions and no nonconstant ordinary quadratic on eight consecutive samples. Using a radix of $16p$, pack $x$ and $x^2\bmod p$ into one integer for every $x\in U$. The resulting set has $|U|$ members in $[0,(16p)^2)$ and excludes all nonconstant quartics on eight consecutive samples. [Field classification and integer packing](Erdos142QuarticGraph.lean)

The radix prevents carries in the fifth-difference relations. Thus a quartic in the packed set would give a scalar $u(t)$ on $\mathbb F_p$ for which both $u$ and $u^2$ agree with quartics at the eight nodes. For $\deg u\le3$, interpolation gives $\deg u\le2$. Its third differences lift to zero over the integers because all sampled values lie in the short interval. Otherwise, writing $y=2t-7$, the high-degree coefficients force
\[
u(t)=a(y^4-42y^2)+b,\qquad a\ne0.
\]
At $t=0,1,3$ the quartic in parentheses takes the values $343,-425,-41$. These yield a nonconstant three-term progression. A common Euclidean digit sphere in a no-carry radix supplies sets $U$ of size $p^{1-o(1)}$, so the quartic input has size $N^{1/2-o(1)}$ at interval length $N$. This changes the leading constant in the existing third-root exponent.

At sixteen samples one can use the same argument with degree eight. In a field of sufficiently large characteristic, let $H$ have full degree $D$, and suppose $H^2$ agrees with a degree-at-most-$D$ polynomial on $2D$ distinct samples. If another full-degree polynomial $f$ has the same property, choose $a$ to match the leading coefficients of $f$ and $aH$. The product $(f-aH)(f+aH)$ has degree less than $2D$ and agrees on all samples with a polynomial of degree at most $D$. Interpolation gives the same degree bound for the product. Since $f+aH$ has degree $D$, it follows that $f-aH$ is constant. For $D=8$ use
\[
H(t)=y^8-340y^6+31926y^4-862580y^2,\qquad y=2t-15 .
\]
The sampled square agrees with a degree-eight polynomial, and the values at $t=9,10,11$ satisfy $6H(9)=5H(10)+H(11)$ with $H(9)\ne H(10)$. An input set avoiding nonconstant quartic trajectories and the weighted three-variable relation gives a degree-eight-free set of the same size in the quadratic-size interval. [General classification and packing](Erdos142PolynomialGraph.lean) · [Sixteen-sample theorem](Erdos142EightDegreeGraph.lean)

There is a direct power saving at seven samples. Take the $2^n$ integers with $n$ base-seven digits in $\{0,1\}$. Every polynomial over $\mathbb F_7$ of degree at most four has sum zero on the field. Hence the seven lowest digits of a quartic trajectory in this set must sum to zero or seven and must all agree. Subtract their common value and divide by seven. Iteration proves that all seven integers agree. Thus the degree-four input has exponent at least $\log 2/\log 7>1/3$. [Binary digit construction](Erdos142BinarySeven.lean)

A four-symbol construction improves the seven-sample exponent to $\log 4/\log 36$. Use the radix $36$ and the digits $A=\{0,2,5,7\}$. Give the digits $0,7$ score one and the other digits score zero. Every pair of fifth differences vanishing modulo $36$ on a column of seven digits from $A$ vanishes over the integers. With position weights $(-2,5,-9,12,-9,5,-2)$, the signed sum of the digit scores equals $1$ or $8$ on each of the fourteen nonconstant permitted columns. It equals zero on every constant column. Passing to a class with fixed total digit score therefore leaves at least $4^n/(n+1)$ words and excludes every nonconstant quartic. [Finite certificate and general transfer](Erdos142DigitPotential.lean) · [Seven-term interval bound](Erdos142DigitPotentialResult.lean)

## The two-dimensional norm at seven and eight nodes

Let $K=\mathbb F_p(i)$ for a prime $p\equiv7\pmod{12}$, with $i^2=-1$. Write $N(x+iy)=x^2+y^2$. The paraboloid $\{(v,N(v)):v\in K\}$ has $p^2$ points in $\mathbb F_p^3$ and excludes every nonconstant midpoint triple by anisotropy. It also excludes a hexagon $s\pm u,s\pm v,s\pm(u+v)$. The horizontal directions $U,V$ would satisfy $N(U)=N(V)=N(U+V)=t$, so $\det(U,V)^2=3t^2/4$. Since $3$ is a nonsquare, $U=V=0$ follows, and then both vertical directions vanish.

For $k=7,8$ let $F_k(T)$ be the product of $T-j$ over the $k$ sample nodes. Suppose a horizontal polynomial $z\in K[T]$ and its sampled norm both agree with quartics. If $\deg z<4$, then $N(z)$ has degree at most six, so interpolation and anisotropy give $\deg z\le2$. Otherwise divide $z$ by its leading coefficient and write the result as $U+iV$ with $U$ monic quartic and $\deg V\le3$. At eight nodes the coefficients of degrees $7,6,5$ of $U^2$ must match those of $F_8-V^2$. At seven nodes replace $F_8$ by $(T-\lambda)F_7$ for some $\lambda\in\mathbb F_p$. Conversely, these three coefficient conditions suffice. For each $V$ they determine the cubic, quadratic, and linear coefficients of $U$ successively. The cubic $V$ therefore has three free nonconstant coefficients.

Even a horizontal set excluding all collinear triples and all nonconstant cubics can carry a stationary high-degree example. Put $y=2j-7$ and take $X(y)=2y^4-84y^2+209$, $Y(y)=2y^2-4138$. Then
\[
X(y)^2+Y(y)^2-17122625=4\prod_{s\in\{1,3,5,7\}}(y^2-s^2).
\]
All eight points lie on a single circle. Over sufficiently large primes in the stated congruence class the circle excludes collinear triples, and any horizontal cubic lying on it at seven consecutive nodes is constant by interpolation and anisotropy. Uniform multiplication by a norm-one field element makes the eight marginals equal, since this group acts transitively on each nonzero norm fiber. The high-degree obstruction survives all of these horizontal restrictions.

## Four-variable equations forced by symmetry

A set excluding all nonconstant quartics on seven samples must also exclude all nonconstant solutions of $10a+6c=15b+d$. Interpolate a quadratic at $0,1,4$ with values $a,b,c$. At $9$ its value is $10a-15b+6c=d$. Composing with $(j-3)^2$ gives the quartic path $d,c,b,a,b,c,d$. At eight samples the necessary equation is $5a+5c=9b+d$. Use interpolation nodes $0,1,3,6$ and compose with $((2j-7)^2-1)/8$ to give $d,c,b,a,a,b,c,d$. Both equations have two positive and two negative coefficients with no proper vanishing subsum. A nearly linear quartic-free alphabet at either length would therefore give a nearly linear example for a nonconvex genus-one equation. Ruzsa's Theorem 7.3 supplies a square-root-size bound with a subpower loss for these equations. [Verified implications](Erdos142MirroredQuartics.lean) · [Ruzsa, §7](https://bibliotekanauki.pl/articles/1391676.pdf) · [Abundance, §1.2](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70015)

## A six-variable equation for the seven-term case

Let $E$ be the equation
\[
9a+10b+c=2d+15e+3f.
\]
For every polynomial $p$ of degree at most four,
\[
-2p(0)+9p(1)-15p(2)+10p(3)-3p(5)+p(6)=0.
\]
This follows by substituting the five monomials of degrees zero through four. If every solution in a set $S$ has all six entries equal, any quartic with seven consecutive values in $S$ is constant. A constant solution fixes its value at six distinct arguments.

The equation has genus one. The positive proper subset sums on the left are $1,9,10,11,19$, and those on the right are $2,3,5,15,17,18$. Thus no proper subset of the signed coefficients sums to zero.

Suppose, conditionally, that there are subsets of $[N]$ of density at least $\exp[-C(\log N)^\theta]$ on which $E$ has only constant solutions, for a fixed $0<\theta<1$. The two ordinary digit layers from scalar degree one to two and two to four then give
\[
r_7(N),\ r_8(N)\ \ge N\exp[-O((\log N)^{\theta/(1+2\theta)})].
\]
Indeed one radix layer with fixed inverse density, dimension $n$ and digit range of order $N^{1/n}$ costs $O(n)$ in log density. Its child interval has log length $O(\log n+(\log N)/n)$. Taking $n\asymp(\log N)^{\theta/(1+\theta)}$ transforms $\theta$ into $\theta/(1+\theta)$. Apply the calculation twice. Even a density $N^{-o(1)}$ for the one equation would yield an $o((\log N)^{1/3})$ log-density loss. For the latter claim use the input lower bound $N^{-\varepsilon}$ for each fixed $\varepsilon>0$ and optimize the two dimensions. The leading coefficient is $O(\varepsilon^{1/3})$. Near-linear solution-free sets for nonconvex genus-one equations are an open problem. [Conditional fourth-root theorem](Erdos142QuarticEquation.lean) · [Finite radix transfer](Erdos142FlexibleRadix.lean) · [Ruzsa's question and the known convex case, Sections 3 and 5](https://people.maths.ox.ac.uk/michel/Papers/asymmetric-graph-removal-lemma-abundance.pdf)

More generally, let $D=2^a\ge4$. A scalar polynomial of degree at most $D$ taking two values on $0,\ldots,2D-1$ is constant. Otherwise each level occurs exactly $D$ times, with respective index sets $I,J$. The two monic root polynomials on $I,J$ differ by a constant, so Newton's identities give equality of the power sums through degree $D-1$. Therefore
\[
F(X)=\sum_{i\in I}X^i-\sum_{j\in J}X^j
\quad\text{is divisible in }\mathbb Z[X]\text{ by }(X-1)^D.
\]
At a primitive cube root $\omega$, a nonzero algebraic integer $F(\omega)$ would have norm at least $3^D>(2D)^2$, contrary to $|F(\omega)|\le 2D$. The relations $F(\omega)=F(1)=0$ require the signs to balance separately in every residue class modulo three. The three class sizes include an odd integer since $3\nmid 2D$. This proves the assertion. Consequently some integral combination of the polynomial finite-difference equations has genus one. For each proper nonempty index subset, its indicator fails at least one equation. A combination outside the finite union of the corresponding rational hyperplanes detects all these indicators.

## A counterexample to shortening the slab theorem

Fix $D\ge2$, put $k=2D$, and fix an open interval $I\subset(0,1)$. There are arbitrarily large dimensions $n$, integers $b\asymp e^n$, $N=b^n$, slopes $\gamma_i$ and offsets $o_i$ modulo one, and a nonconstant integral-valued polynomial $z$ of degree $D$ with the following properties.

- For $0\le j<k$, one has $0\le z(j)<N$. Each $o_i+\gamma_i z(j)$ has a representative $q_i(j)\in I$, with $q_i$ an ordinary real polynomial of degree at most $D$.
- For every integer $1\le h\le 2^D N$, one has $\sum_i\|h\gamma_i\|_{\mathbb R/\mathbb Z}^2\ge c_{D,I} n/b^2$.
- The $k$ numbers $\sum_i q_i(j)^2$ lie in an interval of width $o(n/b^2)$. All slopes can be taken with the same prime denominator.

The constants here depend on the band and the degree. This disproves a uniform rigidity principle based on these hypotheses alone. It leaves open the possibility of additional arithmetic restrictions on an intentionally selected set of slopes.

### A full-rank configuration with equal energies

Choose $C$ large and set $G(t)=C+\prod_{j=0}^{2D-1}(t-j)$. For some fixed $\delta>0$, $G(t)-\delta\sum_{i=0}^D t^{2i}$ is positive on the real line. Indeed, first choose $\delta<1$ and then take $C$ above the negative of the remaining polynomial's global minimum. Pairing conjugate roots represents the positive polynomial as a sum of two squared real polynomials. Adding back $\delta\sum_i t^{2i}$ gives a positive-definite Gram matrix for $G$ in the monomial basis through degree $D$. Its square root gives a full-rank list of $D+1$ polynomials $v_i$ with $\sum v_i^2=G$.

Fix $u$ in the interior of $I$. The $s=2(D+1)$ rows $u\pm\varepsilon v_i(t)$, with $\varepsilon$ sufficiently small, stay in a compact subinterval of $I$ at all $k$ sample points. Their total energy is constant at those points and their coefficient matrix has full column rank. Regard all row coefficients in the binomial-polynomial basis as real variables. The map to the $k-1$ energy differences from sample zero has a surjective differential there. Indeed the differential of $X\mapsto X^\top X$ is onto the symmetric matrices when $X$ has full column rank. Symmetric Gram matrices span all polynomials of degree at most $2D$, and evaluation differences at the $k$ nodes are independent on this polynomial space.

The inverse function theorem now supplies a bounded-density probability law on a fixed small coefficient box in $\mathbb R^{s(D+1)}$ whose vector of energy differences is uniform on a symmetric cube $Q$ about zero. Use the energy differences as $k-1$ local coordinates, complete them to a coordinate chart, and sample uniformly in a product box in the chart. The box can be chosen with its closure in the chart so the transformed density is bounded. Every vector in $Q$ also has a correcting block of rows with samples strictly inside $I$.

### A scalar trajectory and separation

Take $2m$ independent blocks with this law, giving $n'=2ms$ rows. With probability at least $(C_D m)^{-(k-1)}$ their summed discrepancy belongs to $Q$. The first and last $m$ block sums are independent, identically distributed and symmetric. Partition their support into $O_D(m^{k-1})$ boxes with side length at most the half-side length of $Q$. Cauchy–Schwarz bounds below the probability that the first sum and the *negative* of the second sum occupy the same box. On this event append a correcting block, giving $n=n'+s$ rows with exactly equal energies.

Choose $b=\lceil e^n\rceil$, $N=b^n$, and a large integer $H\asymp_D N^{1/(D-1)}$ with a sufficiently small implied constant. Set
\[
z(t)=\sum_{l=1}^D H^{l-1}\binom tl.
\]
These samples are nonnegative and strictly increasing below $N$. For each row write its target polynomial as $a_0+\sum_{l=1}^D a_l\binom tl$. For $l=1,\ldots,D$, take the $l$-th base-$H$ digit of $\gamma$ to be $\lfloor H\{a_l\}\rfloor$. Sample the remaining tail independently and uniformly in its interval. Each $H^{l-1}\gamma$ has a representative within $1/H$ of $a_l$. Substituting those representatives in the polynomial gives the required $q_i$, with $o_i=a_0\bmod 1$. Its sampled values change by $O_D(1/H)$. Thus the total energy spread is $O_{D,I}(n/H)=o(n/b^2)$. The fixed margin of the original coefficient boxes keeps all samples inside $I$.

Before the discrepancy event is imposed, the first $n'$ slopes have joint density at most $K_{D,I}^{n'}$ relative to uniform measure on the $n'$-torus. To see this, integrate out the constant coefficients of the bounded, compactly supported block law and reduce the remaining coefficients modulo one. Each joint choice of the $D n'$ prescribed digits has mass at most $K_{D,I}^{n'}H^{-D n'}$. The independent uniform tails spread that mass across the corresponding slope box.

For any nonzero integer $h$, the volume of the set $\sum_{i\le n'}\|h\gamma_i\|^2<r^2$ under uniform measure is at most $(C r/\sqrt{n'})^{n'}$. Integer multiplication preserves uniform measure, and the usual Euclidean ball volume bound applies after taking centered representatives. Take $r=c\sqrt{n'}\,N^{-1/n'}$, with $c$ sufficiently small depending on $D,I$. The probability of failure at any $h\le 2^D N$ is then exponentially small in $n'$. It is smaller than the polynomial lower bound for the discrepancy event. Both desired conclusions therefore hold simultaneously. Finally,
\[
n'N^{-2/n'}=n'b^{-2}\exp[-2s(\log b)/n']\asymp_D n/b^2.
\]
Rounding each slope to a grid with a sufficiently large common prime denominator preserves at least half the separation lower bound. In the binomial coefficients use the perturbed representatives of $H^{l-1}\gamma$. Their changes and the resulting energy errors can be made smaller than $1/H$ by taking the prime sufficiently large.

## Additional moments

There is also a finite configuration with equal sums of all coordinate powers through any prescribed degree $K$. For every conjugate-root choice let $F(t)$ be a monic degree-$D$ factor with $F\overline F=G$. All of these factors have modulus $\sqrt C$ at each sampled node. They span the complex polynomials through degree $D$. Subtracting conjugate choices at selected factors produces, up to a nonzero scalar, each subproduct of the remaining factors. These include a monic polynomial in every degree from zero through $D$.

Choose $D$ factors $F_r$ and phases so that the derivatives of $\operatorname{Re}(e^{i\theta_r}F_r)$ in the $D$ nonconstant polynomial coefficients form a basis. This is possible by the span just proved, allowing repetitions of a factor with different phases. For $J>K$, take all $J^D$ coordinate rows
\[
u+\varepsilon\sum_{r=1}^D\operatorname{Re}
  (e^{i(\theta_r+2\pi s_r/J)}F_r(t)),\qquad s\in(\mathbb Z/J)^D.
\]
Their first $K$ summed powers agree at every sampled node. Expanding a power and averaging over $s$ kills every nonconstant character of coordinate frequency at most $K$. The surviving terms depend only on the moduli of the $F_r$.

The distinguished row $s=0$ has bounded density in its $D$ nonconstant coefficients if the phases are sampled in a sufficiently small box about the nonsingular choice. Use $q>2(D-1)$ independent blocks. The same base-$H$ encoding and the ball estimate on the $q$ distinguished rows give a separated common scalar trajectory with lower bound $\gg N^{-2/q}$. All $K$ summed powers vary by $O(1/H)=o(N^{-2/q})$ at fixed dimension. The sharper packing-scale estimate above was established for the second moment.


## Coupled polynomial tests in real digit space

Let $f_1,\ldots,f_m$ be real polynomials on $\mathbb R^n$ of degrees $K_1,\ldots,K_m$. If $1+\sum K_i<n$, then for any center $x_0$ and radius $r>0$ there is a real circle within distance $r$ of $x_0$ on which every $f_i$ is constant. The argument uses the same Fourier-coefficient obstruction that arises in topological versions of Dvoretzky's theorem. [Burago, Ivanov and Tabachnikov, Section 4](https://arxiv.org/abs/0907.5041)

For $w\in S^{2n-1}\subset\mathbb C^n$, expand $f_i(x_0+r\operatorname{Re}(e^{i\theta}w))$ into its Fourier modes in $\theta$. Its coefficient of positive frequency $s\le K_i$ transforms with circle weight $s$ under multiplication of $w$ by a phase. Include the single additional coefficient $w^\top w$, of weight two. If all $R=1+\sum K_i$ coefficients never vanished simultaneously, take a common multiple $L$ of all the positive weights and raise each weight-$s$ coefficient to the power $L/s$. The resulting nonvanishing vector transforms with common weight $L$, and gives a map $\mathbb{CP}^{n-1}\to\mathbb{CP}^{R-1}$. The pullback of the tautological line is the $L$-th tensor power of the tautological line on the source, by equivariance of the lift. Hence the hyperplane class pulls back to $L$ times the generator. Its $R$-th power is zero on the target and nonzero on the source, a contradiction. At a common zero $w$, its real and imaginary parts have equal positive norm and are orthogonal. They span the asserted circle, and the negative Fourier modes vanish by conjugation.

Factor $G=U^2+V^2$ by pairing its nonreal conjugate roots. The vector polynomial $(U,V)$ of degree $D$ lies on a circle at $2D$ consecutive samples and is nonconstant there. An affine similarity embeds its samples in the common level circle. Thus a family of scalar features with total polynomial degree $o(n)$ cannot enforce real polynomial rigidity on the simultaneous stencil system at this sample count. Packings using modular features, such as the parabola above, have separate arithmetic constraints.
