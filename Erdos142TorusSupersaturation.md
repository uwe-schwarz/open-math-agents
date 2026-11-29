# Local and global counts of three-term progressions in a torus

Let $T\subseteq\mathbb T^d$ be measurable and let $p$ be an odd prime.
With normalized Haar measure put

$$
\Lambda(T)=\mathbb E_{x,v\in\mathbb T^d}
   1_T(x-v)1_T(x)1_T(x+v).
$$

Write $D_p(T)$ for the same average with $x$ Haar and $v$ uniform on the
cube $[-1/(2p),1/(2p))^d$. There is an exponent $C_p=\Theta(\log p)$,
independent of $d$ and $T$, such that

$$
\Lambda(T)\ \ge\ D_p(T)^{C_p}.
$$

### Proof

Fox and Lovász show that if three lists in $\mathbb F_p^d$ contain $m$
disjoint zero-sum triples, the induced three sets span at least
$(m/p^d)^{C_p}p^{2d}$ zero-sum triples. They give $C_p=1+1/c_p$ and
$c_p=\Theta(1/\log p)$. [Fox and Lovász, Theorem 3](https://arxiv.org/pdf/1606.01230)

The same bound holds when the triples are disjoint in each color separately.
For completeness, take a tensor power $\ell$ of the lists, giving $m^\ell$
matched triples in dimension $\ell d$. Append respective tags $(1,0)$,
$(0,1)$ and $(-1,-1)$ to make the color classes disjoint in dimension
$\ell d+2$. The tags add to zero and preserve the number of solutions in the
three-fold product. The resulting bound differs from the desired tensor
power by the fixed factor $p^{4-2C_p}$. Taking the $\ell$-th root and letting
$\ell$ increase removes that factor.

Write $V=\mathbb F_p^d$. Identify $v\in V$ with $v/p\in\mathbb T^d$ when
used as a torus displacement. For fixed $a\in\mathbb T^d$ and
$u\in[-1/(2p),1/(2p))^d$, make three lists

$$
S_-=\{v:a+v/p-u\in T\},\qquad
S_0=\{v:a+v/p\in T\},\qquad
S_+=\{v:a+v/p+u\in T\}.
$$

If $m=|S_-\cap S_0\cap S_+|$, then each element $v$ of the intersection
gives a matched colored triangle $(v,-2v,v)$ on $S_-,-2S_0,S_+$.
Multiplication by $-2$ is a bijection on $V$. The theorem thus bounds below
the fraction of $(v,w)\in V^2$ for which
$v-w\in S_-$, $v\in S_0$ and $v+w\in S_+$ by $(m/|V|)^{C_p}$.

Now average over independent uniform $a,u,v,w$. On the left, the center
$a+v/p$ and the displacement $u+w/p$ are independent and Haar, since the
translates of the jitter cube tile the torus. The resulting fraction is
$\Lambda(T)$. On the right $\mathbb E(m/|V|)=D_p(T)$, so Jensen's inequality
gives the stated bound.

### Consequence for random deletion

Let $\alpha=|T|$ and $L=\log(1/\alpha)$. If an odd prime $p$ satisfies
$\log p=O(1+L)$ and $D_p(T)\ge\alpha^{O(1)}$, then
$\Lambda(T)\ge\exp(-O((1+L)^2))$. In particular this applies when points
whose entire $1/(2p)$-neighborhood in the supremum norm lies in $T$ have
measure at least $\alpha^{O(1)}$. It also applies if
$\mathbb E_u |T\setminus(T+u)|\le\alpha/4$ on the jitter cube, since the
union bound then gives $D_p(T)\ge\alpha/2$.

For a uniformly random affine orbit $n\mapsto a+nb$ on $\mathbb T^d$,
let $S=\{n\in[1,N]:a+nb\in T\}$. There are
$\sum_{h=1}^{\lfloor(N-1)/2\rfloor}(N-2h)$ candidate nonconstant progressions.
Each has selection probability $\Lambda(T)$, because its center and its
nonzero multiple of $b$ are independent and Haar. Consequently
$\mathbb E|S|=N\alpha$ and the expected number of progressions is
$\asymp N^2\Lambda(T)$. Under the local hypothesis above, if
$L=o(\sqrt{\log N})$, this expected count is much greater than $N\alpha$.
The usual first-moment lower bound obtained by subtracting one point per
counted progression then fails. This argument leaves open structured
deletions, favorable individual orbits and masks with much smaller local
progression density at every such scale.

### Bound in terms of perimeter

Suppose $T$ has finite Euclidean perimeter $P$ in the flat torus. For
$0<\alpha=|T|\le1$ one obtains the dimension-independent estimate

$$
\Lambda(T)\ge(\alpha/2)^{C\log(2+P/\alpha)}
$$

for an absolute constant $C$. Indeed, the directional translation bound for
a set of finite perimeter is
$|T\triangle(T+u)|\le\int |u\cdot\nu|\,d|D1_T|$, with unit measure-normal
$\nu$. This follows first by integrating a smooth approximation along the
segment in direction $u$ and then by convolution approximation of the
indicator and its distributional gradient. A uniform point of the jitter
cube has centered independent coordinates of variance $1/(12p^2)$, so
$\mathbb E_u |u\cdot\nu|\le1/(\sqrt{12}p)$ for every unit normal. The
two endpoint losses in the union bound for $D_p(T)$ sum to at most
$\mathbb E_u |T\triangle(T+u)|$. Hence
$D_p(T)\ge\alpha-P/(\sqrt{12}p)$. Bertrand's postulate supplies an odd
prime of order $2+P/\alpha$ large enough that the latter quantity is at
least $\alpha/2$. The local-to-global estimate now proves the claim.

## Anisotropic weights on independent torus blocks

Allow the number of blocks, their dimensions, their masks and all their length scales to depend on the interval length. Let a measurable mask \(T_j\subseteq\mathbb T^{d_j}\) have positive measure \(\alpha_j\), and suppose its real potential \(f_j\) has finite conditional standard deviation \(\sigma_j\) on the mask. Assume that every midpoint triple in it satisfies

\[
 f_j(x)+f_j(z)-2f_j(y)\ \ge\ Q_j(x-z),\qquad
 Q_j(w)=\sum_{l=1}^{d_j}\lambda_{jl}\|w_l\|_{\mathbb R/\mathbb Z}^2,
 \qquad \lambda_{jl}>0.
\]

A linear covering map of the torus can also be absorbed into the phases when its image is the full active torus. Assume an orbit of length \(N\) has \(\sum_jQ_j(h\theta_j)\ge t>0\) for every \(1\le h<N\). Put \(D=\sum_jd_j\) and define

\[
 L=\sum_j\log(1/\alpha_j)+\log^+\frac{(\sum_j\sigma_j^2)^{1/2}}{t}.
\]

This is the logarithmic loss, up to absolute constants, in selecting an energy interval by the variance bound and pigeonholing. If this certificate has \(L=o(\sqrt{\log N})\) along a sequence, one of its individual blocks already yields interval lengths \(M\to\infty\) with \(\log(M/r_3(M))=o(\sqrt{\log M})\). In particular, when all block densities are at least a fixed positive constant, these certificates have \(L\gg\sqrt{\log N}\) uniformly, regardless of their anisotropy.

Here is a finite inequality which proves the assertion. For each block put

\[
 v_j=\prod_l\min(1,\sqrt{32\sigma_j/\lambda_{jl}}),\qquad
 M_j=\lceil 1/(2v_j)\rceil.
\]

The standard deviations are positive. Indeed, if the potential were almost everywhere constant on a positive-measure mask, use its constant-value subset and choose a slope with irrational first coordinate. For every finite length a translate of this orbit retains at least the measure of the subset as its density. Curvature then prohibits every nonconstant progression, in contradiction to Roth's theorem at sufficiently large length.

Within block \(j\), Chebyshev gives a subset of Haar measure at least \(3\alpha_j/4\) whose potential values lie in an interval of length \(4\sigma_j\). For a Haar-uniform slope \(b\) and any positive integer \(h\), the event \(Q_j(hb)\le8\sigma_j\) has probability at most \(v_j\), since each of its coordinate distances is at most \(\sqrt{8\sigma_j/\lambda_{jl}}\). The union bound supplies a slope for which none of the first \(M_j-1\) steps has this property. Translate the orbit to hit the selected subset at least \((3/4)\alpha_j M_j\) times. A nontrivial progression among the hit indices has endpoint displacement greater than \(8\sigma_j\) in \(Q_j\), while its three potential values give second difference at most \(8\sigma_j\). Therefore

\[
 r_3(M_j)\ge 3\alpha_jM_j/4,\qquad
 \sum_l\log^+\sqrt{\lambda_{jl}/\sigma_j}
 \le \log(2M_j)+\tfrac12 d_j\log 32.
\]

For the original orbit, partition coordinate \((j,l)\) into \(1+\lfloor\sqrt{D\lambda_{jl}/t}\rfloor\) equal intervals. Two points in the same box have total squared displacement strictly less than \(t\), so at most one of the \(N\) points is in each box. Since \(\log^+(\sigma_j/t)\le L\), the number of boxes gives

\[
 \log N \le \sum_j\log M_j + D\bigl(C+\tfrac12\log D+\tfrac12L\bigr)
\]

for an absolute \(C\). The translated three-torsion grid and tensor-power histogram argument gives \(\alpha_j\le(\kappa_3/3)^{d_j}\), with the Ellenberg–Gijswijt constant \(\kappa_3<3\). It applies in every dimension because positive curvature suffices on the odd-torsion grid. Thus \(D\le C'\sum_j\log(1/\alpha_j)\le C'L\), which yields \(\log N\le C'' L^2+\sum_j\log M_j\). [Torsion-grid argument](Erdos142TorusPatch.md) · [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

If \(L=o(\sqrt{\log N})\), the sum of the \(\log M_j\) dominates \(L^2\), whereas \(\sum_j(1+\log(1/\alpha_j))^2=O(L^2)\). Some individual block therefore has \(\log M_j/(1+\log(1/\alpha_j))^2\to\infty\) after taking the maximizing index along the sequence. Its extracted interval gives the claim. If \(\alpha_j\ge\rho>0\) for every block, Roth's theorem bounds every \(M_j\) by a constant depending only on \(\rho\), and the finite inequality gives the stated square-root obstruction. A shell with exceptionally large actual small-interval concentration could carry more mass than the variance certificate. The argument leaves that possibility open.

### Actual shell mass for masks with interval sections

There is a stronger conclusion for polygonal masks. Let the curvature and orbit separation be as above, let the selected energy interval have width at most \(t\), and let its intersection with the product mask have Haar mass \(e^{-L}\). Suppose almost every section of each block mask parallel to a coordinate axis is the union of at most \(J\) intervals in \([0,1)\). Then

\[
 \log N\le D\bigl(L+\log(4(J+1))+\tfrac12\log D\bigr),
 \qquad D\le C L
\]

with an absolute constant \(C\). This estimate uses the measured mass of the selected shell. In particular, asymmetric weights on the fixed polygonal torus construction preserve a lower limit of order \(\sqrt{\log N}\) on its logarithmic density loss. The estimate allows the masks and potentials to vary with \(N\). To obtain \(L=o(\sqrt{\log N})\) by this mechanism, their coordinate sections would have to satisfy \(\log(2+J)\gg (\log N)/L\).

To see this, fix all coordinates other than a coordinate of curvature \(\lambda\). Split its section at \(1/2\). On each resulting interval, torus distances between endpoints equal their ordinary distances. The potential restricted to that interval is midpoint convex, so measurability gives convexity on the interior. A real convex function on an interval has at most two monotone branches, allowing a minimum at an endpoint or on a whole interval. On each branch, if two points of the shell lie a distance \(s\) apart, their midpoint has a potential value between their two potential values. Consequently

\[
 \lambda s^2\le f(x)+f(z)-2f((x+z)/2)\le |f(x)-f(z)|\le t .
\]

Thus a branch contributes at most \(\sqrt{t/\lambda}\) to the length of the shell section. The argument only requires measurable sections of the potential, which Fubini supplies almost everywhere. Integrating gives \(e^{-L}\le 2(J+1)\sqrt{t/\lambda}\) for every positive coordinate curvature. Partition each coordinate into \(1+\lfloor\sqrt{D\lambda/t}\rfloor\) equal intervals as above. Their number is at most \(4(J+1)e^L\sqrt D\) per coordinate. The orbit separation and the three-torsion bound on the full mask give the two displayed inequalities. The construction with 10,000 breakpoints uses a fixed finite union of polygons and so meets the section hypothesis. [Verified torus construction](Erdos142TorusPatch.md)

The argument also treats a single mask with a nonseparable potential and a rotated ellipsoidal metric. For a positive-definite matrix \(A\), take

\[
 Q(w)=\min_{z\in\mathbb Z^D}(w-z)^\top A(w-z).
\]

On coordinate \(i\), the identity \(Q(s e_i)=A_{ii}s^2\) holds for all sufficiently small \(|s|\), since the lattice has positive minimum norm. Thus \(f-2A_{ii}x_i^2\) is locally midpoint convex on an interval component. Measurability gives local convexity on its interior and hence convexity on the whole interior. This proves the same two-branch diameter estimate with \(\lambda=A_{ii}\), including for endpoints beyond the local coordinate neighborhood. For the global box count use \(1+\lfloor D\sqrt{A_{ii}/t}\rfloor\) intervals on axis \(i\). In one box the triangle inequality gives \(\|x-z\|_A\le\sum_i \sqrt{A_{ii}}\,|x_i-z_i|<\sqrt t\). The three-torsion histogram argument applies directly to the full mask, as positive definiteness gives a strictly positive midpoint gap at every nonzero odd-torsion endpoint displacement. By Fubini one may replace the uniform \(J\) by the mean component count \(J_i\) on each axis, assuming genuine interval sections with integrable component counts. This yields

\[
 \log N\le D(L+\log(4D))+\sum_{i=1}^D\log(1+J_i),\qquad D\le CL .
\]

### Arbitrarily spaced energy levels

The following discrete result addresses masks whose line sections may have many components. For each fixed \(\rho>0\) there are \(c_\rho,\theta_\rho>0\) such that, if \(S\subseteq [0,m)\cap\mathbb Z\) has density at least \(\rho\) and its integer labels satisfy

\[
 g(y)<\max\{g(y-h),g(y+h)\}
\]

on every nonconstant three-term progression in \(S\), then \(g\) takes at least \(c_\rho m^{\theta_\rho}\) distinct values. Their spacings can be arbitrary.

Use the Fourier regularity and simultaneous pruning in the midpoint-potential argument. They give an ordinary progression whose retained sites meet all but at most \(M/1000\) of its \(M\) consecutive cells of equal width, where \(M\ge c_\rho m^{\theta_\rho}\). Every retained site in a good cell \(i\) in the middle half has a retained symmetric move of size at most \(d_i+1\) in units of cell width. Here \(d_i\) is the first integer \(d\ge3\) such that \(i-d,i+d-1,i+d,i+d+1\) are good. A retained start lies within \(M/16\) cell widths of the middle. These statements are the construction preceding the final height comparison. [Regular progression](Erdos142FourierRegularity.lean) · [Retained moves](Erdos142UniformHeight.lean) · [Central start and radii](Erdos142CoarseHeight.lean)

Give the containing line coordinates in units of one cell width, so cell \(i\) is \([i,i+1)\). For \(d_i\ge12\), the interval \(I_i=[i-d_i-2,i+d_i+3]\) contains at least \((d_i-3)/4\) bad indices. Indeed, each failed radius \(3\le k<d_i\) uses one of the four expressions above and one bad index can occur at most four times. The length of \(I_i\) is at most thirteen times its number of bad indices. Choose a disjoint subfamily of these closed intervals in order of decreasing length, discarding each interval that meets a chosen one. Every discarded interval lies in the concentric threefold enlargement of a chosen interval. The union \(U\) of the long intervals therefore has length at most \(39M/1000\).

Measure distance by the length outside \(U\) of the interval between two sites. A move with \(d_i\ge12\) has zero distance since its entire segment lies inside \(I_i\). All other moves have distance at most twelve. Starting centrally, repeatedly choose the endpoint with strictly larger label. The finite strictly increasing path must exit the cells in the middle half. Its endpoints have ordinary separation at least \(3M/16-1\) and hence distance at least \(3M/16-1-39M/1000\). It takes at least a constant times \(M\) distinct labels, as claimed. This discrete conclusion uses the regularity inputs verified in Lean and the interval-covering argument given here.

To apply it to a genuine shell, take the block energies independently under their conditional mask distributions. Write \(p>0\) for the probability their sum falls in an interval of width \(t\), and \(b\) for the number of blocks. Partition each energy axis into half-open bins of width \(t\). In any fixed coordinate, let \(P(k)\) and \(P'(k)\) be the unconditioned and event-conditioned probabilities of bin \(k\). If that bin is used in the event, the complementary sum lies in an interval \(I_k\) of width \(2t\). The \(I_k\) have overlap at most three. Independence and Cauchy–Schwarz give

\[
 \sum_k\sqrt{P'(k)}
 \le p^{-1/2}\sum_k\sqrt{P(k)\Pr(S_{-j}\in I_k)}
 \le\sqrt{3/p}.
\]

Retain the \(K=\lceil6b/p\rceil\) heaviest bins in every conditional marginal. In decreasing order the \(k\)-th probability is at most \(3/(pk^2)\), so each discarded tail has conditional mass at most \(3/(pK)\). The resulting product of masks has Haar mass at least \((p/2)\prod_j\alpha_j\). In one such compressed block, sample a translated orbit of length

\[
 M_j=\left\lceil\Bigl(2\prod_l\min(1,\sqrt{8t/\lambda_{jl}})\Bigr)^{-1}\right\rceil .
\]

The union bound permits a slope with \(Q_j(h\theta)>2t\) for every \(1\le h<M_j\). Some translate hits the compressed mask with at least its Haar density. On these sites the sorted bin ranks satisfy the strict midpoint condition. Indeed, if the midpoint bin were at least both endpoint bins, each endpoint energy could exceed the midpoint energy by at most \(t\), contradicting the curvature. If all these compressed masks have density at least \(\rho>0\), the discrete result gives \(M_j\le(K/c_\rho)^{1/\theta_\rho}\). The orbit partition then gives

\[
 \log N\le \sum_j\log(2M_j)+O(D\log(2D))\ll_\rho (1+L)^2,
 \qquad L=-\log\bigl(p\prod_j\alpha_j\bigr).
\]

For identical blocks with identical energy laws and \(L=O(b)\), ties in selecting the heaviest bins can be resolved identically. All compressed masks then have the same density, which is at least \((e^{-L}/2)^{1/b}\). Thus the true shell also obeys the square-root obstruction in this case, with no hypothesis on the number of line components.

For a uniform bound without assumptions on the compressed densities \(\rho_j\), it would suffice to prove the discrete ordered-label estimate \(\log m\le C A(A+\log(2K))\), where \(A=\log(2/\rho)\). Indeed \(\sum_j\log(2/\rho_j)\le L+(b+1)\log2=O(1+L)\) and \(\log(2K)=O(1+L)\). This would give \(\sum_j\log M_j=O((1+L)^2)\) in the preceding argument. At \(K=1\) this proposed estimate already implies the open Behrend-scale upper bound for the unrestricted integer extremum.

For perspective, arbitrary one-dimensional masks already include every interval cap. Given \(A\subseteq[0,m)\) with no nonconstant three-term progression, take \(q=2m+1\) and the union of the intervals \((a/q,(a+1/8)/q)\), \(a\in A\). Any torus midpoint triple in this mask has integer labels satisfying \(a+c=2b\bmod q\), since the sum of the offset errors has absolute value less than one in units of \(1/q\). There is no wrap in the label equation and therefore all three labels agree. On each interval the potential \(2(x-a/q)^2\) satisfies the curvature inequality with the ordinary squared circle distance. Its entire range is less than \(1/(32q^2)\), and the orbit of slope \(1/q\) is separated in squared distance by \(1/q^2\) up to length \(q\). The entire mask belongs to one actual shell and has density \(|A|/(8q)\). Consequently a square-root barrier for *all* genuine shells with no regularity or complexity assumption would itself establish the matching unrestricted Behrend-scale upper bound.
