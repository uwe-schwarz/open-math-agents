# Phase marginals of random affine intersections

Let \(p\) be prime and write \(e_p(x)=\exp(2\pi i x/p)\). Normalize Fourier transforms and spatial averages by the uniform probability measure. Let \(A_i\subset\mathbb F_p\) have positive densities \(\alpha_i\) and let \(f_i=1_{A_i}/\alpha_i\). Take independent affine maps \(\phi_i(x)=u_ix+b_i\), with uniform nonzero slopes and uniform offsets. The density on the common affine intersection, normalized initially by the product of the nominal densities, is
\[
F(x)=\prod_{i=1}^t f_i(\phi_i x).
\]
Fix an integer \(1\le M<p/2\), an accuracy \(0<e<1/4\), and a failure budget \(0<\eta<1/4\). Write \(D=1+\max_i\log(1/\alpha_i)\). The sufficient regime used below is
\[
t\bigl(tD+\log(tM/(e\eta))\bigr)=o(\log p).
\]
With probability at least \(1-\eta\), for every nonzero \(\xi\), the Fourier coefficients \(\widehat F(k\xi)\) for \(1\le |k|\le M\) either all have size at most \(e\), or there are field frequencies \(\nu_1,\ldots,\nu_t\), at least one nonzero, such that
\[
\left|\widehat F(k\xi)-e_p\!\left(k\sum_i b_i\nu_i\right)
                             \prod_i\widehat f_i(k\nu_i)\right|\le e
\quad(1\le|k|\le M).
\]
In both cases \(|\widehat F(0)-1|\le e\). In particular every one-dimensional projection, at the tested resolution, is close to Haar or to the convolution of one-dimensional projections of the original sets. Independent random affine maps for the factors are essential to the assertion. The same slopes can be shared across any fixed collection of such intersection models by a union bound, including models whose offsets across the collection are correlated.

## A fourth moment for signed factors

For real \(f\), put
\[
 Q_f(r)=\mathbb E_{x,d\ne0} f(x)f(x-d)f(x-rd)f(x-(r+1)d),
 \qquad U(f)=\sum_\xi |\widehat f(\xi)|^4.
\]
The unnormalized Fourier formulas for this shape give
\[
\mathbb E_r Q_f(r)=\frac{p U(f)-(\mathbb E f^2)^2}{p-1},
 \qquad
\operatorname{Var}_r Q_f(r)\ll p^{-1/4}(\mathbb E f^2)^4.
\]
In the mean the correction subtracts the zero difference from the full additive fourth moment. For the variance, write \(F_d(x)=f(x)f(x-d)\). The Fourier transform of each difference autocorrelation of \(F_d\) is the squared modulus of its Fourier transform, so positivity holds for signed weights. The reciprocal-phase kernel has maximum Fourier coefficient \(O(p^{3/4})\). The zero row costs at most \((\sum f^2)^2\), and \(\sum_d\sum_x F_d(x)^2=(\sum f^2)^2\). Fourier inversion and Parseval give the stated variance. Both counting-measure identities are checked in Lean. [Signed variance and fourth moment](Erdos142WeightedParallelograms.lean)

For any real factors \(g_i\), with \(B\ge1\) and \(\|g_i\|_\infty\le B\), expansion of the fourth Fourier moment over parallelograms gives
\[
\left|\mathbb E_\phi U\Bigl(\prod_i g_i\circ\phi_i\Bigr)-\prod_i U(g_i)\right|
 \ll tB^{4t}p^{-1/8}.
\]
For the parallelogram \((x,x-d,x-s,x-d-s)\) with \(d\ne0\), fix \(r=s/d\). Each independent affine image is a uniform placement of this same shape. Its contribution therefore multiplies. The \(d=0\) contribution is bounded by \(B^{4t}/p\). A telescoping product and Cauchy–Schwarz in \(r\) replace every \(Q_{g_i}\) by its mean with total error \(O(tB^{4t}p^{-1/8})\). The finite correction in each zeroth mode costs \(O(tB^{4t}/p)\).

## Fourier truncation and generic slopes

Keep the modes \(\Lambda_i=\{a:|\widehat f_i(a)|\ge\tau\}\) in a real trigonometric polynomial \(f_i^+\), and write \(f_i^-=f_i-f_i^+\). Taking
\[
\tau=\exp\{-10[tD+\log(10tM/(e\eta))]\}
\]
suffices below. Parseval gives \(|\Lambda_i|\le e^D/\tau^2\). All three functions are bounded by \(B=2e^D/\tau\), by Cauchy–Schwarz for the truncated Fourier sum. Their fourth Fourier moments are at most \(e^D\), since \(|\widehat f_i|\le1\). The remainder has fourth moment at most \(\tau^2e^D\).

Compare the products of \(f_i\) and of \(f_i^+\) by telescoping. Each of the \(t\) mixed products in their difference has a remainder factor, and therefore expected fourth Fourier moment at most
\[
 \tau^2e^{tD}+O(t B^{4t}p^{-1/8}).
\]
The fourth power of the maximum Fourier coefficient is bounded by this moment. Markov's inequality, the specified \(\tau\), and the growth condition give simultaneous sup-norm error at most \(e/2\) for the Fourier transforms of the two products with failure probability at most \(\eta/2\). Here the polynomial error times \(B^{4t}\), all inverse accuracies and the inverse failure probability is still \(p^{-1/8+o(1)}\).

For \(\lambda\in\prod_i\Lambda_i\) write \(L(\lambda)=\sum_i u_i\lambda_i\). Outside an event of probability
\[
 O\!\left(M^2\bigl(\textstyle\prod_i|\Lambda_i|\bigr)^2/(p-1)\right)
     =p^{-1+o(1)},
\]
every equality \(kL(\lambda)=lL(\gamma)\), \(1\le |k|,|l|\le M\), implies \(k\lambda_i=l\gamma_i\) in every coordinate. Indeed each possible nonzero vector provides at most one bad value of one slope after the other slopes are fixed. This includes injectivity of \(L\) on the product. The vector zero belongs to the product.

The Fourier transform of the truncated product at \(L(\lambda)\) is then exactly \(e_p(\sum_i b_i\lambda_i)\prod_i\widehat f_i(\lambda_i)\). It is zero at frequencies outside the image. Given \(\xi\ne0\), if some \(k_0\xi\) lies in the image, put \(\nu_i=\lambda_i/k_0\) for its unique preimage. The generic-slope condition identifies the unique preimage of every other detected \(k\xi\) with \((k\nu_i)_i\). If no such preimage exists at \(k\xi\), at least one original Fourier coefficient at \(k\nu_i\) is smaller than \(\tau\), since \(L((k\nu_i)_i)=k\xi\). The full product of those coefficients has modulus at most \(\tau\). At zero, the only preimage is zero. This proves the claimed simultaneous phase law and normalization.

## Interval extremizers and high-hit sifting

For a cyclic image of an interval extremizer \(S\subset[0,N)\) embedded at a prime \(p\asymp N\), \(2N\le p\), every affine arc of relative width \(\rho\) holds at most \(r_k(\lceil\rho p\rceil+1)\) points. An affine pullback is a cap and the tested arc straightens to an ordinary interval. Packing a cap of comparable short length in digit positions indexed by a progression-free cap on a length \(\asymp1/\rho\) range gives
\[
 \sup_{a\ne0,J:\ |J|\le \rho p}\Pr(aX\in J)
   \ll \rho\exp(O(\sqrt{\log(2/\rho)}))
\]
for uniform \(X\in S\) and \(1/p\le\rho\le1\). The same upper bound holds for any convolution containing such a one-dimensional marginal. A Fejér kernel of order \(M\gg1/\rho\) places a fixed positive mass inside a width-\(\rho\) neighborhood of zero. Convolving the indicator of the doubled arc with this kernel gives a constant-factor majorant for the original arc. Its Fourier norm is \(O(\log(2M))\). Hence, taking \(e\ll\rho/\log(2M)\), the random intersection inherits the displayed upper bound simultaneously for all phases. [Finite cap packing](Erdos142GeneralPacking.lean)

For a signed four-point incidence localized to a pair of sifted sets \(Y,Z\), discarding a bad-instance set of probability \(\eta\) removes at most \(\eta\) in raw Haar-normalized counts. The theorem therefore applies together with tensor amplification whenever \(\eta\) is smaller than the retained witness density. If the input exception fraction on \(Y\times Z\) is \(\delta\), the fraction failing at least one of \(t\) independent coordinates is at most \(t\delta\) under those conditioned pair laws. The finite sifting lemma permits this reduction in initial error at sample count \(\max(p_0,\lceil\log(4/\delta)/\varepsilon\rceil)\) for moment order \(p_0\) and threshold slack \(\varepsilon\). Tensoring then multiplies the original logarithmic sizes of the two auxiliary sets by \(t\). [Finite sifting with prescribed error](Erdos142Sifting.lean)

The second-moment bound on the number of pairs in an affine intersection also holds at each individual nonzero spacing $d$. Rotating every sampled slope by $d$ preserves its uniform law. Thus the expected squared error from the product of the input pair densities has the same bound at $d$ as at $1$. Sifting can control small pair counts without discarding every pair below a fixed threshold. If the $s$th moment of the pair count on $C\times D$ is at least $t^s$, the retained pair counts are positive and the mean of $(t/\mathrm{count})^s$ is at most four. Independence across the affine copies multiplies those inverse moments, giving a bound for failure of a lower cutoff on their product. [Single-spacing estimate](Erdos142AffineTensor.lean) · [Inverse moments after sifting](Erdos142Sifting.lean) · [Tensor estimate](Erdos142TensorSuperlevel.lean)

## A limit of low-rank phase tests

On the torus \(\mathbb T^m\) for odd \(m\), take \(A\) to be the strict majority set of the signs of \(\cos(2\pi x_j)\), of Haar measure \(1/2\). Let \(Y=Z\) be a product of fixed narrow arcs around zero. For any \(d\) independent integer character equations, Haar measure on each fiber leaves \(m-d\) chosen coordinates independent and uniform: choose a nonsingular \(d\)-column minor, then the map from those \(d\) remaining coordinates onto the constraint torus is surjective. The pinned coordinates can change the majority outcome only if the sum of the free \(m-d\) signs lies within \(d\) of zero. The central binomial estimate bounds this probability by \(O(d/\sqrt{m-d})\), uniformly in the chosen characters and their values.

For the normalized majority density, \(\widehat\mu_A(e_j)=(2/\pi)\binom{m-1}{(m-1)/2}/2^{m-1}\), since only a tie on the other coordinates lets the sign at \(j\) change membership. The normalized arc coefficients of \(Y\) at those same unit frequencies are bounded below by a fixed positive constant. Consequently
\[
\sum_\xi |\widehat\mu_A(\xi)|^2|\widehat\mu_Y(\xi)|^2\ge1+c
\]
for an absolute \(c>0\), even though every marginal of rank \(o(\sqrt m)\) is uniformly Haar up to \(o(1)\) in relative density. This example concerns a general four-point statistic. The all-length finite-field construction exhibiting a different obstruction for actual caps is in [Flat differences](Erdos142FlatDifferences.md).
