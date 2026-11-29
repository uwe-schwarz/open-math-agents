# Caps with a nearly uniform difference distribution

Fix \(k\ge3\), let \(p\) tend to infinity through the primes, and write
\[
D=\log(p/r_k(\lfloor p/2\rfloor)).
\]
There are cyclic \(k\)-progression-free sets \(A\subset\mathbb F_p\) with
\[
\log(p/|A|)\le D+O(D/(\log D)^3),\qquad
D_{\rm KL}(\mathcal L(X-X')\Vert U_p)\le D^{-1/10+o(1)}.
\]
Here \(X,X'\) are independent uniform elements of \(A\) and \(U_p\) is uniform on the field. The comparison with the interval extremum is logarithmic. All constants in the construction can be absolute once \(D\) is sufficiently large. Szemerédi's theorem gives \(D\to\infty\) and Behrend's construction gives \(D=O(\sqrt{\log p})\). An interval extremizer in the lower half of the field gives the initial cyclic cap. Indeed, a modular progression in that half has all consecutive midpoint identities over the integers.

Write \(R_A(d)=p|A\cap(A+d)|/|A|^2\). Under the uniform difference law \(U_p\), this is the probability density of \(X-X'\). For every fixed \(\varepsilon>0\),
\[
\Pr(R_A(X-X')\ge1+\varepsilon)\le(1+1/\varepsilon)\sqrt{D_{\rm KL}/2}.
\]
On the event at left, the difference between its source and uniform probabilities is at least \(\varepsilon/(1+\varepsilon)\) times its source probability. Pinsker's inequality gives the display. Thus taking both members of a popular-difference rectangle equal to this actual cap fails at any fixed relative threshold.

## Labels and phase intervals

Choose a prime \(q\asymp\sqrt D/(\log D)^2\) by Bertrand's postulate. Use all \(h=q^3\) points of \(\mathbb F_q^3\) as labels and its affine lines as phase coordinates. Each label is incident with \(d=q^2+q+1\) lines, and the number of lines is \(v=q^2d\). Two distinct labels lie on exactly one common line.

On each line assign its \(q\) labels distinct integer colors from a three-term-progression-free subset of \([0,M)\), with \(M\le3q^{\log_2 3}\). Words with ternary digits zero and one provide such a subset: the midpoint equation is carry-free and each digit triple is constant. Set \(w=q^{-11/5}\) and \(L=\lfloor wp/(4M)\rfloor\). For a label on a line use the interval of radius \(\lfloor L/12\rfloor\) around \(L\) times its color in \(\mathbb F_p\). Its density is \(\rho\asymp w/M\). For a label outside that line use the complement of the interval of radius \(\lceil2wp\rceil\) around zero. Write \(u=O(w)\) for the excluded density. All labels have product-cell density \(\Delta=\rho^d(1-u)^{v-d}\) and
\[
\log(1/\Delta)=O(q^2\log q).
\]

A mixed three-term progression has distinct labels at its center and at one endpoint. Their common line sees two different colors. If the third point is inactive there, its required phase lies in the excluded interval, since it is twice the center phase minus the endpoint phase. If it is active, the three colors satisfy the exact integer midpoint equation: each perturbation is at most \(L/12\), while nonzero color discrepancies are multiples of \(L\). The color set excludes that event. A nonconstant label word on a longer progression has a nonconstant consecutive triple. Cells of different labels are disjoint because their common line assigns them disjoint intervals.

## Distribution in the product of phase coordinates

Use normalized counting measure and denote by \(k_{ij,s}\) the difference density for the two one-dimensional masks of labels \(i,j\) at line \(s\). For a uniform point in each product cell, independence makes their difference density the product of these kernels.

For \(i\ne j\) the single coordinate \(s(i,j)\) active for both points gives a triangular kernel bounded by \(1/\rho\). At each coordinate active for exactly one point the kernel is at most \((1-u)^{-1}\), so its relative entropy is \(O(u)\). At an inactive coordinate for both labels, let \(J\) be the excluded interval. The kernel equals
\[
1+\frac{|J\cap(J+t)|/p-u^2}{(1-u)^2}.
\]
Its chi-squared divergence is \(O(u^3)\), since the overlap has mean \(u^2\) and is bounded by \(u\). Its relative entropy is bounded by its chi-squared divergence.

Let \(P_{ij}\) be the full difference law for distinct labels and let \(Q_{ij}\) retain only the shared coordinate's kernel, with all other coordinates uniform. Additivity of entropy gives
\[
D_{\rm KL}(P_{ij}\Vert Q_{ij})\ll d w+v w^3.
\]
Let \(P,Q\) be the equal-weight mixtures over distinct ordered labels. Joint convexity gives the same bound for \(D_{\rm KL}(P\Vert Q)\). The shared line is uniform over the \(v\) lines because each line has the same \(q(q-1)\) ordered distinct pairs. The density of \(Q\) is therefore an average of \(v\) independent one-coordinate functions, each of mean one and bounded by \(1/\rho\). Thus \(\int Q^2\le1+1/(v\rho)\). The entropy variational inequality applied to \(\log Q\) gives
\[
D_{\rm KL}(P\Vert U)\le2D_{\rm KL}(P\Vert Q)+\log\int Q^2
   \ll d w+v w^3+1/(v\rho).
\]
Indeed \(\mathbb E_P\log Q\le D_{\rm KL}(P\Vert Q)+\log\mathbb E_Q Q\). The bound is \(O(q^{-1/5})\) because \(2-1/5-\log_2 3>1/5\).

## Specialization to one cyclic prime field

Choose independent nonzero frequencies \(\lambda_s\in\mathbb F_p\) and let the phase at \(s\) of a physical point \(x\) be \(\lambda_s x\). Write \(G_i\) for the resulting physical cell, \(f_{is}\) for each mask normalized to mean one, and \(g_i(x)=\prod_s f_{is}(\lambda_s x)\). The preceding AP exclusion holds pointwise on these cells.

For functions \(H_s\) on the field, let \(\|H_s\|_{\mathcal A}=\sum_k|\widehat H_s(k)|\) with normalized Fourier transform. Expanding the product gives
\[
\mathbb E_\lambda\left|\mathbb E_x\prod_s H_s(\lambda_s x)-\prod_s\mathbb E H_s\right|
 \le(p-1)^{-1}\prod_s\|H_s\|_{\mathcal A}.
\]
Each nonzero coefficient vector contributes only if its scalar product with the chosen frequencies vanishes, an event of probability at most \(1/(p-1)\). The same reasoning applied to two Fourier expansions gives the stronger comparison
\[
\mathbb E_\lambda\left\|g_i\circ g_j-
              \prod_s k_{ij,s}(\lambda_s\cdot)\right\|_\infty
 \le(p-1)^{-1}\prod_s\|f_{is}\|_{\mathcal A}\|f_{js}\|_{\mathcal A}.
\]
Here \((f\circ g)(t)=\mathbb E_x f(x)g(x-t)\). Equal coefficient vectors in the expansion give the displayed product exactly. Each unequal pair has an accidental scalar-product equality with probability at most \(1/(p-1)\).

All the norm products in these two estimates are \(p^{o(1)}\). A discrete function with \(O(1)\) monotone pieces has Fourier norm at most \(O(\log p)\) times its sup norm, by summation by parts and the interval kernel estimate. The masks, their difference kernels and the functions \(k\log k\) each have boundedly many such pieces, with \(0\log0=0\). For a given pair, only one both-active kernel costs a factor \(O(\rho^{-1})\), and there are only \(d\) active factors for each individual mask. The resulting logarithmic norm bound is \(O(v\log\log p+d\log(1/\rho))=o(\log p)\); this holds over the entire allowed range \(D=O(\sqrt{\log p})\).

For clarity, apply the first comparison to cell masses and to all products of pair kernels with one ordinary factor replaced by \(k\log k\) at a nonshared coordinate. Also apply it to the products of the two one-coordinate functions used to compute \(\int Q^2\), including their squares. There are only \(p^{o(1)}\) such comparisons and ordered label pairs. Markov's inequality and a union bound choose frequencies for which each integrated error and each pair's convolution error above is at most \(p^{-1/3}\). In particular \(|G_i|/p=(1+O(p^{-1/3}))\Delta\).

The product of the kernels at those physical frequencies has mass \(1+O(p^{-1/3})\). Normalize it to a probability law. Its relative entropy against the shared-coordinate kernel can be calculated by summing the indicated \(k\log k\) integrals over the nonshared coordinates and subtracting the logarithm of the normalizing mass. Thus it satisfies the product-space bound up to \(p^{-1/3+o(1)}\). Each shared-coordinate reference already has mass one, since \(\lambda_s\ne0\), and the bound on \(\int Q^2\) transfers as well. The actual normalized guard difference law differs from this product law in total variation by \(p^{-1/3+o(1)}\). On an alphabet of size \(p\), a total variation error \(e\) changes entropy by at most \(e\log p-e\log e-(1-e)\log(1-e)\), by coupling and conditioning on agreement. This proves the same bound on relative entropy to the uniform field measure for the cyclic mixture of distinct label pairs.

## Sampling the cap in each cell

Take an interval extremizer \(S\) of cardinality \(p e^{-D}\) and independent uniform invertible affine maps \(\phi_i\) on the field. Retain \(B_i=G_i\cap\phi_i^{-1} S\). These sets are disjoint. Their union is a cyclic \(k\)-cap by the guard and by the original cap property of \(S\).

Write \(a=e^{-D}\). For \(i\ne j\) and any fixed \(t\), the unnormalized count \(|B_i\cap(B_j+t)|\) has mean \(a^2|G_i\cap(G_j+t)|\) and variance at most \(p\). To verify the variance, indicators of two distinct tested sites in one affine sample have nonpositive covariance by sampling without replacement. Different labels use independent affine maps, so the products of their two indicators also have nonpositive covariance across distinct tested pairs. The same argument gives variance at most \(p\) for each individual cell count. Summing the mean-square bounds in normalized counting measure over \(t\), then using Markov and a union bound over \(i,j\), provides all cell sizes \((1+O(p^{-1/4+o(1)}))a\Delta p\) and total variation errors \(O(p^{-1/4+o(1)})\) for normalized different-label difference laws compared to the guard laws. Here \((a\Delta)^{-1}=p^{o(1)}\). The corresponding entropy errors vanish at a negative power of \(p\), and the label probabilities can be replaced by equal weights with the same accuracy.

Same-label pairs have total weight \((1+o(1))/h\) under independent uniform sampling from \(A=\bigcup_i B_i\). Their conditional difference laws have relative entropy at most \(\log(p/|B_i|)=D+O(q^2\log q)\), since each further independent convolution reduces relative entropy to Haar. The final bound by convexity is
\[
D_{\rm KL}(\mathcal L(X-X')\Vert U_p)
  \ll q^{-1/5}+\frac{D+q^2\log q}{q^3}+p^{-1/4+o(1)}
  \le D^{-1/10+o(1)}.
\]
The size follows from \(h(1+o(1))a\Delta p\). The construction uses ordinary prime-field sets and compares them with the actual interval extremum. It leaves the possibility of stronger constraints at cardinality ratio tending to one.

## Uniformity over every nonzero multiplier

The construction can be chosen so the same entropy bound holds for \(X+\lambda X'\) simultaneously for every \(\lambda\ne0\). Changing the sign of \(\lambda\) permits using differences throughout. The following finite-frequency argument makes the quantifier over all field slopes possible.

Replace each coordinate's raw interval indicator, including the inactive complement which is also a cyclic interval, by a nonnegative trigonometric majorant of degree \(K=\operatorname{poly}(v,1/\rho,\log p)\) and relative mass at most \(1+\epsilon\), where \(\epsilon=1/[v(\log p)^3]\). To construct it, expand each boundary by width \(b\asymp\rho\epsilon\), convolve with the normalized discrete Fejér kernel, and divide by \(1-O(1/(Kb))\). The tail bound follows from \(F_K(x)\ll\min(K,1/(K\|x/p\|^2))\). Take \(K\gg 1/(b\epsilon)\); rounding the widths by a field site is negligible. After normalizing to mean one the majorant is a Fejér-smoothed uniform law on an expanded interval. The physical product of the majorants has mass exactly one for the generic frequencies chosen below. The original physical cell, when normalized, differs from this law by arbitrarily small total variation \(O((\log p)^{-3})\) once its mass comparison proved above is imposed. The power 3 in the relative error can be increased by any fixed constant in order to retain the stated rate after applying entropy continuity.

For \(n\in[-4K,4K]^v\) let \(L(n)=\sum_s n_s\lambda_s\). Choose the coordinate frequencies so \(L\) is injective on this cube, and so whenever \(L(b)L(c)=L(d)L(a)\) for four such vectors, the corresponding polynomial in the independent coordinate-frequency variables is identically zero. For a nonzero polynomial of degree at most two, conditioning successively or using the elementary Schwartz–Zippel bound gives failure probability \(O(1/p)\). The number of tests is \((O(K))^{4v}=p^{o(1)}\). These requirements can be imposed together with the original mass bounds.

Write \(C=[-K,K]^v\). For any multiplier \(\lambda\ne0\), consider nonzero pairs \(b,a\in C\) with \(L(b)=\lambda L(a)\).
If one of these pairs is proportional as field vectors, then all pairs satisfy \(b=\lambda a\) coordinatewise, by the polynomial-identity property. Otherwise, fix one detected pair \((\mu,\nu)\). All detected pairs have the form \((c\mu,c\nu)\). Indeed the linear polynomials associated to \(\mu,\nu\) are relatively prime, and comparing both sides of the quadratic polynomial identity forces each new linear form to be a scalar multiple of the old one, with the same scalar. If no such pair is detected, the smooth difference law considered below is exactly uniform.

In the coordinatewise case, expand the Fourier coefficients of the physical difference of two independently drawn smoothed cells. For every physical frequency there is at most one representation from each cell. A match between cells holds exactly when the two coefficient vectors have ratio \(\lambda\) coordinatewise. Thus the physical difference density is exactly the pullback of the product of the coordinate difference kernels. The second moment of a mixture of these products also transfers exactly, by injectivity on the larger frequency cube. The local bounds hold uniformly in \(\lambda\): each both-active kernel is bounded by \(O(1/\rho)\), each active/inactive kernel is bounded by \(1+O(w)\), and the inactive/inactive kernel has supremum \(1+O(w)\) and second moment \(1+O(w^3)\). In the last assertion the overlap of two excluded intervals after arbitrary dilation still has mean \(O(w^2)\) and supremum \(O(w)\), and convolution with the two Fejér noises contracts the second moment. 

Remove all active/inactive factors in an upper bound on the squared mixture density, at multiplicative cost \((1+O(w))^{4d}\). In the expansion indexed by two ordered distinct-label pairs, two different shared lines give one active/active kernel each, whose other factor is either absent or bounded by \(1+O(w)\). Equal shared lines give a product integral at most \(O(1/\rho)\). At all other coordinates Cauchy–Schwarz bounds the factor by \(1+O(w^3)\). Equal shared lines occur in precisely a \(1/v\) fraction of pair comparisons. The mixture's second moment is at most \(1+O(dw+v w^3+1/(v\rho))\). Its relative entropy is even smaller.

In the remaining case with detected pair \((\mu,\nu)\), the entire smooth difference density is a one-dimensional convolution. In product coordinates take the marginal of the first cell on one linear form \(\nu\cdot x\) and that of the second on \(\mu\cdot x\), and relabel the output by the nonzero field frequency \(L(\nu)\). Their Fourier coefficient at mode \(c\) is the product of the marginal coefficients at \(c\), necessarily zero if either required coefficient vector is outside \(C\). The preceding classification proves equality at each physical frequency. In this description, each marginal is itself the convolution of its nonzero-coordinate marginal laws. If its vector uses a coordinate inactive for that label, its density is consequently at most \(1+O(w)\). For any fixed nonzero vector, at most \(q\) labels have all its supported coordinates active, since even one coordinate is a line containing only \(q\) points. Thus at most \(q^2\) ordered label pairs lack either bound. Their convolution has density at most \(O(1/\rho)\) by choosing any nonzero coordinate of the vector. Convexity bounds the relative entropy of the distinct-label mixture by \(O(w+(q/h)^2\log(1/\rho))\). Consequently the deterministic guard mixture obeys the required entropy bound for every multiplier.

Finally, conditional on these guards, sample the source independently in each label. Fix \(\lambda\) and a distinct-label pair \((i,j)\). The earlier two-site variance proof still applies after dilation. The probability that its sampled cross distribution deviates from the guard cross distribution by more than \((\log p)^{-C}\) in total variation is \(p^{-1+o(1)}\) by its mean-square bound and by the same estimate for the two cell masses. Take any fixed sufficiently large \(C\), and impose the cell masses simultaneously as before. Bad events for vertex-disjoint label pairs are independent. A union bound over \(p h^4\) choices makes it possible to have no two disjoint bad pairs for any slope. For each slope, every bad pair must then meet the two labels of some one bad pair, so their total weight is \(O(1/h)\). Every sampled pair distribution has relative entropy at most \(D+O(q^2\log q)\). Removing a fraction \(e=O(1/h)\) of components from the guard mixture can increase its good components' weighted divergence by at most the binary entropy \(-e\log e-(1-e)\log(1-e)\), by the entropy chain rule for the good/bad label. On the good components entropy continuity accounts for the sampled variation error. This recovers the stated rate for all \(p-1\) slopes at once, with the same exactly progression-free set.
