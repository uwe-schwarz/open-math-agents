# The direction volume of a progression inside a box

Let \(Q=[-1,1]^d\) carry uniform probability \(U\), with \(d\ge1\). Suppose that \(X+Z=2Y\) almost surely. Each point can have its own translate of \(Q\) as support. A common invertible linear change of variables permits arbitrary common widths and orientations. All logarithms below are natural.

## Relative entropy with a transcript of centers

Let \(C\) be a random transcript. Given \(C\), write \(c_X,c_Y,c_Z\) for the centers. Put \(x=X-c_X,\ y=Y-c_Y,\ z=Z-c_Z\). Suppose the conditional laws of \(x,y,z\) are absolutely continuous relative to \(U\), with relative entropies \(H_X,H_Y,H_Z\). Put \(H=H_X+H_Y+H_Z\) and \(\bar H=\mathbb EH\). Define the residual direction \(D=(z-x)/2\). There is an absolute constant \(K\) such that
\[
 \mathbb E(\|D\|^2\mid C)\le K\sqrt{dH}+2H .
\]
For \(0<\bar H\le d\), the conditional differential entropy satisfies
\[
 d\log 2-\mathrm h(D\mid C)
 \ \ge\ \frac d4\log(d/\bar H)-Kd. \tag{1}
\]
Singular conditional direction laws have differential entropy \(-\infty\). The same conclusion holds for \((Z-X)/2\) given \(C\), since the two differ by a translation known given \(C\).

Indeed, under \(U\), the squared norm is a sum of independent \([0,1]\)-valued variables with mean \(d/3\). Hoeffding's exponential-moment inequality and the relative entropy variational principle give
\[
  |\mathbb E(\|y\|^2\mid C)-d/3|\le\sqrt{dH_Y/2}.
\]
The same bound holds for each endpoint. For every unit vector \(v\), the centered scalar product \(\langle U,v\rangle\) has moment generating function at most \(\exp(t^2/2)\). It follows that \(\|\mathbb E(y\mid C)\|^2\le2H_Y\). With \(b=c_Y-(c_X+c_Z)/2\), the identity \((x+z)/2=y+b\) gives
\[
 \mathbb E(\|D\|^2\mid C)
 =\mathbb E((\|x\|^2+\|z\|^2)/2-\|y+b\|^2\mid C).
\]
Completing the square in \(b\) gives \(\mathbb E\|y+b\|^2\ge \mathbb E\|y\|^2-\|\mathbb Ey\|^2\) conditionally. This proves the second-moment bound. The isotropic Gaussian entropy bound at a given second moment and Jensen's inequality give
\[
 \mathrm h(D\mid C)\le\frac d2\log(2\pi e\,\mathbb E\|D\|^2/d).
\]
Since \(\mathbb E\sqrt H\le\sqrt{\bar H}\), this proves (1). If \(\bar H=0\) the residual direction vanishes almost surely. If \(\bar H>d\), then (1) still holds by the support bound \(\mathrm h(D\mid C)\le d\log 2\).

For steps of deterministic ranks \(d_i\ge1\) with arbitrary past transcripts, let \(a_i\) be the expected sum of the three current conditional marginal relative entropies. If \(\sum_i a_i\le h\), and \(d_*=\sum_i d_i\), summing (1) gives
\[
 \sum_i[d_i\log 2-\mathrm h(D_i\mid C_i)]
 \ \ge\ \frac{d_*}{4}\log(d_*/h)-K d_* .
\]
Here the log-sum inequality gives \(\sum_i d_i\log(d_i/a_i)\ge d_*\log(d_*/h)\). Thus even an amortized budget for conditional box densities incurs a direction entropy deficit of order \(h^6\log h\) when \(d_*\asymp h^6\).

The conditioning matters. For example, sample large random integer vectors \(C_0,V\) and an independent uniform \(U\in Q\). The three sites \(C_0-V+U,C_0+U,C_0+V+U\) lie in the indicated translated boxes and form an arithmetic progression. Each conditional relative entropy is zero, while the absolute direction \(V\) can have arbitrarily large discrete entropy. Counting many compatible center triples can recover direction entropy lost inside every individual chart.

## Typical volume and a matching construction

Suppose the three marginal densities are at most \(e^h\) times their respective translated uniform densities, \(0\le h\le d\), with deterministic centers. The second-moment bound and Markov's inequality put at least \(9/10\) of the half-step \((Z-X)/2\) inside a translated ball of radius \(K[d(h+1)]^{1/4}\). The unit-ball volume bound \(|B_2^d|^{1/d}\le K/\sqrt d\) shows that the ball's volume divided by \(|Q|\) is at most
\[
 \left[K\left(\frac{h+1}{d}\right)^{1/4}\right]^d. \tag{2}
\]

This exponent is attained up to absolute constants. Put \(s=\frac1{16}((h+1)/(d+1))^{1/4}\). Independently for each coordinate draw \(Y_i,J_i\) independently and uniformly on \([-1,1]\) and put
\[
 D_i=sJ_i(1-Y_i^2),\qquad X_i=Y_i-D_i,\qquad Z_i=Y_i+D_i .
\]
For \(|t|\le s\), the map \(y\mapsto y+t(1-y^2)\) is an increasing bijection fixing both endpoints. Its pushforward density relative to uniform is \((1-4tx+4t^2)^{-1/2}=1+2tx+O(t^2)\) uniformly. Averaging over \(t=sJ_i\) gives identical endpoint densities \(g(x)=1+O(s^2)\). As \(\int g\,dU_1=1\), one has \(\int g^2\,dU_1=1+O(s^4)\), where \(U_1\) is the one-dimensional uniform probability.

Each endpoint's product likelihood exceeds \(e^{K(h+1)}\) with probability at most \(1/100\), since its expectation under its own law is \((\int g^2\,dU_1)^d\le e^{Kds^4}\). Also \(\mathbb E[-\log(1-Y_i^2)]=2-2\log 2\). By Markov's inequality, \(\prod_i(1-Y_i^2)\ge e^{-100d}\) with probability exceeding \(99/100\). Condition the full progression on this midpoint event and both endpoint likelihood bounds. The retained mass exceeds \(9/10\), so all three conditioned marginals have likelihood at most \(e^{K(h+1)}\).

Given \(Y\), the direction is uniform on a rectangle of volume \((2s)^d\prod_i(1-Y_i^2)\). Dropping the endpoint restrictions and dividing by the retained mass shows that for every measurable \(S\),
\[
 \Pr(D\in S\mid\text{retained})
 \ \le\ \frac{|S|}{|Q|}\left[K\left(\frac d{h+1}\right)^{1/4}\right]^d .
\]

## A lattice form

The typical-volume upper bound holds for marginals dominated by \(e^h\) times uniform on translates of \(\{-m,\ldots,m\}^d\). Normalize by \(m\) and apply the same concentration proof with the grid's second moment in place of \(1/3\). Enclose half-step grid points in disjoint cubes of side \(1/(2m)\). The number of typical directions divided by \((2m+1)^d\) is at most
\[
 \left[K\left(\left(\frac{h+1}{d}\right)^{1/4}+\frac1m\right)\right]^d .
\]

A matching construction works when \(m\ge K((d+1)/(h+1))^{9/4}\). Set \(e=(h+1)/(100(d+1))\). Take \(Y\) uniform on the grid of mesh \(1/m\) in \([-1+e,1-e]\). Given \(Y=y\), choose the numerator of \(D\) uniformly on the integers between \(-\lfloor sm(1-y^2)\rfloor\) and \(\lfloor sm(1-y^2)\rfloor\). Use independent coordinates.

For a specified endpoint \(x\), contributing midpoint grid points satisfy \(|x-y|\le s(1-y^2)\) and \(|y|\le1-e\). These conditions define an interval by the monotonicity of \(y\mapsto y\pm s(1-y^2)\). On it \(1/[2s(1-y^2)]\) has supremum and total variation \(O(1/(se))\). The Riemann-sum error at mesh \(1/m\), including the boundary jumps, is \(O(1/(mse))\). Flooring the step radius changes the reciprocal conditional count by a relative factor at most \(1+O(1/(mse))\). Normalizing the midpoint count costs a factor \(1+O(e+1/m)\). Consequently the endpoint density relative to the full grid is bounded by \(g(x)+O(e+1/(mse))\). The derivative of \(g\) is uniformly bounded by the pushforward formula, so its squared density has grid-average error \(O(1/m)\). The one-coordinate endpoint second moment is at most \(1+O(s^4+e+1/(mse))\). The stated bound on \(m\) makes the product second moment at most \(e^{K(h+1)}\). The midpoint likelihood has the same bound.

The mean of \(-\log(1-y^2)\) on the restricted grid is bounded by an absolute constant, by integral comparison on each half-interval with endpoint error \(O(\log(1/e)/m)\). The preceding conditioning and rectangle-count argument now bounds each half-step atom by \((K/(sm))^d\). The map \(x\mapsto\sum_{i=0}^{d-1}x_i(8m+1)^i\) gives a proper integer progression in which midpoint relations are exactly the coordinatewise ones.

## Gaussian normalization and odd correlation moments

For a one-dimensional centered Gaussian density \(\gamma_R\) of standard deviation \(R\), consider \(G(t)=(f\circ f)(t)/\gamma_{\sqrt2 R}(t)\), where \(f\circ f\) is the ordinary autocorrelation. Its third moment under \(\gamma_{\sqrt2 R}\) has the sign of \(\int(f\circ f)(t)^3 e^{t^2/(2R^2)}\,dt\).

Take three narrow copies of an even nonnegative bump centered at \(-L,0,L\), with coefficients \(1,-2,1\), and let \(f\) be their sum. The five disjoint bumps of \(f\circ f\) have coefficients \(1,-4,6,-4,1\). The function \(f/\gamma_R\) has Gaussian mean zero and is bounded by one after rescaling. Set \(L^2/(2R^2)=\log 2\). As the bump widths tend to zero, the weighted cubic integral divided by the positive cubic integral of one autocorrelation bump tends to \(2\cdot16-2\cdot64\cdot2+216=-8\). Gaussian normalization can therefore produce a negative third moment. The Haar odd-moment positivity used in Roth bounds requires different justification under such a reference law. [Bloom and Sisask](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-s.pdf)

