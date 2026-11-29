# Packing affine triangles with centers in one progression

Fix a prime \(p\), a source \(S\subseteq\mathbb F_p\) of size \(s=\alpha p\), and a shape \(\lambda\notin\{0,1\}\). Use the simple 3-uniform hypergraph on \(S\) whose edges are the sets \(t+u\{0,1,\lambda\}\) for \(u\ne0\). Any two specified vertices have codegree at most six, by assigning two distinct roles. For a shape with trivial affine stabilizer, each edge has one parameterization, and its vertex degree is the sum of the three ordered role degrees after removing their diagonal cases. The nontrivial stabilizers occur among \(\{-1,2,1/2\}\) and the roots of \(\lambda^2-\lambda+1\). Alternatively one can divide by the order of the shape stabilizer. [Finite role-degree variance](Erdos142ShapeSpectrum.lean)

## A rank-one center menu

Suppose that along a sequence of such hypergraphs with \(s\to\infty\), there is a scale \(D>0\) for which

\[
 \sum_{x\in S}|d(x)-D|=o(sD).
\]

Choose an anchor \(a\notin\{0,1,\lambda\}\), and assign an edge \(t+u\{0,1,\lambda\}\) the center \(c=t+au\). If a shape has several parameterizations, fix one for each edge. For each \(x,c\) the number \(w_x(c)\) of incident edges with that center is at most three: the role of \(x\) determines \(u=(x-c)/(s_i-a)\), where \(s_i\) is one of \(0,1,\lambda\).

Take \(1\le R\le p\) and choose a uniformly random affine image \(I\) of \(\{0,\ldots,R-1\}\), with a nonzero common difference. Let \(D'=RD/p\to\infty\). Distinct center inclusion indicators have negative covariance, since the affine group acts transitively on distinct ordered pairs. The degree \(d_I(x)=\sum_{c\in I}w_x(c)\) satisfies

\[
 \mathbb E d_I(x)=R d(x)/p,\qquad
 \operatorname{Var}d_I(x)\le(R/p)\sum_c w_x(c)^2\le 3R d(x)/p.
\]

Cauchy–Schwarz and the assumed degree error give an \(I\) with \(\sum_x|d_I(x)-D'|=o(sD')\). For instance, when \(D\asymp s^2/p\), any \(R\) with \(R\alpha^2\to\infty\) suffices. This permits \(R=\alpha^{-2}p^{o(1)}\) when \(\alpha=p^{-o(1)}\).

Write \(\eta=\sum_x|d_I(x)-D'|/(sD')\). For a positive threshold \(b\to0\) with \(\eta/b\to0\), discard all edges at vertices of degree greater than \((1+b)D'\). Those vertices carry at most \((1+1/b)\eta sD'\) incidences. The remaining graph \(J\), retaining all \(s\) vertices, has \(3|E(J)|\ge(1-o(1))sD'\), maximum degree \(\Delta\le(1+o(1))D'\), and maximum codegree at most six.

To apply the regular form of the Pippenger–Spencer theorem, take \(3q\) copies of \(J\) indexed by \((i,j)\in\{0,1,2\}\times\mathbb F_q\), where \(q>\max(3,\Delta)\) is prime. For every original vertex \(v\), every integer \(0\le m<\Delta-d_J(v)\), and every \(b\in\mathbb F_q\), add the cross-copy triple \(\{(v,i,b+mi):i=0,1,2\}\). All vertices now have degree \(\Delta\). A pair of different copies of the same original vertex belongs to at most one added edge, since two distinct row indices determine the affine function. Added edges do not raise any original pair codegree. The regular completion has an edge coloring with at most \((1+o(1))\Delta\) colors. Restrict to the original edges of one copy. One color class covers at least \(3|E(J)|/((1+o(1))\Delta)=(1-o(1))s\) vertices. Its centers all belong to the one rank-one progression \(I\). This part uses the published edge-coloring theorem. [Alon–Yuster, Lemma 2.1](https://web.math.princeton.edu/~nalon/PDFS/ayhyper2.pdf)

For the original dense source, an exceptional-shape bound on the relative squared role-degree error yields the degree hypothesis by Cauchy–Schwarz. If that exceptional bound is \(O(\alpha^{-3}\delta^{-2})\) at relative error \(\delta\), choosing \(\delta\to0\) with \(\alpha^{-1},\delta^{-1}=p^{o(1)}\) discards only \(p^{o(1)}\) shapes. All-hypothesis conclusions concern each of the remaining shapes.

## Elementary matching proof for the unthinned triangles

If \(D^2/s\to\infty\), codegrees are bounded by a fixed \(K\), and the maximum and minimum degrees are \((1+o(1))D\), a direct second-moment argument gives a matching missing \(o(s)\) vertices. The following shows how to retain all three conditions in finitely many rounds for any fixed desired accuracy \(\varepsilon>0\). The role-variance hypothesis can provide uniform initial degrees: take a relative squared error with \(\delta^2 s=o(D)\), remove the \(o(D)\) vertices outside a slowly vanishing relative degree tolerance, and use the codegree bound to control the loss at every vertex left. For \(D\asymp\alpha s\), this strengthening still excludes only \(p^{o(1)}\) shapes.

At a round with degree scale \(D_j\), mark each edge independently with probability \(\gamma/D_j\). Retain the marked edges that intersect no other marked edge, and delete every vertex touched by a mark. The expected number of vertices deleted without coverage is \(O(\gamma^2 s_j)\), because a colliding pair of marked edges must share a vertex and the sum of squared degrees is \(O(s_j D_j^2)\).

Conditional on a vertex \(v\) surviving, the marks outside its incident edges remain independent. For \(e=\{v,u,w\}\), the indicator that \(e\) survives tests all marks meeting \(u\) or \(w\) outside the star of \(v\). This tests \(2D_j(1+O(\eta_j))+O(K)\) edges if the degree tolerance is \(\eta_j\). Its survival probability is \(1-2\gamma+O(\gamma\eta_j+\gamma^2+K\gamma/D_j)\). For two incident triples having no other common vertex, their two tests overlap in at most \(4K\) mark variables. Their covariance is \(O(K\gamma/D_j)\), by conditioning on those shared variables. Only \(O(KD_j)\) pairs of incident triples share another vertex. Hence the residual degree conditional on survival has variance \(O_K(D_j)\).

For a fixed positive tolerance \(\zeta\), the expected number of surviving vertices whose degree differs from its conditional expectation by more than \(\zeta D_j\) is \(O_K(s_j/(\zeta^2D_j))=o(D_j)\). Remove those vertices too. This changes the degree of any other vertex by at most \(K\) times the number removed, independently of its location. Vertex-survival indicators have pair covariance \(O(K\gamma/D_j)\) for the same reason, giving a residual vertex count below \((1-c\gamma)s_j\) with probability tending to one while \(s_j\) is a positive fraction of \(s\). Markov's inequality permits choosing the same round with \(O(\gamma^2s_j)\) collision waste and \(o(D_j)\) exceptional vertices.

Use \(D_{j+1}=(1-2\gamma)D_j\). The relative degree error grows by at most a factor \(1+O(\gamma)\) plus \(O(\gamma^2+\zeta)+o(1)\). After \(J=O(\gamma^{-1}\log(1/\varepsilon))\) rounds the multiplicative factor is at most a fixed power of \(1/\varepsilon\). Choose \(\gamma\) sufficiently small as a power of \(\varepsilon\), then choose \(\zeta\) and the initial error sufficiently small. The degree error remains less than \(1/10\), each \(D_j\) remains a fixed positive fraction of \(D\), and the process stops with at most \(\varepsilon s\) surviving vertices. The collision waste totals \(O(\gamma s)\) by geometric decay. The other removed vertices total \(o(s)\) since the number of rounds is fixed for this \(\varepsilon\).

## What the centers synchronize

On a matched triangle with chart positions \(s_0=0,s_1=1,s_2=\lambda\), the cycle of its vertices acts on role \(i\) by multiplication about its assigned center with multiplier \((s_{i+1}-a)/(s_i-a)\), reading indices modulo three. In particular \(\lambda=1+g\), \(a=1/(1-g)\) give multipliers \(g,g,g^{-2}\) whenever the three positions are distinct. All center translations lie in one short progression. Different triangles may use different centers. In fact for a group \(H\) of \(h\) nonzero scalars, a random center \(c\) gives at most \((h-1)(s-1)/p\) expected fraction of \(x\in S\) with a second source vertex in \(c+H(x-c)\). For fixed distinct \(x,y\) and \(g\ne1\), the equation \(y=c+g(x-c)\) determines exactly one center.

A common center progression and good degrees for several shapes also permit gluing a finite triangle tree, with each new triple sharing a single specified vertex with earlier triples, whenever the retained hypergraphs have enough minimum degree. If \(v\) is the shared vertex and there are \(t\) used vertices, at most \(Kt\) choices at \(v\) meet a second used vertex. Thus a minimum vertex degree greater than \(Kt\) suffices at that stage. A further triple sharing two prescribed vertices may have at most its codegree worth of possible extensions. Its existence requires additional incidence information.

## One common multiplier for geometric patterns

Fix an integer \(t\ge3\) and put \(\alpha=|S|/p\). For \(g\in\mathbb F_p\) define
\[
F_S(g)=\mathbb E_{x\in\mathbb F_p,\ u\in\mathbb F_p^\times}
       \prod_{j=0}^{t-1}1_S(x+ug^j).
\]
There is a constant \(c_t>0\) such that
\[
\mathbb E_g (F_S(g)-\alpha^t)^2=O_t(p^{-c_t}).
\]
To prove the mean estimate, fix \(u\ne0\), divide the source by \(u\), translate the base coordinate by 1, and apply the polynomial counting theorem to \(P_j(y)=(1+y)^j-1\) for \(1\le j<t\). These polynomials have zero constant term and distinct positive degrees. The counting error is uniform over all sources. [Peluse, Theorem 1.1](https://arxiv.org/pdf/1802.02200)

For the second moment take a uniform affine map \(L(z)=az+b\), with \(a\ne0\). Conditional on one placement \((x,u)\), its image \((ax+b,au)\) is a second independent uniform placement. Consequently \(F_S(g)^2=\mathbb E_L F_{S\cap L^{-1}S}(g)\) for every \(g\). Write \(\beta_L=|S\cap L^{-1}S|/p\). Two-transitivity gives \(\mathbb E_L\beta_L=\alpha^2\) and \(\operatorname{Var}_L\beta_L\le1/p\), by the variance bound for sampling without replacement. Taylor's formula on the unit interval gives \(\mathbb E_L\beta_L^t=\alpha^{2t}+O_t(1/p)\). Applying the uniform mean estimate to each overlap proves the assertion.

For \(\alpha=p^{-o(1)}\), all except \(O_t(p^{1-c_t}\alpha^{-2t})\) multipliers therefore have \(F_S(g)\ge\alpha^t/2\). This gives the same multiplier for any prescribed family of \(p^{o(1)}\) such sources after discarding the union of their exceptional sets. For an admissible \(g\) of order at least \(t\), one center \(x\) has at least \((p-1)\alpha^t/2\) starting values \(u\) with \(x+ug^j\in S\) throughout \(0\le j<t\). A greedy selection of pairwise disjoint segments in the cycles of multiplication by \(g\) retains at least a \(1/(2t-1)\) proportion of those starting values. This supplies an almost invariant subset of one translate of \(S\) with escape probability at most \(1/t\).

## Four-point geometric transport with prescribed middle roles

There is a stronger conclusion for four sites. Write \(s=|S|\) and suppose \(\alpha=s/p=p^{-o(1)}\). For all but \(p^{3/4+o(1)}\) common multipliers \(g\), there is a permutation of \(S\) whose edges at \((1-o(1))s\) sites are the middle edges of genuine four-point geometric orbits in \(S\). Both outer sites use the same center as the matched edge. All centers lie in one arithmetic progression of length \(R\), where \(R\alpha^3\to\infty\) suffices. Outer sites can serve more than one matched edge.

For a fixed root \(v\) in the second role write the four points as \(v-d,v,v+gd,v+g(1+g)d\) with \(d\ne0\). Define the normalized middle degree
\[
d_g(v)=\mathbb E_{d\ne0}1_S(v-d)1_S(v+gd)1_S(v+g(1+g)d).
\]
As \(g,d\) independently range over the nonzero field elements the displacements \(x=-d\) and \(y=gd\) independently range over those elements as well. The last displacement is \(z=y-y^2/x\). Write \(w=1/x\) and \(T_y(w)=y-y^2w\).

For three arbitrary subsets \(X,Y,Z\) of densities \(\beta_X,\beta_Y,\beta_Z\), these rational triples satisfy
\[
\mathbb E_{x,y\ne0}1_X(x)1_Y(y)1_Z(y-y^2/x)
  =\beta_X\beta_Y\beta_Z+O(p^{-1/4}).
\]
Here is a proof using the affine group. Take \(f=1_Z-\beta_Z\), and put \(U=\{x^{-1}:x\in X\setminus\{0\}\}\). After Cauchy–Schwarz in \(w\), the square of the unnormalized centered count is bounded by
\[
 |U|\sum_{u,v\in Y\setminus\{0\}}\sum_w f(T_uw)f(T_vw).
\]
Diagonal terms sum to at most \(p\sum_z f(z)^2\). For \(r=u/v\), the quotient \(T_u T_v^{-1}\) has slope \(r^2\) and intercept \(u(1-r)\). Off the diagonal, a given slope permits at most two ratios, and the intercept determines \(u\) for each ratio. Thus the off-diagonal contribution is bounded by \(2\sum_{a,b}|\sum_z f(z)f(az+b)|\). Orthogonality gives
\[
\sum_{a,b}\left|\sum_z f(z)f(az+b)\right|^2
 =p\left(\sum_z f(z)^2\right)^2.
\]
Indeed, when the two summation sites differ their affine images range independently over the field, and the mean of \(f\) is zero. A second Cauchy–Schwarz bounds the off-diagonal contribution by \(2p^{3/2}\sum_z f(z)^2\). Since \(|U|,\sum f^2\le p\), the centered discrepancy is \(O(p^{7/4})\) before division by \((p-1)^2\). Omitting a zero from either of two sets changes the normalized product main term by \(O(1/p)\).

Apply this estimate first to the three translated source sets at each \(v\). It gives \(\mathbb E_g d_g(v)=\alpha^3+O(p^{-1/4})\) uniformly in \(v\). For the square of the degree, write the second displacement parameter as \(d'=rd\) and define
\[
 B_{v,r}=\{z:v+z\in S,\ v+rz\in S\}.
\]
The same rational count in this overlap gives
\[
 \mathbb E_{v,g}d_g(v)^2
   =\mathbb E_{v,\ r\ne0}(|B_{v,r}|/p)^3+O(p^{-1/4})
   =\alpha^6+O(p^{-1/4}).
\]
For the last equality use the affine map \(z\mapsto rz+(1-r)v\). At every \(r\ne1\), varying \(v\) makes its intercept uniform. The contribution from slopes \(r=1\) changes the mean by \(O(1/p)\). The preceding affine overlap variance and the bounded second derivative of \(x^3\) now apply. In particular \(\mathbb E_{g,v}(d_g(v)-\alpha^3)^2=O(p^{-1/4})\). Reversing the orbit interchanges the two middle roles and sends \(g\) to its inverse, yielding the same bound for the incoming degree.

Discard multipliers of order below four and those for which the sum of the two mean relative squared degree errors on \(v\in S\) exceeds \(\delta^2\). This removes at most \(O(1+p^{3/4}/(\delta^2\alpha^7))\) multipliers. The bipartite graph on two copies of \(S\) has an edge \(v\to w\) precisely when \(v,w\) are the second and third sites of such an orbit. Each has a unique center \((w-gv)/(1-g)\), and at any vertex different incident edges have different centers. The unthinned degree target is \(D=(p-1)\alpha^3\). Use a random affine image of an interval of size \(R\) for the center restriction. Its sampled degrees have means \(R d(v)/p\) and variances at most \(R d(v)/p\). Summing over the two roles, some center progression therefore has combined squared degree error
\[
 O\!\left(s\bigl[(RD/p)^2\delta^2+RD/p\bigr]\right)
\]
about the target \(RD/p\), since the mean original degree is at most \((1+\delta)D\). The quantitative Hall bound then gives a permutation with at most \(O((\delta+(R\alpha^3)^{-1/2})s)\) unsupported edges. The same argument controls any prescribed finite family of good multipliers with a common progression by adding their squared discrepancies and increasing the sampling budget accordingly. [Center sampling](Erdos142ProgressionCenters.lean) and [quantitative Hall bound](Erdos142BipartiteTransport.lean)
