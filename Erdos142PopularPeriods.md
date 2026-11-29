# Shifts that preserve many points of a progression-free set

Let \(A\) be a nonempty subset of a prime cyclic group of order \(p\) with no nonconstant \(k\)-term arithmetic progression. Write \(a=|A|\), \(\phi(h)=|\{x\in A:x+h\in A\}|/a\), and \(P_\eta=\{h:\phi(h)\ge\eta\}\). For fixed \(k\ge3\) and \(\eta>0\), there is an integer \(L=L(k,\eta)\) such that
\[
       \eta^2 |P_\eta|^L\le 2p^{L-1}\qquad (p\ge L).
\]
In particular the same fixed power saving applies to every cyclic cap at each sufficiently large prime. An integer cap in \([0,N)\) gives a cyclic cap under reduction modulo any prime \(p\ge2N\). Consecutive midpoint equations then lift from the field to the integers because the two sums lie in \([0,2N)\). [Finite inequality and fixed exponent](Erdos142PopularPeriods.lean) · [Lifting midpoint equations](Erdos142DefectPatterns.lean)

## Common differences of popular shifts

Fix \(L\le p\). Suppose \(T\subset\mathbb F_p\) and for each \(0\le j<L\) there is a \(b_j\) such that \(b_j+jT\subset P_\eta\). For \(t,u\) independent and uniform in \(T\), Cauchy–Schwarz applied to the indicators of \(x+b_j+jt\in A\) for \(x\in A\) gives \(\mathbb E\phi(j(t-u))\ge\eta^2\). For \(t\ne u\), the sum over \(j\) of these overlaps is at most \(r_k(L)\), since any translated progression of length \(L\) contains at most that many sites of \(A\). For \(t=u\), the sum is \(L\). Hence
\[
       (L\eta^2-r_k(L))|T|\le L-r_k(L).
\]
For \(S\subset P_\eta\) and any \(U\subseteq\mathbb F_p\), apply this to the fibers of \((v,t)\mapsto(v_j-jt)_{j<L}\) on \(S^L\times U\). It gives
\[
       (L\eta^2-r_k(L)) |S|^L |U|
       \le (L-r_k(L))\prod_{j<L}|S-j\cdot U|,
\]
where \(j\cdot U\) denotes elementwise dilation. Taking \(U=\mathbb F_p\) proves the claimed estimate once \(r_k(L)/L\le\eta^2/2\). Taking \(U=S\) and applying Plünnecke's inequality shows that every nonempty \(S\subset P_\eta\) satisfies \(|S+S|/|S|\gg_{k,\eta}|S|^{2/(L(L+1))}\). [Fiber count and hereditary doubling estimate](Erdos142PopularPeriods.lean)

## Averages on Boolean cubes

For any nonzero directions \(h_1,\ldots,h_m\), any offset \(b\), and independent fair bits \(\varepsilon_i\), one has
\[
    \mathbb E\,\phi\!\left(b+\sum_i\varepsilon_i h_i\right)
      \le \frac{r_k(L)}{L}+\frac{2L}{\sqrt m}
      \qquad(1\le L\le p,\ m>0).
\]
Coincident sums have their full sampling multiplicities. In particular the probability of landing in \(P_\eta\) is bounded by the displayed right hand side divided by \(\eta\). For every fixed \(\eta,k\), it tends uniformly to zero as both \(p,m\to\infty\). [Kernel-checked cube bound](Erdos142CubePeriods.lean)

Put \(T_h f(x)=(f(x)+f(x+h))/2\) and \(\Delta_h f(x)=f(x+h)-f(x)\). With counting measure, the parallelogram identity gives \(\|\Delta_h f\|_2^2+4\|T_h f\|_2^2=4\|f\|_2^2\). The commuting averages are contractions. For \(g=T_{h_m}\cdots T_{h_1}1_A\), telescoping therefore gives \(\sum_i\|\Delta_{h_i}g\|_2^2\le4a\). Some listed direction \(d\) satisfies \(\|\Delta_dg\|_2\le2\sqrt{a/m}\). When tested on a translate of \(A\), moving \(g\) by \(jd\) changes its sum by at most \(2ja/\sqrt m\). The average over \(0\le j<L\) of these translated sums is at most \(a r_k(L)/L\), by progression-freeness at every starting point. This gives the estimate.

These statements concern the self-overlap of one cap. Whether a cap near the true maximum can have \(p^\beta\) popular shifts for a fixed \(0<\beta<1-1/L\) remains unresolved here. The results also leave the all-length asymptotic for \(r_k(N)\) open.

## Complete runs and enlarged boxes

Put \(L=k-1\ge2\). Let \(h_1,\ldots,h_m\) be nonzero elements of an abelian group. Suppose that for every \(b\in B\), all points \(b+\sum_i u_i h_i\) with \(0\le u_i<L\) belong to a set with no nonconstant \(k\)-term progression. Then all the points given by \(b\in B\) and \(0\le u_i\le L\) have distinct representations. In a finite group this gives \(|B|(L+1)^m\le |G|\). [Enlarged-box injection](Erdos142BoxPacking.lean)

To prove this, write \(\pi d=\sum d_i h_i\). Two coincident enlarged words give a relation \(b+\pi d=c\) with \(|d_i|\le L\). Activate every coordinate with \(|d_i|=L\), giving it slope \(s_i=\operatorname{sign}(d_i)\). Set the other slopes to zero. Start each positive active coordinate at zero, each negative active coordinate at \(L-1\), and each inactive coordinate at \(\max(d_i,0)\). For the resulting vector \(v\), the words \(v+js\) for \(0\le j<L\) and the word \(v+Ls-d\) lie in the original box. With bases \(b\) for the first \(L\) words and \(c\) for the last, their images form a progression with step \(\pi s\), so \(\pi s=0\). A relation with all \(|d_i|<L\) allows any single nonzero coordinate to be activated in the same argument, which would force its axis to vanish. Applied first to \(s\), whose coordinates have absolute value at most one, this excludes boundary differences in \(d\). Applied to \(d\), it shows the two words and bases coincide.

For a three-term-free set, take one direction from each pair \(\{h,-h\}\) with \(\phi(h)=1/2\). The partner pairs in distinct directions assemble into disjoint Boolean cubes. Consequently \(3^m a\le 2^m |G|\). Even if at most \(v\) sites lack a partner in each direction, one has \(3^m a\le 2^m|G|+3^m v\sum_{i<m}6^i\). For four-term-free sets, two directions with \(\phi(h)=2/3\) have compatible runs of three sites. Iteration gives \(4^m a\le 3^m |G|\). These finite-group statements assume no chosen direction is its own negative, as holds in a group of odd prime order. [Three-term packing and error term](Erdos142TernaryPacking.lean) · [Four-term compatibility](Erdos142RunCompatibility.lean) · [Four-term packing](Erdos142RunDecomposition.lean)

At arbitrary \(k\), suppose every point of an integer cap \(A\subset[0,N)\) lies in a run of \(L\) sites at every spacing \(h\in H\). If \(h>(L-1)\sum_{g\in H,\ g<h}g\) for each spacing, the smallest point of \(A\) starts a full box. Indeed, each partial word formed from smaller spacings lies less than \(h\) from the minimum and cannot have a predecessor at distance \(h\). Its run at the new spacing must therefore go forward. Removing the full box preserves the run condition because intersecting full runs at the same spacing have the same start. Repeating decomposes \(A\) into translates of one box, and every enlarged word lies below \(N+\sum_{h\in H}h\). Hence
\[
  (L+1)^{|H|}|A|\le L^{|H|}\left(N+\sum_{h\in H}h\right).
\]
[Decomposition and interval density bound](Erdos142LacunaryRuns.lean)
