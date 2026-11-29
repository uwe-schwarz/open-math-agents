# A necessary condition for a loss at doubling

Write \(r_k(N)\) for the maximum size of a \(k\)-term progression-free set in \([0,N)\). Suppose
\[
 r_k(2N)\le 2(1-\varepsilon)r_k(N).
\]
Fix any \(k\ge3\), a nonempty progression-free set \(A\subset[0,N)\) with \(|A|\ge(1-\varepsilon/4)r_k(N)\), and \(\sigma>0\). Take \(j\) with \(\varepsilon 2^j\ge2\), put \(H=\lfloor N/3^j\rfloor\), and \(K=\sigma\varepsilon r_k(N)/12\).

There is a probability distribution \(w\) on triples \((x,y,z)\in A^3\) with \(D=x+z-2y\ne0\). Write \(s=\operatorname{sign}D\). For **every** \(g:A\to[0,1]\) and **every** \(a\in A\), the same distribution satisfies
\[
  2\,\mathbb E |D|+
  H\big|\mathbb E[s(g(x)+g(z)-2g(y))]\big|+
  K\,\mathbb E[\mathbf1_{x=a}+\mathbf1_{y=a}+\mathbf1_{z=a}]<4+\sigma .
\]
In particular each vertex has expected load \(O_{\varepsilon,\sigma}(1/r_k(N))\). Taking indicators of arbitrary subsets bounds the signed marginal discrepancy by \(O_{\varepsilon,\sigma}(1/N)\) for large \(N\). Taking \(g(x)=x/N\) shows
\[
  (2+H/N)\Pr(|D|=1)> 2H/N-\sigma.
\]
For example, for fixed \(j\) and \(\sigma=3^{-j}/2\), a positive fraction of the triples have absolute midpoint defect exactly one at every sufficiently large bad length. [Lean statements and proofs](Erdos142Deformation.lean)

## Proof

At each site \(x\) try the two new sites \(2x+\lfloor h_x\rfloor\) and \(2x+\lfloor h_x\rfloor+1\), with \(0\le h_x\le H\). A probability vector \(u\) on \(A\) assigns a deletion budget to sites. The relevant continuous inequalities for unequal triples are
\[
  2|D|+s(h_x+h_z-2h_y)+K(u_x+u_y+u_z)\ge4+\sigma .
\]
If they all hold, discard each \(a\) for which \(K u_a>\sigma/3\), losing at most \(3K/\sigma\) sites. On surviving triples the signed real margin is at least four. Rounding the three corrections changes their midpoint defect by strictly less than two in magnitude. Thus the integer centers have corresponding signed margin at least three. The same inequality applied to repeated vertices separates the two-site fibers.

Every progression in the new set projects to a sequence in \(A\) whose consecutive midpoint defects vanish. Such a sequence has constant signed step. Its step must be zero because \(A\) is progression-free, including in reverse order. A single two-site fiber contains no nonconstant progression of length at least three. We obtain \(2|A|\le r_k(2N+H)+6K/\sigma\). But subadditivity gives \(r_k(2N+H)\le r_k(2N)+r_k(H)\), and the ternary construction gives \(2^j r_k(H)\le r_k(N)\). The assumed deficit and size of \(A\) contradict this cardinality inequality.

The image of the product of the correction box and the probability simplex under the vector of affine payoffs is compact and convex. It misses the nonnegative orthant by the argument above. Strict separation supplies a nonnegative linear functional, which normalizes to the required probability on triples. Test with \(h=Hg\) and \(u\) concentrated at \(a\). Complementing \(g\) produces the absolute value. For the final inequality use \(\mathbb E|D|+\Pr(|D|=1)\ge2\), since the nonzero defects are integers. [Separation, rounding and specialization](Erdos142Deformation.lean) · [Triadic subinterval estimate](Erdos142Summatory.lean)

The remaining question is whether near-maximal sets can be chosen at every large length so as to exclude these distributions. The inequalities above give a necessary condition for a doubling deficit. The doubling limit, and hence the proposed equivalent using the periodic extremal density, remains open. [Periodic equivalent and doubling](Erdos142PeriodicWindows.lean)

## Unit defects and the distances between their sites

Rounding after a common shift sharpens the joint inequality. For \(0<\varepsilon\le1\), one obtains a single distribution with \(\Pr(|D|=1)>\varepsilon/10\) and
\[
 2\,\mathbb E|D|+H\big|\mathbb E[s(g(x)+g(z)-2g(y))]\big|
 +\frac{\varepsilon^2 r_k(N)}{120}\,\mathbb E[\mathbf1_{x=a}+\mathbf1_{y=a}+\mathbf1_{z=a}]
 <4-\frac{\varepsilon}{5}.
\]
Choose a global rounding phase for which few sites fall in the short excluded interval of fractional parts. Deleting those sites improves the worst-case rounding error at every surviving triple. [Phase selection and joint bounds](Erdos142PhaseDeformation.lean)

The expected span \(\mathbb E[\max(x,y,z)-\min(x,y,z)]\) of this distribution must exceed any prescribed constant \(C\) at all sufficiently large bad lengths. More generally, for any fixed \(k,C\), there is an \(M\) such that the same conclusion holds on any progression-free set \(A\) whenever the signed marginal discrepancy on all \([0,1]\)-valued observables is at most \(1/(4M|A|)\). This gives a separate restriction on where weight can lie in a set with the hypothesized loss. It does not say that the unit-defect triples alone have unbounded mean span. [Finite theorem and near-maximal specialization](Erdos142CompressedGaps.lean)

For the proof, compress the integer line by retaining only the segments \([a,a+L)\) for \(a\in A\). Let \(h_L(x)\) count the retained integers less than \(x\). Its range is at most \(L|A|\). Between two sites at distance \(n\le L\), it preserves the entire distance. Between any two sites at distance \(n\), the compressed distance is at most \(\min(n,Lr_k(n))\).

Write \(m\) for the expected span, \(\delta\) for the signed marginal discrepancy, and \(T(L)=\mathbb E[n\mathbf1_{n>L}]\). If \(Lr_k(n)\le\eta n\) for all \(n>R\), testing the compressed coordinate gives
\[
 1\le \delta L|A|+(1/L+2\eta)m+2(T(L)-T(R)).
\]
Suppose \(m\le C\). Start at \(L\ge16(C+1)\), choose \(\eta=1/(16(C+1))\), and use \(r_k(n)/n\to0\) to select each successive \(R\). If the discrepancy term stays below \(1/4\), each window uses at least \(1/4\) of the tail expectation. More than \(4C\) disjoint windows would use more than the total available. The largest scale involved depends only on \(k,C\). [Compression estimates](Erdos142CompressedGaps.lean) · [Uniform sparsity on intervals](Erdos142GeneralUpper.lean)

## Defects at a prescribed radix

Suppose $r_k(2N)\le 2(1-\varepsilon)r_k(N)$ and a progression-free $A\subset[0,N)$ has $|A|\ge(1-\varepsilon/4)r_k(N)$. Choose $j$ with $2^{-j}\le\varepsilon/2$. For **every** positive integer $q\le N/(2\cdot3^j)$ and every bin offset $0\le s<q$, there are at least $\varepsilon r_k(N)/(2k)$ pairwise disjoint supports in $A$ of ordered tuples whose consecutive midpoint defects lie in $\{-q,0,q\}$. Every tuple has a nonzero defect. For $k=3$ the defect is exactly $+q$ or $-q$. A site within a tuple may repeat. [Finite cardinality bound and defect classification](Erdos142InsertedDigit.lean)

For each $x\in A$ insert a binary digit just above the residue modulo $q$, giving two sites $x+q(\lfloor(x+s)/q\rfloor+b)$, $b\in\{0,1\}$. All $2|A|$ sites are distinct. Delete the source supports of a maximal disjoint family of lifted progressions. The surviving sites fit in $2N+2q$, so the deleted family has size at least $(2|A|-r_k(2N)-r_k(2q))/(2k)$. At $s=0$ and $q\mid N$ the endpoint term vanishes. The encoding preserves residues modulo $q$, and each site differs from $2x+s$ by a correction in $(-q,q]$. These two facts restrict a source midpoint defect to $-q,0,q$. If every defect in a lifted progression vanished, the source sites would themselves form an arithmetic progression in $A$. They would all coincide, and a single source has only two lifts. [Encoding and packing proof](Erdos142InsertedDigit.lean)

## Simultaneous bounds on the distribution at each radix

Continue with the same doubling loss and size hypotheses. Whenever $q(H+2)\le\lfloor N/3^j\rfloor$, a probability law on triples $(x,y,z)\in A^3$ has all of the following properties. Write $D=x+z-2y$ and $s=\operatorname{sgn}D$. Its support has $D\ne0$ and $q\mid D$, and $\Pr(|D|=q)>\varepsilon/10$. For every $g:A\to[0,1]$ and every site $a\in A$, the same law satisfies
\[
 2\mathbb E(|D|/q)+H\big|\mathbb E[s(g(x)+g(z)-2g(y))]\big|
 +\frac{\varepsilon^2r_k(N)}{120}\mathbb E[\mathbf1_{x=a}+\mathbf1_{y=a}+\mathbf1_{z=a}]
 <4-\varepsilon/5 .
\]
For $q=o(N)$ one can take $H$ of order $N/q$, so the discrepancy in the middle term is $O_{\varepsilon}(q/N)$. The law may depend on $q$. [Exact mass, simultaneous inequality and finite hypotheses](Erdos142RadixDeformation.lean)

To see why the law is supported on multiples of $q$, choose a trial correction $h:A\to[0,H]$ and encode each site as $x+q(\lfloor x/q\rfloor+t(x)+b)$ for $b=0,1$. Here $t(x)$ rounds $(x\bmod q)/q+h(x)$ after a shared phase shift. A lifted midpoint has $x+z\equiv2y\pmod q$. The normalized center is within a rounding error of $2x/q+h(x)$ plus the shared phase. Thus a signed separation test on just the nonzero multiples of $q$ suffices to embed two copies of almost all sites. Failure of that test gives the probability law by finite-dimensional convex separation. On its support, $|D|/q$ equals one or is at least two, which gives the lower bound on the exact-magnitude probability. [Encoding, separation and gap proof](Erdos142RadixDeformation.lean)

## The unconditional threshold at two radices

Let $D=x+z-2y$ and $s=\operatorname{sgn}D$. There is an unconditional comparison that separates the role of near-maximality from the role of a doubling loss. Fix $m\ge2$ and choose $j$ with $4m\le2^j$. Suppose $A\subset[0,N)$ is a nonempty cap with $|A|\ge(1-1/(4(m+1)))r_k(N)$, and $q(H+3)\le\lfloor N/3^j\rfloor$. There is a probability law on nonzero defects divisible by $q$. Write $p_i=\Pr(|D|=iq)$ and $\bar u=|A|^{-1}\sum_{a\in A}u(a)$. The same law satisfies, for all $g,u:A\to[0,1]$,
\[
\begin{aligned}
 1-p_2
 &+H\big|\mathbb E[s(g(x)+g(z)-2g(y))]\big|\\
 &+(1-1/m)\big|\mathbb E[(u(x)+u(z))/2+u(y)]-2\bar u\big|
 < 2p_1+2/m .
\end{aligned}
\]
In particular, if $p_1$ is small then most triples in this law have defect exactly $\pm2q$. The site obtained by choosing the midpoint with probability $1/2$ and each endpoint with probability $1/4$ is close to uniform on the entire set $A$. The proof first bounds the normalized mean defect and both discrepancies by $2+2/m$ in total. The integer inequality $\mathbb E(|D|/q)+2p_1+p_2\ge3$ then gives the display. A separate law has mean below $2+3/m$, with a bound of order $m^2/r_k(N)$ on the load at each site. [Unsigned and signed marginal bounds](Erdos142BalancedFibers.lean) · [Individual site-load bound](Erdos142FractionalFibers.lean)

The construction allows different sites to have different widths. Assign a center $C_x$ and width $b_x\in[0,k-1]$ to each site, in units of the radix. Intersect each interval with its prescribed residue lattice, using a common phase. A width $b_x$ contributes $b_x$ sites on average. A triple can form a midpoint only if its centers have separation strictly less than $(b_x+b_z)/2+b_y$, with the boundary handled by half-open intervals. Thus if every nonzero residue-compatible defect has the prescribed signed separation, $\sum_x b_x\le r_k(T)$ for the target length $T$. Rational widths follow by counting all integer phases on a common grid. Rounding each real width down on finer grids gives the real-width theorem. Set $b_x=\alpha+\beta(\bar u-u(x))$ to preserve total width $\alpha|A|$. Separation now tests the discrepancy of the unsigned site marginal for every $u$, at the same time as it tests the signed drift for every $g$. [Variable-width packing](Erdos142FractionalFibers.lean) · [Dual theorem](Erdos142BalancedFibers.lean)

When no triple has defect magnitude $q$, fewer than $2|A|/m$ sites can avoid all triples of magnitude $2q$. Orient a triple of defect $+2q$ from its middle site to its two endpoints and reverse the arrows for defect $-2q$. If $H\ge1$, every subset $S\subseteq A$ has at least $|S|-4|A|/m$ distinct outgoing neighbors. Indeed the indicators of $S$ and its outgoing neighborhood satisfy the pointwise hypothesis of the transport inequality. This counts possible destinations even when different triples use the same third site. [Transport and uncovered-site bounds](Erdos142BalancedFibers.lean)

## Duplicating one interval

Let $W=[c,c+q)$ and take two parts of the same cap $A\subset[0,N)$. Keep every site below $c+q$ and move every site at or above $c$ to the right by $q$. The two resulting parts are disjoint and contain $|A|+|A\cap W|$ sites in $[0,N+q)$. A nonconstant progression projects either to a nonconstant progression in $A$ or to a triple crossing the boundary of the two parts. For a crossing with two sites on the left the source equation is $x+z+q=2y$. With two sites on the right it is $x+z=2y+q$. In both cases the three image sites occur in increasing order. [Exact crossing conditions and the splice inequality](Erdos142WindowCopies.lean)

More generally, there is a pairwise disjoint family $M$ of crossing supports such that
$$
 |A|+|A\cap W|\le r_k(N+q)+6|M|.
$$
Delete the at most $3|M|$ source sites in a maximal such family. Each site costs at most two image sites, and every crossing meets the deleted set. [Disjoint crossings](Erdos142WindowCopies.lean)

If $r_k(N+q)=r_k(N)$, every occupied window of every exact maximizer has a crossing. For fixed $Q$, this conclusion holds simultaneously for every $1\le q\le Q$ at a set of lengths $N$ of natural density one. In fact at most $Q r_k(X+Q)$ of the integers $0\le N<X$ have a strict increase over the next $Q$ positions. In every translated interval $[D,D+L)$ the sharper count is at most $Q r_k(L)$. This follows by summing $r_k(N+Q)-r_k(N)$ and bounding each of the $Q$ end differences by $r_k(L)$. For any fixed $Q$, choose $L$ so that $Qr_k(L)<L$. At every target length $N\ge L$, some cap in $[0,N)$ crosses every occupied window of every width up to $Q$ and has size at least $r_k(N)-r_k(L)$. One can take an exact maximizer at a plateau within the previous $L$ lengths. [Counting theorem and density limit](Erdos142WindowCopies.lean)

If $A$ contains no triple of defect $\pm q$, then for **every** positive integer $m$ one has
$$
 |A|r_k(m)\le r_k(mN+(m-1)q).
$$
For each $x\in A$ and each digit $b$ of a progression-free set in $[0,m)$ use the site $x+q(\lfloor(m-1)x/q\rfloor+b)$. A midpoint in the encoded set implies that the source defect $D$ is divisible by $q$ and satisfies $|D|<2q$. Thus $D=0$ independently of the size of the digit set. [Arbitrary digit widths](Erdos142WindowCopies.lean)

## Matching sites through two defect magnitudes

For a triple of defect $x+z-2y=h>0$, direct edges from $y$ to $x,z$. For defect $-h$, reverse the edges. Fix $q>0$ and a $k$-progression-free $A\subset[0,N)$, with $k\ge3$. A site $u\in A$ may be matched to $v\in A$ if there is a directed edge $u\to v$ of magnitude $2q$, an outgoing edge of magnitude $q$ from $u$, or an incoming edge of magnitude $q$ to $v$. Write $\Delta=r_k(N+3q)-|A|$. There is a matching of at least $|A|-2\Delta$ sources to distinct allowed destinations. In particular, in the absence of all unit edges, this gives a matching through actual edges of magnitude $2q$. [Hall inequality and matching](Erdos142LocalTransport.lean)

The proof assigns two functions $f,g:A\to[0,1]$ to the upper and lower ends of an interval attached to each site. On a triple, average each function over the sites on its outgoing or incoming side, using equal weights at the two endpoints. Require the outgoing average of $f$ plus one to be at most the incoming average of $g$ at magnitude $q$. At magnitude $2q$, require only the inequality between the averages. The resulting packing gives $\sum_A(f-g)\le2\Delta$. Indicators of a source set and its allowed destinations give the Hall inequality with $2\Delta$ extra destination slots. [Finite transport estimate](Erdos142LocalTransport.lean)

There is a stronger conclusion about individual signs when $A$ avoids unit defects. For a sign, let $S$ consist of sites of $A$ missing that signed midpoint representation at magnitude $2q$. For every $U\subset S$, let $C(U)$ be the old centers of representations of the opposite sign with both endpoints in $U$. Then $|U|\le |C(U)|+r_k(N+q)-|A|$. One can insert a translated copy of $U$ after removing these centers. For three terms the number of missing centers is $O_d(\sqrt{|A|})$ at fixed enlarged-interval deficit $d$. An interior version uses the original-interval deficit. [Insertion inequality](Erdos142MidpointGuard.lean) · [Signed square-root estimate](Erdos142GuardRamsey.md)
