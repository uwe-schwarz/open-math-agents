# A limitation of weighted digit constructions for the three-term problem

Let $S\subset\{0,\ldots,n-1\}$. A function $F:S\to[0,H]$ has unit midpoint gap if
$$
F(y-h)+F(y+h)-2F(y)\ge1
$$
whenever $h>0$ and all three sites belong to $S$. If one uses $S$ in each of $d$ radix positions with base $2n$, a single level interval of width less than $1/2$ for the total weight gives a three-term-progression-free set of size at least $|S|^d/O(1+dH)$. This construction raises a concrete question. Can $|S|\ge\alpha n$ at a fixed positive density while $H=n^{o(1)}$? Hunter posed the equivalent bounded-function question in 2023. The following argument rules this out. It restricts a lower-bound method for Erdős #142 and leaves the extremal function itself undetermined. [Hunter’s question](https://mathoverflow.net/questions/440273/on-behrends-construction)

## Statement

For each fixed $\alpha>0$ there are constants $c_\alpha,\theta_\alpha>0$ such that every such unit-gap function on a set of density at least $\alpha$ satisfies $H\ge c_\alpha n^{\theta_\alpha}$ for all sufficiently large $n$. For $\alpha>1/2$, the lower bound strengthens to $H\ge c_\alpha n^2$. The full-density example $F(x)=x^2/2$ attains this order. Lean verifies both conclusions. The all-density theorem takes the actual finite set, includes a positive common difference, and quantifies over every bounded function. [All-density theorem](Erdos142MidpointResult.lean) · [Sharp high-density theorem](Erdos142DenseMidpoint.lean)

## Making long cells uniform

Use unnormalized Fourier transforms on the cyclic group of order $8L$. In a length-$L$ cell write $f=1_A-p1_{[0,L)}$, where $p=|A|/L$. Call that cell uniform if $|\widehat f(\xi)|\le\eta L$ at every frequency.

A nonuniform cell contains a progression of length $\gg\eta\sqrt L$ on which the density exceeds $p+\eta/4$. To see this, put $Q=\lfloor\sqrt L\rfloor$ and choose $1\le q\le Q$ with $\|q\xi/(8L)\|\le1/Q$ by Dirichlet approximation. Partition each residue class modulo $q$ in the cell into blocks of $t=\lfloor\eta Q/100\rfloor$ successive sites, with a leftover tail shorter than $t$. All tails together have at most $qt\le\eta L/100$ sites. On each full block the phase varies by at most $2\pi t/Q$. The sum over full blocks of the absolute balanced sums is therefore at least $(1-1/100-2\pi/100)\eta L$. Their signed sum has magnitude at most $\eta L/100$. Some full block has positive density increment at least $\eta/4$.

Fix $\varepsilon=10^{-3}$, $\delta=\alpha/2$ and $0<\eta\le\delta^3/100$. Put $\Delta=\min(\alpha/4,\eta/32)$ and $\kappa=\varepsilon\Delta/8$. In the current progression of length $n'$ and density $p\ge\alpha$, use $L=\lfloor\sqrt{n'}\rfloor$, $M=\lfloor n'/L\rfloor$ and its $M$ full cells. If some cell has density above $p+\kappa$, pass to it. If a cell of density at least $p-\Delta$ is nonuniform, pass to the subprogression just found. Each restart increases the density by at least $\kappa$ and keeps length at least $(n')^{1/5}$ for all sufficiently large $n'$. There are at most $\lceil 1/\kappa\rceil$ restarts. The final length is thus at least a fixed positive power of the initial length. On termination, averaging cell densities including the tail of fewer than $L$ sites shows that at most $\varepsilon M$ cells have density below $p-\Delta$. Every remaining cell is uniform and has density at least $\delta$. Call the exceptional cells bad. Passing to a subprogression preserves the unit-gap condition.

## Symmetric moves that survive pruning

Call the bad index set $D\subset[0,M)$. For a good cell index $i$ in the middle half of the interval, choose the least $d\ge3$ for which $i-d$ and $i+d-1,i+d,i+d+1$ are good. Each bad index can rule out at most four radii. For $M$ sufficiently large, one of the first $4|D|+1$ choices works and all its target cells lie in the interval. Write $I_j=[jL,(j+1)L)\cap\mathbb Z$.

For every $y\in I_i$, each of the $L$ choices of $a\in I_{i-d}$ puts $2y-a$ in one of the three specified right cells. In the constant-density model this supplies at least $\delta^2 L$ pairs. For all but $\tau L$ of the sites $y$ the actual number of pairs of occupied sites is at least $\delta^2L/2$, where $\tau=144\eta^2/\delta^4$. Indeed, for each pair of cells Parseval bounds the $\ell^2$ norm of the difference between the actual convolution and the constant-density convolution by $2\eta L^{3/2}$. Expand the difference using one balanced factor at a time, bound its Fourier transform by $\eta L$, and use the $\ell^2$ norm bound $\sqrt L$ for the remaining factor. The sum of the three errors has squared norm at most $36\eta^2 L^3$. The $L$ doubled center residues are distinct modulo $8L$ and the chosen local ranges introduce no wraparound aliases. The stated exception count follows by squaring the threshold $\delta^2L/2$. [Convolution estimate](Erdos142FourierPairs.lean)

Delete the exceptions from each interior good cell and keep the occupied sites in the outer good cells. Each interior retained $y$ still has a pair. For a fixed $y$, deleting a site in any of the four target cells removes at most one pair, so at most $4\tau L<\delta^2L/2$ pairs are lost. These pairs give actual symmetric steps $h$ with $(d-1)L<h<(d+1)L$. A retained start near the midpoint exists by the small fraction of bad cells and the density lower bound on each good cell.

## A quadratic barrier

Let $W$ contain every site of every bad cell and its two neighboring cells, clipped to the interval. Then $|W|\le3\varepsilon ML$. For each $3\le k\le d-3$, minimality of $d$ places an entire cell $I_{i-k}$ or $I_{i+k}$ in $W$. All sites $z$ of that cell have $|y-z|\le(k+1)L$. Define
$$
P(x)=x^2-4\sum_{z\in W}|x-z|.
$$
At a step of radius $h$, the centered second difference of $|x-z|$ equals $2(h-|x-z|)_+$. The chosen cells for distinct $k$ are disjoint, so for $d\ge6$ the total second difference of the sum over $W$ is at least $(d-5)(d-4)L^2$. Consequently the second difference of $P$ is at most $122 L^2$. This follows from $2(d+1)^2-4(d-5)(d-4)=122-2(d-10)^2$. For $d\le5$, the square term alone gives the bound. [Coarse cell estimate](Erdos142CoarseBarrier.lean)

Center the square at the retained start $x_0$ by subtracting an affine function from $P$, then subtract its value there. The resulting $P_0$ satisfies
$$
P_0(x)\ge |x-x_0|^2-4|W|\,|x-x_0|.
$$
Choose $x_0$ within $ML/16$ of the midpoint. Outside the middle half the last expression is at least a fixed positive multiple of $(ML)^2$, with room for the width of a boundary cell. At an interior maximizer of $F-P_0/(123L^2)$ both endpoints of an available move have no larger value, whereas the second difference is at least $1-122/123>0$. Thus its maximum occurs in the outer region. Comparison with its value at $x_0$ yields $H\gg M^2$. Since $M$ is at least a fixed positive power of the initial interval length, this proves the first assertion.

## The sharp exponent above one half

Choose $1/2<p<\alpha$. For any sufficiently large fixed $B$, density increment on consecutive $B$-adic subintervals finds a window of length $Bv\gg_{\alpha,B}n$ with density at least $p$ in each cell of length $v$. When one cell has density below $p$, another exceeds the current density by a fixed positive amount, as long as the current density stays bounded strictly above $p$. The process stops after a bounded number of refinements. [Density refinement](Erdos142DensityCells.lean)

Write $\beta=1-p<1/2$ and take $2<C<1/\beta$. With $W$ the missing sites, use $G(x)=x^2-C\sum_{z\in W}|x-z|$. The shortest symmetric step at $y$ of radius $h$ has at least one hole at each distance $1,\ldots,h-1$. Thus the second difference of $G$ is at most $2h^2-Ch(h-1)\le C^2/(4(C-2))$. At every point in a narrow central band such a step exists by counting holes. Choose the band so that the distance to either outer boundary is greater than $\beta Bv$, the maximum total number of holes. [Shortest-step inequality](Erdos142MidpointHoles.lean)

Subtract the tangent affine term at the central cell boundary $c$. Summing the one-sided triangular remainders cellwise gives
$$
(1-C\beta)(x-c)^2-2C\beta Bv^2\le G(x)-\ell(x)\le(x-c)^2.
$$
The central cell contains a start within $v$ of $c$. Outside a band of fixed relative width, the lower bound exceeds a positive multiple of $(Bv)^2$ once $B$ is large enough. The same maximum argument now gives $H\gg_\alpha v^2\gg_\alpha n^2$. [Affine comparison](Erdos142PotentialBarrier.lean)
