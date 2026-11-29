# Short intervals of centers and the distribution of an interval cap

Let $S_N\subset[0,N)$ be free of nonconstant $k$-term arithmetic progressions, with $k\ge3$ fixed and $|S_N|\ge c\,r_k(N)$ for a fixed $c>0$. Put each integer $x$ at $x/p_N$ modulo one, where $p_N\ge N$ and $p_N/N\to P<\infty$. The modulus may be composite.

Suppose almost all of $S_N$ can be matched injectively to $S_N$ so that, for a fixed integer $u$ with $|u|\ge2$ and one common translation $v_N$,
$$
 \max_{x\text{ matched}} \left\|\frac{\pi_N(x)-ux-v_N}{p_N}\right\|_{\mathbb T}=o(1).
$$
Then the empirical measures of $S_N$ on the circle converge to Haar measure, and $P=1$. For $P=1$ the converse also holds: convergence to Haar gives such a matching of all the points. Thus a confined matching for an expanding integer multiplier has substantive content even at macroscopic precision. A matching that chooses its multiplier freely need not supply it at any specified small integer multiplier.

## Why the limiting measure is Haar

For each $s<1$ the mass of any interval of relative length $t$ is at most $C_{s,c,P}(t+1/N)^s$. Indeed, fix an integer $M$ with $r_k(M)\ge(2M)^s$, available from Behrend's lower bound. The product construction
$$
 r_k(2Mn)\ge r_k(M)r_k(n)
$$
uses the set of all $2na+b$ with $a$ in a length-$M$ cap and $b$ in a length-$n$ cap. In any putative progression, the second differences of the $b$-digits are multiples of $2n$ of magnitude less than $2n$. Both digit sequences must therefore be progressions, which forces a constant sequence. For an integer interval of length $h\le N$, choose $j$ with $(2M)^j h\le N<(2M)^{j+1}h$. Iteration gives $r_k(h)/r_k(N)\le(2M)^s(h/N)^s$. An arc on the circle meets $[0,N)$ in at most two intervals, and rounding the lengths gives the asserted estimate. The bound passes to weak limits and gives zero mass to individual points. [Related phase concentration estimates](Erdos142Doubling.md)

Take a subsequence for which the empirical measures converge to $\mu$ and $v_N/p_N$ converges modulo one to $\theta$. Both marginals of the uniform measure on matched pairs approach $\mu$, since the unmatched proportion vanishes. The displacement condition and uniform continuity of continuous tests give $T_*\mu=\mu$ for $T(x)=ux+\theta$. Translate the circle to remove $\theta$, and square the map if $u<0$. This gives invariance under $x\mapsto mx$ for some positive integer $m\ge2$, preserving the arc mass bound.

Let $H_j$ be the entropy of the $m^j$ half-open equal arcs. Every mass is at most $C_s m^{-sj}$, so $H_j\ge sj\log m-\log C_s$. Invariance implies $H_{j\ell}\le\ell H_j$, since the $j\ell$ base-$m$ digits have $\ell$ consecutive $j$-digit blocks with the same distribution. Divide by $\ell$, send $\ell\to\infty$, and then let $s\uparrow1$. This gives $H_j\ge j\log m$. Equality is mandatory because there are only $m^j$ arcs. The distribution is uniform on each such partition, which characterizes Haar measure. Since the source points occupy an arc of limiting length $1/P$, this is impossible for $P>1$. Compactness gives convergence along the full sequence when the matching exists for every $N$.

Conversely, if the points of $S_N$ converge to Haar, the multiset of the points $ux/p_N$ does so as well because an integer dilation preserves Haar measure. Both ordered samples have empirical distribution functions converging uniformly to the identity on $[0,1]$. Match positions of the same rank, breaking ties between source labels arbitrarily. The largest difference is $o(1)$, even if the modular dilation is noninjective. This is an ordinary mathematical argument.

## A finite quarter-loss bound

For doubling, Lean verifies a direct quantitative obstruction. Suppose $X\subseteq S\subset[0,N)$ and $\pi:X\to S$ is injective, with $2x-\pi(x)$ lying in an ordinary interval of diameter $W$. At most $2(|S|-|X|)$ starts fail to have two consecutive matched moves. For two starts $x,x'$ that do have them,
$$
 4|x-x'|\le (N-1)+3W .
$$
Thus the survivors occupy an interval of length at most $\lfloor N/3\rfloor$ whenever $9W+12\le N$. The two-copy bound $2r_k(\lfloor N/3\rfloor)\le r_k(N)$ gives
$$
 2|S|\le r_k(N)+4(|S|-|X|).
$$
For an exact maximum, at least a quarter of its sites are unmatched. The same finite bound holds if $2x-\pi(x)$ lies in a modular arc of diameter $W$ and $p\ge3N+W$. Under that condition all the lifted integer defects have a common choice of wrap. The limiting argument above also covers $p/N\to P$ with $1<P<3$. [Finite proof](Erdos142ConfinedCenters.lean)

## What can be recovered from freely chosen modular multipliers?

For triangles $t,t+d,t+\lambda d$, write $c=t+ad$ with $a\ne0,1$. The first two vertices obey $y-u x=(1-u)c$, where $u=(a-1)/a$ in the modular field. If all $c$ lie in $v+[0,R)$, subtracting $v$ leaves the difference in the arithmetic progression $(1-u)[0,R)$. Its cardinality is bounded by $R$, but its ordinary diameter can be comparable to $p$.

Suppose a tripartite matching covers a fraction $1-\eta$ in every role. Let $\mu$ be the uniform probability on $S-v$, and smooth by the distribution of $(1-u)j$ for $j$ uniform on $[0,T)$. The total variation distance between the smoothed laws of $\mu$ and $u_*\mu$ is at most $\eta+R/T$: couple the two almost-full marginals through the matching, and on each matched pair the two length-$T$ kernels are translates by fewer than $R$ steps. Both nontrivial triangle multipliers can be accommodated at once by convolving the two corresponding kernels. This yields control of smoothed distributions; it leaves the movement of individual sites in ordinary integer distance undetermined.

Similarly, once the role sets equal all of $S$, the union of their images under two fixed maps is independent of the matching. Removing an unmatched fraction $\eta$ changes this union by at most $2\eta|S|$ sites. A positive proportion of disjoint forbidden triples in a proposed two-orientation union must therefore be addressed by a further structural property.
