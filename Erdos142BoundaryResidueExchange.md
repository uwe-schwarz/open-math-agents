# Residue exchange at a deficient doubling scale

Let $r_k(M)$ be the largest size of a subset of $[0,M)$ with no nonconstant arithmetic progression of length $k$. For even $k=2m\ge 4$, a **signed extension** of $A$ is an integer $e$ for which some nonzero integer $d$ satisfies $e-jd\in A$ for every $1\le j\le m$.

Suppose $r_k(2N)\le (2-\epsilon)r_k(N)$ along a sequence tending to infinity, with fixed $\epsilon>0$. There is $c=c(k,\epsilon)>0$ such that every $k$-progression-free $A\subset[0,2N)$ with $|A|=(1-o(1))r_k(2N)$ has at least $cN$ distinct signed extensions **inside** $[0,2N)$ for all sufficiently large members of the sequence. This includes the result of deleting $o(r_k(2N))$ points from any maximum.

## Finite exchange

Write $M=2N$, fix a prime $p\ge k$, and let $Y\subset[0,M)$ be the points which are not signed extensions. For each residue $a$ modulo $p$, write $A_a$ and $Y_a$ for the portions of those sets in that residue, and let $s_a$ be the maximum size of a $k$-progression-free subset of $Y_a$. Then

$$
\sum_a s_a\le r_k(M)+(p-1)(r_k(M)-|A|).
$$

Indeed replace $A_a$ by an arbitrary progression-free $S\subset Y_a$. A $k$-term progression containing two points of $S$ has common difference divisible by $p$, since the difference of their slot indices is strictly between $0$ and $p$. Its points would all lie in $S$. A progression containing exactly one point $e$ of $S$ has at least $m$ consecutive old sites immediately before or immediately after $e$, since $k=2m$. This contradicts $e\in Y$. A progression using no point of $S$ lies in $A$. Hence $s_a\le r_k(M)-|A|+|A_a|$, and summing proves the inequality. For arbitrary $k\ge 3$, the identical inequality holds if $Y$ instead consists of the sites which do not complete any length-$k$ progression with the other $k-1$ sites in $A$.

## From the exchange to a positive density

Suppose for contradiction that the signed extensions occupy $o(M)$ sites along a subsequence of near-maxima. Put $L=\lfloor M/p\rfloor$. In the progression coordinate of each residue, $Y_a$ misses at most $s=o(L)$ sites of $[0,L)$, uniformly over the fixed $p$ residues. A cap of size $(1-o(1))r_k(L)$ can be placed in each such $Y_a$. To see this, take $t=\lceil\sqrt{(s+1)L}\rceil$ and translate a maximum in $[0,L-t)$ by a uniform integer in $[0,t)$. Its expected proportion lost to the missing sites is at most $s/t$. Subadditivity gives $r_k(L-t)\ge r_k(L)-r_k(t)$, and $r_k(t)=o(r_k(L))$ for $t=o(L)$ by iterating the elementary packing $2r_k(u)\le r_k(3u)$.

The exchange thus gives $r_k(M)\ge(1-o(1))p\,r_k(L)$. For large $N$, the interval $[0,N)$ can be partitioned into at most $(p+1)/2$ intervals of length at most $L$, taking $p$ odd. Hence

$$
r_k(2N)\ge (1-o(1))\frac{2p}{p+1}r_k(N).
$$

Choose $p$ fixed with $2p/(p+1)>2-\epsilon$. This contradicts the assumed deficit and proves the positive-density assertion by the subsequence criterion. The same argument applies to the general-$k$ completion set defined above.

The argument allows short steps and both signs. The reflected-copy estimate requires right exterior extensions. The passage from this interior conclusion to control of those exterior sites remains open. The argument here is a written mathematical proof. The separate finite reflected-copy estimate is Lean-checked in [Erdos142BoundaryRuns.lean](Erdos142BoundaryRuns.lean).

## An exterior statement for periodic lifts

Let $q>k=2m$ be prime and let $C$ be a maximum cyclic $k$-progression-free subset of $\mathbb F_q$. Adding any $e\notin C$ creates a progression. On at least one side of $e$ it has $m$ consecutive old sites, so choose a signed nonzero step $d_e$ giving those sites as $e-jd_e$. There is an affine image $C'$ such that its ordinary periodic lift $A$ to $[0,N)$, where $N=(k-1)q$, has at least $(q-|C|)(1/16-O(1/q))$ distinct right extensions in $[N+q/8,N+q/4)$. This lift has exactly $(k-1)|C|$ sites and is progression-free, since a nonconstant integer progression projecting to a constant one would have span at least $(k-1)q$.

To prove the extension claim, choose a common sign so that at least half the chosen nonzero steps have positive representatives $h\in[q/2,q)$. Next translate everything by a common uniform residue. Each selected $e$ has probability $1/8+O(1/q)$ of having representative $e'\in[q/8,q/4)$. For every such $e'$, each of $N+e'-jh$, $1\le j\le m$, lies in $[0,N)$ and has residue in $C'$. Distinct selected residues give distinct exterior extensions. This statement concerns lifts of genuine cyclic maxima. Their ratio to the ordinary interval maximum need not be assumed to tend to one.
