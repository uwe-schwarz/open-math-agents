# Simultaneous obstructions in a near-maximal progression-free set

Suppose that each of $J$ proposed constructions has many small input configurations that would force its output to contain a progression. A single near-maximal input can contain one adverse configuration for every proposal, even when these configurations occur at different positions in the full interval. The following finite theorem makes the conditions explicit. [MenuPins](Erdos142MenuPins.lean)

Write $R=r_k(N)$, with $k\ge3$. For each proposal $i$, let $\mathcal F_i$ be a family of $k$-progression-free subsets of $[0,N)$, each of size at most $w$. Each site is in at most $U$ members of each family. For each $p$, at most $V$ members of a family contain a solution of $2x-y=p$, and at most $V$ contain a solution of $x+y=2p$. Suppose that, for all $i$,
$$
 |\mathcal F_i|>2(wJ)^2U+2wJV.
$$
Then there are pairwise disjoint $T_i\in\mathcal F_i$ whose union $P$ is $k$-progression-free. If $3^j(2wJR+2(wJ)^2)\le N$, some cap $A\subset[0,N)$ containing every $T_i$ satisfies
$$
 2^j(R-|A|)\le 2R.
$$

For the greedy choice, the pins already selected create at most $2|P|^2$ forbidden single sites, obtained from $2x-y$ or $(x+y)/2$ with two old pins. A progression with one old pin and two new sites is excluded by the two displayed equations per old pin. Avoiding these mixed triples prevents a longer progression from using both old and new sites: some three consecutive terms would cross the partition. The same forbidden single sites include the old pins themselves and hence ensure disjointness. The scattered pin extension then supplies the cap $A$ with the stated cardinal bound. Repeating a proposal with separate indices gives disjoint witnesses; any deletion that hits all its witnesses needs at least as many sites as the number of repetitions. [MenuPins](Erdos142MenuPins.lean) [SparsePins](Erdos142SparsePins.lean)

There is a useful one-parameter case. Suppose a family can be parametrized by $t\in S_i$ with its sites $x_l(t)=c_l+a_l t$ for $1\le l\le w$. All chosen sites must lie in the interval and each individual configuration must be $k$-progression-free. If $a_l\ne0$, $a_l+a_h\ne0$ and $2a_l-a_h\ne0$ for all $l,h$, then $U=w$ and $V=w^2$ suffice. Every vertex equation has at most one parameter for each $l$, and every anchored-pair equation has at most one for each ordered coordinate pair. At most $w$ parameters give any fixed support because its distinguished first site determines $t$. Thus $|\mathcal F_i|\ge|S_i|/w$. This permits the adversarial example whenever the parameter interval is long compared with $w^4(J+1)^2$. [Affine family theorem](Erdos142MenuPins.lean)

For fixed $w$ and $J=o(N/R)$ with $J^2=o(N)$, the planted cap has $|A|/R\to1$ whenever the candidate abundance assumption holds. Forcing one surviving adverse configuration rules out an exact cap-preserving construction on every near-maximal input. The deletion cost this argument certifies can be much smaller than $R$; an asymptotically negligible repair remains possible.
