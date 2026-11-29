# Progressions after a random permutation of binary positions

Let $A\subseteq\{0,1\}^n$ and identify words with integers in $[0,2^n)$. For a set of integers $B$, let $\tau(B)$ be the minimum number of erasures needed to remove all nonconstant three-term progressions. Write $\pi A$ for the image of $A$ under a common permutation of its bit positions.

**Theorem.** For fixed $C>0$, let $|A|\ge2^n\exp(-C\sqrt n)$ and $\epsilon_n\to0$. Then a uniform common bit permutation satisfies
$$
 \Pr\big[\tau(\pi A)\le\epsilon_n |A|\big]
    \le (2/3+o(1))^{\lfloor n/6\rfloor}.
$$
For every fixed $C$ there is also a fixed $\epsilon(C)>0$ for which the probability is exponentially small in $n$. Both estimates hold when the only allowed actions are independent uniform powers of the order-three bit permutation $(0\;2\;4)(1\;3\;5)$ inside each consecutive full six-bit block, indexing its bits from the least significant. A maximal matching of progressions has a vertex union covering every progression, so the charts requiring $\epsilon |A|$ erasures have at least $\epsilon |A|/3$ pairwise vertex-disjoint progressions.

Behrend's lower bound puts actual near-maximal three-term-progression-free sources within this size range. The identity permutation always preserves a source cap. The theorem bounds the proportion of orderings that can succeed.

## A cyclic ternary pattern in six bits

The six-bit integers $7,28,49$ form an arithmetic progression and are a single orbit of the rotation $g$ by two bit positions. Indeed rotation multiplies by four modulo $63$, sending $7\mapsto28\mapsto49\mapsto7$. Under a uniform power of $g$, for any ordered triple of these different symbols, the designated midpoint becomes the actual midpoint with probability $p=1/3$.

## Local finite-field matchings

Put $T=\lfloor n/6\rfloor$ and $O=\{7,28,49\}$. Fix a set $P$ of $m$ of the six-bit block positions. Partition the full cube into strata $B$ by the set $H_B\subseteq P$ of blocks in these positions whose symbols belong to $O$, the exact values of all other blocks, and the remaining bits of the word. Each resulting stratum is a ternary cube $O^{H_B}$. The ambient fraction of words in strata with $|H_B|<m/64$ is at most $\exp(-c m)$ by a binomial tail bound, since the probability for a uniform block to lie in $O$ is $3/64$. Discard those strata.

Fix an identification of $O$ with $\mathbb F_3$. For each remaining stratum and each $s$-subset $J\subseteq H_B$, call three ordered distinct words admissible if they agree outside $J$ and, on $J$, form an affine line in $\mathbb F_3^J$. Their symbols in every varying position are pairwise distinct. Any subset of this stratum containing no admissible triple has size at most $C_0\lambda^s|B|$ for absolute constants $C_0$ and $\lambda<1$. Indeed each fiber obtained by fixing the symbols outside $J$ is an ordinary finite-field cap in dimension $s$, and these bounds add over the fibers. [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

For each $B,J$, greedily select a vertex-disjoint admissible matching $\mathcal M_{B,J}$ in $A\cap B$. Its size is at least
$$
 m_B=\max\{0,(|A\cap B|-C_0\lambda^s|B|)/3\}.
$$
Set $a=|A|$ and $D=\log(2^{n+1}/a)$. Choose $s=O(D)$ so $C_0\lambda^s\le a/(4\cdot 2^n)$. Assume $m\ge C_1D$ for a sufficiently large absolute $C_1$. Then $s\le m/64$ and the discarded strata account for at most $a/4$ words. Thus $\sum_B m_B\ge a/6$, uniformly in the choices of the $s$-subsets.

## A weighted matching under the random chart

Use any law on the charts whose projection onto the selected $m$ positions is independent and uniform. Other block rotations may depend arbitrarily on these choices. For an admissible triple $e$, let $S_e$ be its set of varying blocks and define
$$
 W_e=p^{-|S_e|}\mathbf1_{\{\text{every varying block becomes an ordinary midpoint}\}}.
$$
Each success gives an ordinary progression in the full word by summing the integer midpoint identities of the blocks. Independence gives $\mathbb EW_e=1$. For two triples, on a shared varying block their joint success probability is at most $p$. Hence
$$
 \mathbb E(W_eW_f)\le p^{-|S_e\cap S_f|}.
$$

For each stratum $B$ average over a uniform $s$-subset $J\subseteq H_B$. Let $L$ be the sum over strata of the average total matching weight. For $x\in A$, let $L_x$ be the analogous average weight incident to $x$. Then $\mathbb EL\ge a/6$. Within any one matching at most one triple is incident to $x$. For independent uniform $s$-subsets $J,J'$ of a $b$-element ground set,
$$
 \mathbb E p^{-|J\cap J'|}
 \le (1+(p^{-1}-1)s/b)^s.
$$
Indeed, expand $p^{-|J\cap J'|}$ as a sum over subsets of $J\cap J'$, and bound the chance that a given $h$-subset is in $J'$ by $(s/b)^h$.

Consequently
$$
 \mathbb E\sum_{x\in A}L_x^2\le a\exp(64(p^{-1}-1)s^2/m)=:aK_0.
$$
In every chart, the preimage of every vertex cover for the ordinary progressions meets every triple carrying positive weight. By Cauchy–Schwarz, $L^2\le\tau(\pi A)\sum_x L_x^2$. Another application across charts already yields $\mathbb E\tau(\pi A)\ge a/(36K_0)$. Since $s=O(D)$, the estimate is at least $a\exp(-C_2D^2/m)/36$. The proof uses only the uniform projection onto $P$.

## Counting the successful charts

Identify the choices of block rotations with $\{0,1,2\}^T$. A family $\mathcal G$ shatters a set of coordinates $P$ if all ternary assignments on $P$ occur among its members. Let $\mathcal G_\epsilon$ be the family of charts requiring at most $\epsilon a$ erasures. If it shatters $m\ge C_1D$ coordinates, select one member extending each assignment there and put the uniform law on the selected charts. The preceding lower bound gives
$$
 \epsilon \ge \exp(-C_2D^2/m)/36.
$$
Hence for $0<\epsilon<1/36$ the largest shattered size is at most
$$
 d\le C_1D+\frac{C_2D^2}{\log(1/(36\epsilon))}.
$$
For $\epsilon=0$, the first term alone suffices. In particular the subgroup of block rotations preserving an actual cap has rank $O(D)$, since a rank-$m$ subspace of $\mathbb F_3^T$ projects surjectively onto some $m$ coordinates.

A ternary family of shattering dimension at most $d$ has size at most
$$
 F(T,d)=\sum_{i=0}^{d}\binom Ti2^{T-i}.
$$
For completeness, take the three sections at the last coordinate. Their union has dimension at most $d$. Their intersection has dimension at most $d-1$, since adding the last coordinate extends a shattered set there. The sum of their cardinalities is at most twice the cardinality of the union plus the cardinality of the intersection. Induction using $F(T,d)=2F(T-1,d)+F(T-1,d-1)$ proves the bound, with $F(T,-1)=0$. This is the ternary Sauer–Shelah bound.

Under the assumed density, $D=O_C(\sqrt T)$. For $\epsilon_n\to0$ this gives $d=o(T)$ and $F(T,d)\le 2^{T+o(T)}$, proving the asserted probability for the block-rotation group. To obtain a fixed erasure proportion, choose $\epsilon(C)$ small enough that $d/T$ is below a sufficiently small positive constant. The same binomial bound is then at most $(3-\gamma)^T$ for some $\gamma>0$.

Lean verifies the exponential form $|\mathcal G|z^d\le(2+z)^T$ for $0<z\le1$, using the same three-section recursion. [Finite shattering bound](Erdos142TernaryShattering.lean)

A uniform global permutation can be sampled by selecting a coset of the subgroup of independent powers of $g$ in the target blocks, then uniformly sampling that subgroup. The estimates apply uniformly to every image of the initial $A$ under a coset representative, giving the global version.
