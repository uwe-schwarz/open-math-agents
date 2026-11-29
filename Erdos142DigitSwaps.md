# Digit permutations and growth of progression-free sets

Write a triple of binary words as columns, with signed column defects $x_i+z_i-2y_i$ in $\{0,1,-1,2,-2\}$. Read the least significant column first. Starting with carry zero, the next carry equals half the sum of the incoming carry and the column defect. A genuine midpoint requires every carry to be integral and the final carry to vanish.

## Global binary permutations

Every accepted signed word decomposes uniquely into zero singletons and two types of blocks.

- A $+2$ followed by any number of $+1$ and a final $-1$.
- A $-2$ followed by any number of $-1$ and a final $+1$.

Let the five multiplicities be $n_0,u_+,u_-,s_+,s_-$ for defects $0,+1,-1,+2,-2$. Define $C(a,b)$ as the number of weak compositions of $a$ into $b$ parts, taking $C(0,0)=1$ and $C(a,b)=0$ if $a<0$. The number of accepted signed words is

$$
\binom{n_0+s_++s_-}{n_0,s_+,s_-}
 C(u_+-s_-,s_+)\,C(u_--s_+,s_-).
$$

The multinomial orders the singletons and blocks. Each weak composition allocates the interior letters of its designated sign among those blocks. Dividing by the multinomial counting every ordering of the five original multiplicities gives the exact probability of a midpoint under a uniform common permutation of binary positions.

A further independent common XOR mask randomizes the signs at each nonzero column. Put $r=u_++u_-$ and $s=s_++s_-$. The exact probability becomes

$$
 2^{-r}\binom{r-1}{s-1}/\binom nr\qquad(1\le s\le r).
$$

Each signed block starts with one of the $s$ columns of magnitude two and uses a positive number of the $r$ columns of magnitude one. The number of favorable unsigned orderings is $\binom{n-r}{s}\binom{r-1}{s-1}$. For each of them, the starting signs of the $s$ blocks determine every sign. All remaining nonconstant cases have probability zero.

For every $B_n\subseteq\{0,1\}^n$ of size $2^{n-o(n)}$, either randomization produces $2^{2n-o(n)}$ expected ordered nonconstant progressions. Almost all ordered triples from $B_n$ have the five signed multiplicities within $o(n)$ of $n(1/4,1/4,1/4,1/8,1/8)$. The unrestricted exceptional proportion is at most $10\exp(-2\eta^2 n)$ for deviations exceeding $\eta n$, by applying Hoeffding's inequality to each column type. Choose $\eta=o(1)$ with $\eta^2 n/(n-\log_2|B_n|+1)\to\infty$. Stirling's formula gives probability $2^{-n+o(n)}$ uniformly on the typical proportions in both formulas. The upper bound $2^{2n}$ on the number of ordered progressions completes the exponent estimate. This applies to two copies of any near-maximal three-term-progression-free interval set by Behrend's lower bound. At Behrend-scale source densities a six-bit argument also controls how many vertices must be erased after a random permutation. [Proof of the vertex-cover bound](Erdos142RandomDigitErasure.md)

## Separated simultaneous swaps

Represent words in base eight. At each column independently exchange the two low binary positions, and allow each resulting word both values of a new highest bit. For a fixed source tuple, a column is active if its exchange displacements along that tuple have a nonzero second difference. Any nonempty set of masks making the tuple an arithmetic progression is an entire coordinate subcube, with one forced choice at each active column.

To see uniqueness, compare the arithmetic progression equations of two successful masks. At every consecutive triple of sites, the difference of the weighted sums of local displacements is divisible by $8^t$. Each coefficient has absolute value at most four. Reducing modulo eight, dividing by eight and repeating forces every coefficient to vanish. Conversely a change at an inactive column adds an affine function of the site index and preserves every second difference. Injectivity of the two-copy placement keeps any tuple with at least two different source words nonconstant. Lean verifies the exact count and the resulting weighted obstruction for arbitrary finite sources. [Formal proof](Erdos142DigitSwaps.lean)

## Independent reflections in odd radix

Write $N=q^t$ with odd $q\ge3$ and $t\ge1$. Independently reflect the digit at position $i$ by $a\mapsto q-1-a$, with sign $\epsilon_i=-1$ for a reflection. Adjoin a free high binary digit to each output. At each consecutive triple along a candidate source tuple, let $\delta_i$ be its digit second difference, an integer between $-2(q-1)$ and $2(q-1)$.

A necessary local test at every column and every triple is that $\delta_i=q u_i-v_i$ for $u_i,v_i\in\{-1,0,1\}$. Such pairs are unique since $q\ge3$. Indeed, in a lifted progression, the partial signed sum divided by its modulus is an integral carry, and its absolute value is strictly below two by summing the geometric series. Each carry $c_i$ satisfies $q c_{i+1}-c_i=\epsilon_i\delta_i$. Apply the decomposition simultaneously to obtain vectors $u_i,v_i$ indexed by the consecutive triples. The complete tests for a lifted progression are $v_0=0$, the boundary equations

$$
 \epsilon_i u_i=\epsilon_{i+1}v_{i+1}\qquad(0\le i<t-1),
$$

and existence of binary top digits whose second differences are $-\epsilon_{t-1}u_{t-1}$. The tests suffice by telescoping. The last test is independent of the top sign, since complementing every binary digit negates its second differences.

For a viable tuple each nonzero boundary therefore fixes exactly one adjacent sign ratio $\epsilon_i\epsilon_{i+1}$. All these ratios can be chosen independently. If their probabilities of being negative are $p_i$, the tuple's probability of surviving equals

$$
 \prod_{i\;\mathrm{forced\ negative}}p_i\,
 \prod_{i\;\mathrm{forced\ positive}}(1-p_i).
$$

This yields a source-dependent sufficient construction for any $k\ge3$. Sum these probabilities over the nonconstant ordered source tuples that pass the structural and top-digit tests. If the sum is $E$, some sign choice produces a cap of size at least $2|A|-2E$ after deleting both copies of the first site of each successful tuple. The same bound applies after any preliminary erasures. It leaves open whether near-maximal sources admit choices for which the total erasure cost is $o(|A|)$.

For $q\ge5$, the actual integer second difference identifies every forced negative boundary without reading the full tuple. Summing the digit decompositions gives the vector identity

$$
 \Delta x=q^t u_{t-1}+\sum_{i=1}^{t-1}q^i(u_{i-1}-v_i).
$$

A positive ratio makes the coefficient zero. A forced negative ratio gives $2u_{i-1}$, a nonzero vector whose entries belong to $\{0,2,-2\}$. These signed coefficients are recovered uniquely from $\Delta x$ by repeated reduction and division by $q$, since any difference of coefficients has magnitude at most four. This groups the weighted construction by the source's ordinary defects. The set of forced positive boundaries can still vary within a group.

## Allowing every insertion cut

Insert a binary digit after the lowest $\ell$ ordinary digits, at any cut $0\le\ell\le t$. Carry for each ordinary source digit still has the unique oriented decomposition above. At the inserted binary digit, the carry changes from $c$ to $c'$ with $2c'-c$ equal to the second difference of the inserted bits. In particular $|2c'-c|\le2$ coordinatewise.

In radix $q\ge3$, if the same triple works at two distinct cuts, under possibly different reflection choices, it already forms a midpoint before insertion in either of those reflected sources. At the first cut the other successful chart has an ordinary boundary, so the absolute values of its incoming and outgoing carries coincide. Uniqueness of the ordinary digit decompositions shows the same absolute values in the first chart. Two carries of equal magnitude at a binary boundary must agree, since reversing a nonzero carry would require an inserted-bit second difference of magnitude three. The inserted digit may therefore be removed.

For $q\ge5$ a stronger version applies even to *different* triples having the same raw integer second difference. Its balanced expansion with coefficients in $\{-2,-1,0,1,2\}$ has even coefficients everywhere except possibly at the insertion cut. At that cut an even coefficient would mean incoming and outgoing carries have equal parity. Both lie in $\{-1,0,1\}$, and the binary-boundary bound then forces equality again. Every newly created progression consequently has an odd coefficient at its insertion cut, which is determined by the ordinary integer defect and is independent of both the chosen digit reflections and any source translation that keeps the words in range. For longer progressions apply this result to their consecutive triples. [Formal proof](Erdos142CarryCut.lean)

A fixed deficit for doubling requires a matching at every cut even if different signed charts are used for the cuts. The newly created obstructions for distinct cuts must use different integer defects. Progressions already present in a reflected source are the remaining obstruction to extending this separation to all of its witnesses.

## Simultaneous obstructions at near-optimal logarithmic density

For every $k\ge3$ let $L=k-1$ and $m=2L-1$. Take any positive radix $q$ divisible by $2Lm$, any $t\ge1$, and $N=q^t$. There is an actual $k$-progression-free $V\subseteq[0,N)$ with

$$
 |V|\ge \left(\frac{L}{2m}\right)^t r_k(N)
$$

such that every digit-reflected image of $V$ remains $k$-progression-free. At every insertion cut in every one of those images, the doubled placement contains at least $|V|/L$ progressions with pairwise disjoint original supports.

Start with a maximizing cap in $[0,N)$. For each ordinary source digit other than the highest, record its half of $[0,q)$ and its residue modulo $m$. For the highest digit record its bin in the partition of $[0,q)$ into $2L$ equal intervals and its residue modulo $m$. Keep the largest simultaneous class, of size at least $r_k(N)/(L(2m)^t)$. In each digit subtract its smallest allowed value in the chosen bin and residue. This translates the entire class by one fixed integer. The resulting core $C$ has digit values divisible by $m$ in $[0,q/2)$, or in $[0,q/(2L))$ at its highest position.

Set

$$
 V=C+\sum_{i=0}^{t-1}q^i\{0,\ldots,L-1\}
       +(N/L)\{0,\ldots,L-1\}.
$$

Write the added ordinary digits as $e_i$ and the extra highest digit as $f$. The representation is unique. In every lower digit, reduction modulo $m$ recovers $e_i$. At the highest digit, each of the $L$ choices of $f$ occupies a disjoint interval of width less than $q/(2L)$, and $m$ divides the spacing $q/L$. No sum crosses an ordinary digit boundary. This proves the cardinality bound.

For each consecutive triple in a putative $k$-term progression in a digit-reflected image of $V$, take its signed digit second differences. Every lower digit ranges over an interval of width less than $q/2$. Reducing modulo $q$ forces its second difference to vanish. Dividing by $q$ and repeating reaches the top digit, whose second difference then vanishes too. Reflections negate the corresponding digit second differences, so the original integer digit second differences vanish. Modulo $m$, this gives $\Delta e_i=0$ since $|\Delta e_i|\le2(L-1)<m$. In the top digit it then gives $\Delta f=0$, since the absolute core digit second difference is strictly below the spacing $q/L$. Across $k=L+1$ samples every integral affine function with values in $[0,L)$ is constant. The remaining core trajectory is an ordinary arithmetic progression in $C$, so it too is constant.

At cut $i<t$, fix all coordinates other than $e_i$. The $L$ source sites are spaced by $q^i$, in forward or reverse order under digit reflections. Inserting the free bit below that digit doubles the spacing and fills in the intermediate sites. The resulting $2L$ consecutive slots contain a $k$-term progression. These $L$-site fibers partition $V$. At the top cut, vary $f$ instead. Its $L$ slots are spaced by $N/L$ and their translates by $N$ give $2L$ consecutive slots at that same spacing. Each obstruction is newly created since the reflected source is a cap.

By Szemerédi's theorem choose $t\to\infty$ and $q$ sufficiently large at each $t$ to ensure $t=o(\log(N/r_k(N)))$. The constructed caps then satisfy $\log(N/|V|)\sim\log(N/r_k(N))$. This condition allows losses exponential in $t$ in the cardinality ratio, which is precisely what prevents these examples from settling the relative asymptotic.
