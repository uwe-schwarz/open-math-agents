# Slice rank on unordered integer progressions

Let $X$ be a finite subset of the integers of size $N$, let $k\ge3$, and let
$T:X^k\to F$ be a tensor over any field. Assume every $T(x,\ldots,x)$ is nonzero
and every other nonzero entry is a permutation of a nonconstant integer $k$-term
arithmetic progression. The weights can vary arbitrarily, and each nonconstant
progression can have any number of its permutations present.

Write $\operatorname{sr}$ for slice rank and $T^{\boxtimes h}$ for the grouped
tensor power, with one mode per position in the progression. Then

$$
  \operatorname{sr}(T^{\boxtimes h})\ \ge\ (N/C_k)^h
  \qquad(h\ge1),\qquad C_k=1+32 k^3(k-1)k!.
$$

For $k=3$ one can take $C_3=289$, or $C_3=97$ when the support is symmetric.
In fact the asymptotic monomial subrank of $T$ is at least $N/C_k$. Minimizing
the single-tensor slice rank over all these weights therefore incurs a linear
lower bound for each fixed $k$.

## An ordered restriction with a large matching

Choose a maximal family of $m$ nonconstant support tuples whose underlying sets of
integer labels are pairwise disjoint. Deleting the $km$ labels in these tuples
leaves a diagonal tensor of size $N-km$. Classify the matched tuples by the
permutation that orders their entries, identifying an ordering with its reversal.
One class contains at least $m/R$ tuples, with $R=k!/2$. Relabel its modes so that
every matched tuple in the class has entries $x_j=a+jd$, $0\le j<k$, for some
signed nonzero integer $d$.

Set $\delta=1/(16k)$, and let $I_j\subset\mathbb R/\mathbb Z$ be the open arc
of radius $\delta$ about $j/(2k)$. Choose $\theta,\beta$ independently with
uniform circle measure. Restrict mode $j$ to the integers $x$ for which
$\theta x+\beta\in I_j$.

Every support tuple surviving the restriction is an arithmetic progression in the
designated mode order. The arcs are disjoint, excluding constant tuples.
If a permutation $\pi$ orders a surviving tuple into a progression, then the circle
points in positions $\pi(i),\pi(i+1),\pi(i+2)$ have zero second difference modulo
one. Thus the distance to the nearest integer of

$$
  \frac{\pi(i)-2\pi(i+1)+\pi(i+2)}{2k}
$$

is less than $4\delta<1/(2k)$. The numerator has absolute value at most $2(k-1)<2k$,
so it is zero. The list of positions $\pi(i)$ itself forms an arithmetic progression
and is therefore the identity or its reversal.

For a fixed matched tuple in the chosen class, $U=\theta a+\beta$ and
$V=\theta d-1/(2k)$ are independent uniform circle points. The nonzero integer
$d$ makes $\theta d$ uniform, and the independent shift makes $U$ uniform
conditional on $\theta$. Choose real representatives satisfying
$|U|<\delta$ and $|U+(k-1)V|<\delta$, taking the branch near $V=0$. The
parallelogram so defined embeds in the unit torus and has area

$$
 p_k=\frac{4\delta^2}{k-1}=\frac{1}{64k^2(k-1)}.
$$

Convexity gives $|U+jV|<\delta$ at every intermediate $j$. Averaging shows that
some ordered block contains a matching of size $M\ge p_k m/R$.

## From matching to slice rank

The support of the ordered block is an antichain in a product of linear orders.
Every ordered progression satisfies $\sum_j c_j x_j=0$ for
$c_j=(-1)^j\binom{k-1}{j}$, since the $(k-1)$-st difference of an affine
sequence vanishes. The coefficients are nonzero **integers** used only for ordering
the indices. Order mode $j$ by increasing $c_jx_j$. Two distinct comparable
support tuples would give distinct sums. Sawin and Tao's antichain formula identifies
the slice rank with the minimum number of coordinate hyperplanes covering the support.
The disjoint matching requires at least $M$ hyperplanes. [Sawin and Tao, Proposition 4](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/)

This also works in each grouped tensor power. Encode an integer word by a positional
sum with base greater than the diameter of $X$, so the encoding is injective on
$X^h$. Applying it to the $h$ coordinate equations gives the same antichain
ordering in the power of the ordered block. The product of the matchings has $M^h$
edges with distinct vertices in each mode. The power of the complementary diagonal
restriction has size $(N-km)^h$. Consequently

$$
  \operatorname{sr}(T^{\boxtimes h})^{1/h}
    \ge \max\{N-km,p_km/R\}\ge \frac N{1+kR/p_k}.
$$

The extraction of an ordered block occurs before tensoring. The support of the
original power allows different permutations in different coordinates.

## The constant for triples

For $k=3$, fix the most frequent midpoint mode among the matched tuples.
At least $m/3$ have that midpoint mode. For symmetric support, orient each chosen
unordered triple with this mode as midpoint, retaining all $m$.

Use arcs $A=(-1/8,1/8)$ and $B=1/2+A$ modulo one. Restrict the proposed midpoint
to $B$ and both endpoints to $A$ under the random map $x\mapsto\theta x+\beta$.
If an entry from $A$ were the midpoint, the second difference would lie strictly
within distance $1/2$ of $1/2$, so could not be zero modulo one. For a matched
triple $(y-d,y,y+d)$, put $U=\theta y+\beta-1/2$ and $V=\theta d-1/2$.
These variables are independent uniform, and $|U|+|V|<1/8$ puts the triple in
the block. This diamond has area $1/32$. Thus $M\ge m/96$, or $M\ge m/32$
for symmetric support. Combining with $N-3m$ gives the stated $289$ and $97$.

## Asymptotic monomial subrank

For a support relation, a free diagonal of size $q$ is a matching of $q$ edges
whose occupied vertex sets induce precisely these edges. It gives a diagonal
restriction over every field, with the weights normalized by rescaling one mode.
Let $Q_{\rm mon}$ be the maximum size of such a free diagonal. We show that an
ordered progression block with a matching of size $M\ge1$ satisfies

$$
  \lim_{h\to\infty} Q_{\rm mon}(T^{\boxtimes h})^{1/h}\ge M .
$$

Retain the $M$ matched labels in each mode of the block. For $M\mid h$, keep
only the words in each mode in which each of its labels occurs exactly $h/M$
times. Each mode has $V_h=h!/((h/M)!)^M=M^{h-o(h)}$ words for fixed $M>1$.
The product matching still matches every word. Simultaneous permutations of the
$h$ positions preserve the restricted support and act transitively on each mode.
Writing $E$ for the total number of edges, every vertex has degree $D=E/V_h\ge1$.

By Bertrand's postulate choose a prime $p>\max(2\operatorname{diam}(X)+1,2kD)$
with $p=O_{X,k}(D)$. There is a set $B\subset\mathbb F_p$ with no nonconstant
three-term arithmetic progression and $|B|/p\ge\exp(-O(\sqrt{\log p}))$.
For instance apply Behrend's integer construction in the first third of the
residue interval, where a modular progression would lift to an integer progression.
[Behrend, *On sets of integers which contain no three terms in arithmetical progression*](https://doi.org/10.1073/pnas.32.12.331)

Choose independent uniform $s,t\in\mathbb F_p$ and $c\in\mathbb F_p^h$.
Keep the vertices $w$ in mode $j$ with $H_j(w)=s+c\cdot w+jt\in B$.
On an ordered edge $(a,a+v,\dots,a+(k-1)v)$ the hashes form a progression with
difference $t+c\cdot v$. Consequently the edge survives with probability
$|B|/p^2$, since the gap must vanish and the initial value must land in $B$.

Distinct edges sharing a vertex have different integer difference vectors. Those
vectors remain distinct modulo $p$ by its diameter bound. For two such edges,
the augmented vectors $(1,v),(1,v')$ are linearly independent over $\mathbb F_p$.
Their two gap equations therefore hold with probability $p^{-2}$. Conditional on
the gaps vanishing, the shared vertex has a uniform hash because of $s$, so the
joint survival probability is $|B|/p^3$. Every edge has at most $k(D-1)$ other
edges sharing a vertex. Subtracting all surviving ordered collision pairs gives

$$
 \mathbb E[\#\text{ isolated edges}]
 \ \ge\ E\frac{|B|}{p^2}\left(1-\frac{kD}{p}\right)
 \ \ge\ \tfrac12 V_h\frac{D}{p}\frac{|B|}{p}.
$$

Here $D/p$ is bounded below by a positive constant depending only on $X,k$,
and $D\le V_h^{k-1}$, so $\log p=O_{X,k}(h)$. Some restriction has
$M^{h-o(h)}$ isolated edges when $M>1$, giving a free diagonal of this size.
The case $M=1$ is immediate. Supermultiplicativity of free diagonal size gives
the asserted limit, already determined by the subsequence of multiples of $M$.
Together with the complementary diagonal restriction this proves the asymptotic
monomial subrank lower bound $N/C_k$.

For three modes, the same asymptotic argument also follows from Strassen's tight
support theorem. The uniform distribution on the matching gives entropy $\log M$
in each marginal. The hashing proof above uses the affine coordinate formula
$a+jv$ in every mode and applies at all orders. [Christandl, Vrana and Zuiddam, *Universal points in the asymptotic spectrum of tensors*](https://ir.cwi.nl/pub/27873/27873.pdf)

## Other fixed integer patterns

The ordered-block and power slice-rank argument also applies to permutations of
one fixed pattern of distinct integers $a_0,\ldots,a_{k-1}$, with allowed tuples
$x_j=u+a_jd$, $d\in\mathbb Z$. Center the arcs at $a_j/Q$ for an integer
$Q$ sufficiently large in terms of the pattern. To distinguish permutations,
use the integer affine relations

$$
 (a_1-a_0)(x_j-x_0)-(a_j-a_0)(x_1-x_0)=0.
$$

A permutation of the centers either preserves all these relations, giving an
affine image of the same pattern, or yields a nonzero residue modulo $Q$ in
some relation. Take $Q$ larger than the absolute values of these finitely many
integer discrepancies and use arcs narrow enough to preserve their separation.
An affine self-bijection of a finite subset of the line is the identity or a
reflection; either order satisfies all the designated affine relations. A matched
tuple has a positive probability depending only on the fixed pattern of landing
in the designated arcs, by taking $\theta d$ close to $1/Q$ and
$\beta+\theta u$ close to zero.

Finally choose a rational vector $(c_j)$ with every entry nonzero and
$\sum c_j=\sum c_ja_j=0$. Such vectors exist because each coordinate occurs
nontrivially in a three-column relation for the matrix with columns $(1,a_j)$;
its rational nullspace cannot be covered by finitely many proper coordinate
hyperplanes. Clearing denominators gives the antichain certificate. The same
matching proof yields a positive linear constant depending only on the pattern.

## Relation to published results

Sawin and Tao's Proposition 4 supplies the support theorem for an ordered
antichain. Karingula and Lovett prove maximal slice rank for tensors faithfully
representing the ordered progression relation of length $k\ge4$ in finite
abelian groups, and they point out that the ordered integer case is covered by
Sawin and Tao for $k\ge3$. Their faithful-support theorem prescribes every
nonzero progression entry. The argument above permits arbitrary missing
nonconstant entries and handles all permutations simultaneously in the integers.
I did not find the unordered integer statement in these sources.
[Karingula and Lovett, *Limitations of the slice rank method in additive combinatorics*, §1.3](https://arxiv.org/html/2609.27044v1#S1.SS3)

## Relaxed support for digit products

For a larger tensor of order $s\ge3$, one can allow a nonconstant tuple whenever
*some* three of its entries form a nonconstant progression. A single block with a
fixed progression among three modes then has unrestricted extra modes. The preceding
antichain proof uses an order condition in every mode.

There is a separate full-rank obstruction for a digitwise product in this relaxed
model. Let $X\subset\mathbb Z$ be a finite digit alphabet, $\Gamma\subset X^s$ the
support of a single tensor with all diagonal entries nonzero, and
$D\ge1+s\binom{s-1}{2}$. Suppose every nonconstant tuple of its grouped $D$-th
power contains a nonconstant *coordinatewise* three-term progression among three
distinct modes. This is precisely the necessary condition for the fitting rule on
digits in a base greater than $2\operatorname{diam}(X)$, because an integer midpoint
equation then holds if and only if it holds in every digit. Under this assumption,
for every $h\ge1$ the grouped $h$-th power has slice rank exactly $|X|^h$.

First consider any subfamily $\Gamma'\subset\Gamma$ containing a nonconstant row.
Some triple of mode positions, with a specified midpoint, must satisfy its midpoint
equation on *every* row of $\Gamma'$ and be nonconstant on at least one of them.
Otherwise choose one violating row for each proposed triple whose equation fails
somewhere in $\Gamma'$, and one additional nonconstant row. These use at most $D$
digit positions. Pad to $D$ by repeating the additional row. The resulting tuple is
nonconstant. Every proposed triple either fails its equation in a chosen digit or
is constant in every chosen digit, contradicting the assumption.

We now assign each mode a linear order on $X$, increasing or decreasing. Initially
the set $S$ of assigned modes is empty. At each step consider the rows of $\Gamma$
whose entries in $S$ all agree with each other. If a nonconstant row remains, use
the preceding paragraph to obtain a common midpoint equation which is nonconstant
somewhere in this family. Its triple contains a mode outside $S$. For each new
mode in the triple prescribe the increasing order at an endpoint and the decreasing
order at the midpoint, and add these modes to $S$. Continue until only constant
rows remain, then order any unused modes arbitrarily.

Consider a support row dominating a diagonal row $(x,\ldots,x)$ in this product
order. Inductively every already assigned position equals $x$. In the current
midpoint equation subtract $x$ from all three entries. Terms at old positions
are zero, and every term at a new position is nonnegative by its prescribed order.
Their sum is zero, forcing each new position to equal $x$. At the end the only
dominating row is the diagonal itself. Each diagonal row is thus maximal in the
support. Sawin and Tao's Proposition 4 bounds the slice rank below by the covering
number of the maximal elements, at least $|X|$ in this case.

The same induction works for words in the $h$-th power, comparing their signed
positional encodings. Agreement in an assigned mode with the diagonal word implies
digitwise agreement there, so each individual digit satisfies the next selected
midpoint equation. Its positional sum gives the required equation of words. Thus
all $|X|^h$ diagonal entries in the power are maximal, proving the claim.
