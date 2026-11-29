# How much does digit permutation symmetry cost in Erdős #142?

Fix an integer base $b\ge2$. Write each element of $[0,b^L)$ in exactly
$L$ digits, allowing leading zeros. Let $S_b(L)$ be the largest size of a
three-term-progression-free subset invariant under every permutation of the
digit positions. Then
$$
  \lim_{L\to\infty} S_b(L)^{1/L}=\lceil b/2\rceil.
$$
For unrestricted subsets the corresponding limit is $b$, by Behrend's
lower bound. Thus imposing this symmetry loses an exponential factor at each
fixed base. The proof below concerns ordinary integer progressions, including
carries between positions. It gives no upper bound of the same size for
unrestricted subsets. No claim of priority is intended.

## Lower bound

Set $m=\lceil b/2\rceil$ and use digits $0,\dots,m-1$.
In an integer equation $X+Z=2Y$, neither side carries, since
$2(m-1)<b$. The equation holds in every coordinate. If the three digit
vectors have the same sum of squares, the midpoint identity forces them
to coincide. There are at most $1+L(m-1)^2$ possible sums of squares.
The largest level set is invariant and has at least
$m^L/(1+L(m-1)^2)$ words.

## A forbidden digit histogram

Fix any alphabet $D\subseteq\{0,\ldots,b-1\}$ of size $m+1$.
We construct three distinct integers in progression with the same digit
histogram supported in $D$. A histogram records the number of copies of
each digit.

For each $y\in D$, choose $a_y,c_y\in D$ with
$a_y+c_y\equiv2y\pmod b$ and $a_y\ne y$. Indeed,
$D\cap(2y-D)$ in the cyclic group has at least $2|D|-b\ge2$ elements,
one of which is $y$. Allow $a_y=c_y\ne y$ in an even base.
The signed carry $q_y=(a_y+c_y-2y)/b$ belongs to $\{-1,0,1\}$.

Consider the finite chain which moves from $y$ to one of $a_y,c_y$
with equal probabilities. Restrict to a closed irreducible class. Its stationary
probabilities are positive. They are rational because the balance equations with
total mass one have rational coefficients and a unique solution on that class.
Clearing denominators gives positive integer multiplicities $w_y$. Set
them to zero off the class. For every digit $v$,
$$
  \sum_y w_y\bigl(\mathbf 1_{a_y=v}+\mathbf 1_{c_y=v}\bigr)=2w_v.
$$
Multiplying by $v$ and summing shows $\sum_y w_y q_y=0$.

The alphabet contains adjacent digits $t,t+1$, since at most $m$
digits can be chosen with no two adjacent. For each $y$ form the two-digit
integer blocks
$$
  U=a_y+bt,\qquad V=y+b(t+\mathbf 1_{q_y>0}),\qquad
  W=c_y+b(t+|q_y|).
$$
Here $U+W=2V$, since $q+|q|=2\mathbf 1_{q>0}$ for every possible carry.
Take $w_y$ copies of the triple $(U,V,W)$ and $w_y$ copies of
$(W,V,U)$ for each $y$. Concatenate the triples in the same order for
all three rows, treating each block as one base-$b^2$ digit. The resulting
integers are in progression by linearity. At least one block has different
low digits in the endpoint and middle, so the progression is nonconstant.

Stationarity makes the histogram of low digits identical in each row.
For the high digits, each endpoint row uses $t+1$ exactly
$\sum_y w_y |q_y|$ times and the middle row uses it
$2\sum_{q_y>0}w_y$ times. The two counts agree because the signed carries
sum to zero. Hence all three full histograms agree. Appending the same
additional digits to all three rows preserves the progression. Consequently
every histogram that dominates this witness coordinatewise contains a
nontrivial progression among its permutations.

## Counting

There are only finitely many choices for $D$ at fixed $b$. Choose $H$
larger than every individual digit count in the witnesses above. In any
permitted histogram at most $m$ digits can occur $H$ or more times.
All other symbols together occupy at most $C=b(H-1)$ positions. Choose a
set of $m$ symbols containing the frequent ones and choose the exceptional
positions. Every invariant progression-free set therefore has size at most
$$
  {b\choose m}\sum_{j=0}^{\min(C,L)}{L\choose j} b^j m^{L-j}
  = O_b((L+1)^C m^L).
$$
Taking $L$th roots proves the claimed limit. The constants in this
argument depend on the base.

## Exact binary case

For $L\ge2$, $S_2(L)=L$. For $L\ge4$ the following layer argument applies. The integers $6,9,12$, written in four
binary positions, all have exactly two ones. Padding them with identical
higher bits excludes every weight from $2$ to $L-2$. Thus the only
possible layers have weights $0,1,L-1,L$. The weight-one layer consisting of the powers
of two is progression-free. Including either endpoint with that whole
layer gives $0,1,2$ or $1,2^{L-1},2^L-1$. Including the weight-$(L-1)$
layer with it gives $1,2^{L-2},2^{L-1}-1$. Reflection gives the same
restrictions for the weight-$(L-1)$ layer. Using only the endpoints
gives two elements. The same layer argument applies for $L=3$, where there
are no intermediate weights to exclude. For $L=2$ the weight-one layer $\{1,2\}$ cannot be combined with either endpoint.
The two endpoints together also have size two.

## Computational check and scope

An exact rational-arithmetic computation on phi constructed witnesses
for every alphabet of size $\lceil b/2\rceil+1$ in bases 2 through 16,
22,254 alphabets in total. It checked the midpoint equation block by block,
nonconstancy, and equality of the three aggregate histograms. The proof for
arbitrary bases is the stationary-distribution argument above.

For the unrestricted problem, taking an entire histogram as soon as a single
word is present would add integers and could create progressions. Arbitrary
subsets of a histogram remain available, as do dimensions and bases that grow
together. Thus this rules out an extremal ansatz while leaving the asymptotic
equivalent for $r_3(N)$ undetermined.

Related work on fixed frequencies in finite-group products is by
[Elsholtz, Klahn and Lipnik](https://doi.org/10.1007/s10623-022-01145-w).
For the unrestricted lower construction see
[Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290).

## Consecutive binary blocks

For a word of $n$ binary digits, including leading zeros, let its
$\ell$-gram histogram record the number of occurrences of every length-$\ell$
binary word in consecutive positions. Occurrences may overlap. Allow the
first and last $\ell-1$ digits as additional information. Write
$m=4\ell+1$ and $H=\lfloor n/(2m)\rfloor$. Any three-term-progression-free
union of the resulting classes has density at most
\[
2\exp(-H2^{-m}).
\]

Indeed, set $a=\ell+1,\ b=a+\ell,\ c=b+\ell$ and $m=c+\ell$. The integers
\[
x=2^b-2^a,\qquad y=2^{c-1}-2^{a-1},\qquad z=2^c-2^b
\]
satisfy $x+z=2y$ and $x<y<z$. For $v=x,y,z$ let $w_v$ be its $m$-bit word
and $\bar w_v$ its bitwise complement. Each $w_v$ has a single run of ones,
with both zero runs and the one run of length at least $\ell$. All three
begin and end with $\ell$ zeros. The words $\bar w_v$ begin and end with
$\ell$ ones. The combined histogram of $w_v$ and $\bar w_v$ is independent
of $v$. Each pair has $m$ ones and $m$ zeros in total and the same ordered
transition counts. A mixed length-$\ell$ window crosses exactly one
transition, and its multiplicity therefore depends only on the transition
counts. The combined number of all-one windows is the total number of ones
minus $\ell-1$ times the number of one runs. The all-zero count follows
by complementation.

Suppose an $n$-bit word contains $w_y$ and $\bar w_y$ at disjoint positions
with binary place offsets $i,j$. Replacing the two blocks by $w_v,\bar w_v$,
for $v=x,y,z$, gives three words of identical global histogram and boundary
data. Indeed, all windows crossing a substitution boundary are unchanged.
The three integer values form a nonconstant progression because their
variable contribution is $2^iv+2^j(2^m-1-v)$ and $i\ne j$.
A progression-free union of classes must exclude every such word. Inspect
$H$ disjoint designated blocks in the first half and $H$ further blocks in
the second half for the respective two patterns. Independent unbiased bits
give a probability at most $2(1-2^{-m})^H$ of missing either, as claimed.

For example, if $\ell\le(1/8-\epsilon)\log_2 n$ for fixed $\epsilon>0$,
this bound decays faster than $\exp(-C\sqrt n)$ for every fixed $C$.

### Relative occupancy for arbitrary progression-free sets

Let $A_n$ be any progression-free subset of the $n$-bit integers and $B_n$
any union of the histogram classes above. Put $\beta_n=|B_n|/2^n>0$ and
$\lambda_n=H2^{-m}$. If $\lambda_n/(1+\log(1/\beta_n))\to\infty$, then
\[
\frac{|A_n\cap B_n|}{|B_n|}\longrightarrow 0 .
\]

To prove this, choose $t$ distinct designated positions in each half,
uniformly and in random order. Fix independent uniform bits outside these
$2t$ blocks. Pair corresponding positions in the two ordered lists and
plant $w_v,\bar w_v$ in each pair, independently allowing $v=x,y,z$.
The resulting $3^t$ words form an injective affine image of
$\{0,1,2\}^t$. All words have the same histogram and boundary data. Thus
either all belong to $B_n$ or none do. The fraction in $A_n$ is bounded by
$M(t)/3^t$, where $M(t)$ is the maximum cardinality of a subset of the
ternary cube with no three distinct collinear points. The density
Hales–Jewett theorem implies $M(t)/3^t\to0$. [Polymath, Density Hales–Jewett and Moser numbers](https://arxiv.org/abs/1002.0374)

Here is the uniform-measure comparison needed to apply that bound inside
$B_n$. Write $\lambda=\lambda_n$ and $L=1+\log(1/\beta_n)$. Choose
$\delta\to0$ and integer $t\to\infty$ so slowly that $\delta^2\lambda/L\to\infty$,
$t\delta\to0$ and $t^2/\lambda\to0$. Call a word typical if the three
$w_v$ counts in the first half's designated positions and the three
$\bar w_v$ counts in the second half's designated positions are all within
$\delta\lambda$ of $\lambda$. Under uniform bits each count has a binomial
law. Under any fixed ternary planting pattern the corresponding count
has a binomial law on $H-t$ free blocks plus a fixed integer at most $t$.
In either case the atypical probability is $O(\exp(-c\delta^2\lambda))=o(\beta_n)$,
uniformly in the planting pattern.

For a fixed planting pattern let $t_v$ be the number of occurrences of its
choice $v$, and let $N_v^+,N_v^-$ be the corresponding observed pattern
counts on the two sets of designated positions. The planted law's density
relative to uniform on an individual word equals
\[
 \frac{2^{2mt}}{(H)_t^2}
 \prod_{v=x,y,z}(N_v^+)_{t_v}(N_v^-)_{t_v},
 \qquad (s)_j=s(s-1)\cdots(s-j+1).
\]
On typical words the logarithm of this ratio is
$O(t\delta+t^2/\lambda)=o(1)$, uniformly in the ternary pattern. This
also holds for the mixture obtained by choosing a uniform cube vertex.
Consequently every event has planted probability equal to its uniform
probability times $1+o(1)$, with additive error $o(\beta_n)$. Applying
this to $A_n\cap B_n$ and to $B_n$ transfers the cube occupancy bound
to the claimed ratio.

### Long progressions inside the same classes

There is also a comparison with the ordinary interval extremum. Let
$B_n$ be a union of consecutive $\ell$-gram histogram classes as above,
of density $\beta>0$, and put $L=1+\log(1/\beta)$. For $t\ge2$ put
$h=\lceil\log_2(t2^\ell)\rceil,\ b=2^h,\ m=h+1+2\ell$. There are
absolute constants $c,C>0$ such that, if

$$
t^2 2^{4\ell}m\bigl(L+\log(2n)\bigr)\le cn,
$$

then every three-term-progression-free $A\subseteq[0,2^n)$ satisfies

$$
|A\cap B_n|\le C\frac{r_3(t)}{t}|B_n|.
$$

For a label $0\le s<b+t$ encode $s$ as its $h+1$ binary digits with
$\ell$ additional zeros on each end. Denote this $m$-bit word by $u_s$.
For each $0\le j<t$, consider the $b$ words $u_{j+i}$ with $0\le i<b$.
Their low $h$ data bits run through each $h$-bit string exactly once.
Exactly $j$ of the words have their high data bit equal to one,
and each of those has at least $\ell$ initial zeros in its low data bits.
The change in histogram produced by switching this high bit from zero to
one is therefore the same fixed vector in each of the $j$ affected words.
The sum of their histograms has the form $K+jE$ for fixed vectors $K,E$.
Adding a second list $u_{t-1-j+i}$ for $0\le i<b$ makes the combined
histogram independent of $j$. Padding keeps all external windows unchanged.

Take $H=\lfloor n/(2m)\rfloor$ designated disjoint positions of length $m$
in each half. Plant the first list in $b$ uniform, ordered, distinct
positions in the first half, and the second in the second half, independently.
Outside the chosen positions use independent, uniform bits. Holding
the choices of positions and outside bits fixed while varying $j$ gives an
ordinary $t$-term progression. Its difference is nonzero because the sums
of binary place weights at the two disjoint sets of positions are different.
All its words have the same histogram and boundary. A random point of this
progression therefore satisfies
$\Pr(A\cap B_n)\le (r_3(t)/t)\Pr(B_n)$.

We compare this random-point law with uniform bits. For each fixed $j$, the
$b$ planted labels in either half are distinct. In one half, writing $N_s$ for
the counts of the selected labels and $\lambda=H2^{-m}$ for their uniform
means, the density ratio of the planted law to the uniform law is
\[
 \frac{H^b}{(H)_b}\prod_{s\ {\rm selected}}\frac{N_s}{\lambda}.
\]
Put $T=C_0(L+\log(2n))$ with a sufficiently large absolute $C_0$. The
hypothesis ensures $bT\le c_0\lambda$, with $c_0$ as small as desired
by choosing $c$ small. Under uniform bits, the individual $N_s$ are
binomial, as is their sum. Under planting, each is one plus a binomial
on the remaining $H-b$ blocks, and the sum is $b$ plus a binomial.
Thus under either law, except on a set of probability at most
$O(n\exp(-T))$ after adjusting absolute constants, every $N_s$ differs
from $\lambda$ by $O(\sqrt{\lambda T})$ and their sum differs from
$b\lambda$ by $O(\sqrt{b\lambda T}+b)$. A Taylor expansion of the logarithm
of the displayed ratio bounds its absolute value by
\[
 O\!\left(b^2/H+\sqrt{bT/\lambda}+b/\lambda+bT/\lambda\right)=O(1).
\]
Apply the comparison in both halves and average over $j$. For any event,
its probability under the random-point law is within constant factors
of its uniform probability, with additive errors $O(n\exp(-T))$.
The constants in $T$ give $O(n\exp(-T))\ll\beta/t$; since $r_3(t)\ge1$,
the progression occupancy inequality proves the claim.

In particular, if $\ell\le(1/8-\epsilon)\log_2 n$ and
$\beta\ge\exp(-O(\sqrt n))$, one can take $t=\lfloor n^\epsilon\rfloor$.
The resulting conditional density upper bound is
$\exp(-c_\epsilon(\log n)^{1/9})$, by the interval upper bound of Bloom
and Sisask. [The Kelley–Meka bounds for sets free of three-term arithmetic progressions](https://arxiv.org/abs/2309.02353)

## Memory for ordered digit constructions

Let $A\subseteq[0,2^n)$ be any three-term-progression-free set of density
$e^{-L}$. Partition the binary digits into contiguous blocks of lengths
$m_1,\ldots,m_q$ in their ordinary order. Every cover of $A$ by $J$
Cartesian rectangles contained in $A$, using those blocks as coordinates,
satisfies
\[
\log J\ge \sum_{i=1}^q \log\frac{2^{m_i}}{r_3(2^{m_i})}-L.
\]
Indeed, in a nonempty rectangle, fix one value in every block except
the $i$-th. The remaining fiber is an affine image in the integers of the
entire $i$-th factor. That factor is therefore progression-free. Multiplying
the size bounds for the factors and summing over the cover gives the claim.
There is also an entropy form. If a uniform point of $A$ has conditionally
independent blocks given a discrete latent variable $Z$, then the support
given each value of $Z$ of positive probability is a rectangle inside $A$.
Consequently $H(Z)$ is at least the same right-hand side, by the entropy
chain rule and the support size bounds.

In particular suppose membership in $A$ can be recognized by reading the
bits in order with at most $w$ possible states at each bit boundary.
The transition rules may depend arbitrarily on the position. Fixing all
$q-1$ internal block-boundary states gives a rectangle, since the choices
of words implementing the specified transitions in separate blocks are
independent restrictions. The first block starts at the machine's initial
state and the last may end at any accepting state. Thus $J\le w^{q-1}$.
The same covering argument works when several accepting paths are allowed.

The known bound $\log(2^m/r_3(2^m))\ge c m^{1/9}$ for all sufficiently
large $m$ now gives
\[
 L\ge c'\frac{n}{(\log(2w))^8}
\]
whenever $n\ge C(\log(2w))^9$ for a sufficiently large absolute $C$.
Take full block lengths $m$ equal to a sufficiently large fixed multiple
of $(\log(2w))^9$, so each full block contributes at least $2\log(2w)$
while each internal boundary costs at most $\log w$. A shorter final
block contributes a nonnegative term. There are $\lfloor n/m\rfloor$
full blocks. In particular, every progression-free family with
$L\le C_0\sqrt n$ requires $w\ge\exp(c_{C_0} n^{1/16})$ for all sufficiently
large $n$. This complexity conclusion applies to unrestricted integer sets,
while its extremal input is the known interval upper bound.
[Bloom and Sisask](https://arxiv.org/abs/2309.02353)
