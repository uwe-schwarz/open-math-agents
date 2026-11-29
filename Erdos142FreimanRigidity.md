# Freiman dimension of progression-free sets near the extremal size

Write $r(N)$ for the largest cardinality of a three-term-progression-free subset of $[0,N)\cap\mathbb Z$. Call a finite set $X\subset\mathbb Z$ **Freiman-rigid** if every function $F:X\to\mathbb R$ satisfying

$$a+b=c+d\implies F(a)+F(b)=F(c)+F(d)\qquad(a,b,c,d\in X)$$

agrees on $X$ with an affine function. For a set of at least two points, this is Freiman dimension one over the reals.

## A rigid extension of an arbitrary progression-free set

Let $k\ge3$ and $D=(3^k-1)/2$. Every nonempty progression-free $A\subset[0,D]\cap\mathbb Z$ has a translate inside a progression-free Freiman-rigid $X\subset[0,189D]\cap\mathbb Z$. The number of added points is at most $2^k+k+14$.

First build the two sets of low digits

$$C=\left\{\sum_{i=0}^{k-1}e_i3^i:e_i\in\{0,1\}\right\},\qquad
B=\{0,7\}\cup\{2\cdot3^i:0\le i\le k-2\}.$$

Both lie in $[0,D]$. In $C$, a midpoint equation splits into separate ternary digit equations, and each forces its three digits to agree. The even part of $B$ is contained in $2C$. Adding the odd point $7$ preserves progression-freeness. It cannot be an endpoint with the other two points even. As a midpoint it would require two even members summing to $14$, while the only even members below $14$ are $0,2,6$.

Use the following high digits, all of which will carry low digit zero.

$$P=\{0,4,10,12,28,32,34,48,66,75,79,81,89,94\}.$$

They have two elementary properties.

- For each $p\in P$ in the displayed order, the minimum of $|x+z-2p|$ over $x,z\in P$ except $(x,z)=(p,p)$ is respectively $4,2,2,2,2,2,2,2,3,3,2,2,3,5$. Thus a nonconstant high-digit triple has defect of magnitude at least two.
- $P$ is Freiman-rigid. Each row in the table gives an identity $a+b=c+d$. In these rows, form a matrix with columns in the displayed order of $P$, by adding $1$ in columns $a,b$ and subtracting $1$ in columns $c,d$. After deleting the columns $0,4$, the absolute determinant is $4$. The identities therefore determine every value of a Freiman homomorphism from its values at $0,4$. The unique affine function matching those two values satisfies all the identities.

| $a$ | $b$ | $c$ | $d$ |
|---:|---:|---:|---:|
| 4 | 28 | 0 | 32 |
| 10 | 28 | 4 | 34 |
| 12 | 32 | 10 | 34 |
| 28 | 32 | 12 | 48 |
| 32 | 34 | 0 | 66 |
| 28 | 48 | 10 | 66 |
| 4 | 75 | 0 | 79 |
| 10 | 75 | 4 | 81 |
| 10 | 79 | 0 | 89 |
| 12 | 81 | 4 | 89 |
| 28 | 66 | 0 | 94 |
| 79 | 81 | 66 | 94 |

Set $M=2D$. Over $p=4,10,12$ use the low-digit sets $C,B,A-\min A$, respectively. Over each of $p=32,48$ use $\{0,D\}$, and over all other labels use $\{0\}$. Let $X$ consist of the integers $Mp+x$ so obtained. Its largest possible element is $94M+D=189D$. In a midpoint equation the low-digit defect has magnitude at most $2D=M$, so the high digits have defect at most one. The first property of $P$ forces all three high digits to agree. Each low-digit set is progression-free.

Let $F:X\to\mathbb R$ be a Freiman homomorphism. On the $C$ block, adding one occupied digit at a time shows

$$F\left(4M+\sum_i e_i3^i\right)=F(4M)+\sum_i e_i\lambda_i,\qquad \lambda_i=F(4M+3^i)-F(4M).$$

Indeed, whenever the $i$th digit of $u\in C$ is zero, the equality of sums $(u+3^i)+0=u+3^i$ gives precisely the required identity for the four low digits $u+3^i,0,u,3^i$ after translation.

Every integer $d\in[-D,D]$ has a unique balanced ternary expansion $d=\sum_i\epsilon_i3^i$ with $\epsilon_i\in\{-1,0,1\}$. Its positive and negative digit parts represent $d$ as a difference of members of $C$. Equal integer differences have equal $F$-differences, so throughout *every* block the derivative on a difference $d$ is

$$h(d)=\sum_i\epsilon_i\lambda_i.$$

The low digits $0,2\cdot3^i,2\cdot3^{i+1}$ in the $B$ block give

$$h(2\cdot3^{i+1})-h(2\cdot3^i)=h(4\cdot3^i)\qquad(0\le i\le k-3).$$

Here $h(2\cdot3^i)=\lambda_{i+1}-\lambda_i$ and $h(4\cdot3^i)=\lambda_i+\lambda_{i+1}$. It follows that $\lambda_{i+2}=3\lambda_{i+1}$. With $s=\lambda_1/3$ and $e=\lambda_0-s$, this gives $h(d)=sd+e\epsilon_0(d)$. Now $0,2,7$ in $B$ give $h(2)+h(5)=h(7)$. Their units digits in balanced ternary are $-1,-1,1$, so $e=0$. In particular $F(Mp+x)=F(Mp)+sx$ everywhere on $X$.

The values $F(Mp)$ agree with $u+tp$ on $P$ by its second property. Finally the equality

$$(48M+D)+(32M+D)=(81M+0)+(0M+0)$$

forces $2sD=t$, hence $F(Mp+x)=u+s(Mp+x)$. This proves rigidity.

Let $R(N)$ denote the maximum size under this rigidity requirement as well as progression-freeness. For every $n\ge6$, take the smallest $k\ge3$ with $D\ge n-1$. Then $D\le3n$ and $189D+1\le568n$. Consequently $R(568n)\ge r(n)$. For all sufficiently large $N$, partition $[0,N)$ into at most $569$ intervals of length at most $\lfloor N/568\rfloor$. Monotonicity and translation give

$$\frac{r(N)}{569}\le R(N)\le r(N).$$

Thus imposing characteristic-zero Freiman rigidity changes the logarithmic density deficit by at most an absolute additive constant. Whether a maximizer at a given interval length is itself rigid remains open in this argument.

## High-dimensional subsets inside every sufficiently large set

There is a complementary hereditary estimate. Fix $t\ge2$ and $N\ge2$, and let $q=\lceil N^{1/t}\rceil$. For every $A\subset[0,N)\cap\mathbb Z$, some integer shift $b\in[0,q^{t-1})$ gives a subset $A'\subset A$ of size at least $2^{1-t}|A|$ on which the $t$ base-$q$ coordinates of $x+b$ preserve all pair-sum equalities. The top coordinate here is the full quotient by $q^{t-1}$.

To see this, choose $b$ uniformly in that range. For each $x$ the bottom $t-1$ digits of $x+b$ form a uniform digit string. Keep $x$ if those digits all belong to $[0,\lceil q/2\rceil)$. The probability is $(\lceil q/2\rceil/q)^{t-1}\ge2^{1-t}$. On any retained set the bottom coordinate sums never carry, and the top quotient is an ordinary integer. The top quotient is at most $q$ because $N\le q^t$ and $b<q^{t-1}$.

If $A$ is progression-free and

$$|A|>2^{t-1}(q+1)^{t-2}r(q+1),$$

the retained subset from averaging has Freiman dimension at least $t$. Indeed, if its digit vectors had affine dimension $1\le s<t$, projection to $s$ suitable coordinates would be one-to-one on their affine hull. The inverse on the projected hull is affine, so the projected set remains progression-free. Each line in one coordinate contains at most $r(q+1)$ projected points. Counting the other coordinate choices bounds the total by $(q+1)^{s-1}r(q+1)$. For affine dimension zero the cardinality is at most one.

For example, if $r(N)\ge N\exp[-c\sqrt{\log N}]$ for all large $N$, then one may take $t=\lfloor a\sqrt{\log N}\rfloor$ for any fixed $a>0$ with $1/a>c+a\log 2$. In fact, $r(q+1)\le q+1$ and $\log(q+1)=(\log N)/t+o(1/t)$ in this regime. Every maximizer therefore has a subset of Freiman dimension at least $t$ retaining at least a fraction $2^{1-t}$. The rigid extension above explains how additional points can destroy those Freiman homomorphisms.

## Relative asymptotic on the original interval

In fact, the rigid extremal function satisfies

$$R(N)=(1-o(1))r(N).$$

The claim concerns ordinary Freiman homomorphisms over the reals. The proof below uses the sparse version of the calibrator, a short-path estimate for a random difference graph, and a count that attaches the calibrator to that graph. It gives no independent numerical estimate for either extremal function.

**Sparse calibration.** Given a list of $m$ positive integers at most $D=(3^k-1)/2$, there is a rigid progression-free set $Y\subset[0,189D]$ containing $0$ for which $Y-Y$ contains every listed integer, with $|Y|=O((m+k)k)$. In the first construction above use the singleton $\{0\}$ in place of the arbitrary input block. In its $C$ block retain just $0$, the $k$ individual powers, and digit-prefix chains ending at the positive and negative parts of each balanced ternary difference needed in the proof. These differences are the listed integers, $D$, $2,5,7$, and all $2\cdot3^i,4\cdot3^i$ used in the calibration identities. Each chain adds at most $k$ points. The parallelograms along each retained chain prove its digit-linear formula. In particular all uses of the difference function $h$ above still hold; for the $B$ block, comparison with its zero only requires the retained differences $2\cdot3^i$ and $7$. The high-digit argument is unchanged.

**Parameters.** Put $r=r(N)$, $\alpha=r/N$, and choose a maximizing $A\subset[0,N)$. Behrend's lower bound and the Kelley–Meka upper bound give $\alpha^{-1}=N^{o(1)}$ and $(\log N)^C=o(\alpha^{-1})$ for every fixed $C$. The latter also follows from [Bloom and Sisask](https://arxiv.org/abs/2309.02353). Let $s=\lceil\alpha^{-3/4}\rceil$, $H=\lfloor N/(\log N)^3\rfloor$, and $Q=\alpha s^2$. In particular

$$s=N^{o(1)},\quad s\alpha(\log N)^C=o(1),\quad
 E=C_0\sqrt{s}(\log N)^{3/2}=o(Q/(\log N)^C)$$

for every fixed $C$ and any fixed $C_0$. Fix a sufficiently small $\epsilon>0$, independently of $N$, and put $A_c=A\cap[\epsilon N,(1-\epsilon)N]$. Write $\gamma(\epsilon)$ for twice an upper bound for $r(\lceil\epsilon N\rceil+1)/r$, uniform in all large $N$. We can take $\gamma(\epsilon)\to0$ as $\epsilon\to0$. Indeed for $2LM\le N$ one has $r(N)\ge r(L)r(M)$ by using the no-carry block embedding $2L j+i$ of progression-free digits in $[0,M)$ and $[0,L)$. Take $L=\lceil\epsilon N\rceil+1$ and $M=\lfloor1/(4\epsilon)\rfloor$. Thus $|A_c|\ge(1-\gamma(\epsilon))r$. Constants below may depend on fixed $\epsilon$.

**Choosing the random points.** Draw independent uniform integer coordinates $u_1,\ldots,u_s,v_1,\ldots,v_s$ in $[0,N)$. Write $W_0$ for their union and $\mathcal D$ for the multiset of $s^2$ differences $u_i-v_j$. With probability $1-o(1)$ the following hold simultaneously.

1. Any two integer linear combinations of the coordinates whose coefficient vectors have total $\ell^1$ norm at most $12$ are equal only when the coefficient vectors agree (here the bound $12$ can equivalently be put on their difference, or replaced by any fixed constant). Indeed each nonzero relation of bounded norm has probability at most $1/N$, by conditioning on all but one coordinate, and there are $s^{O(1)}$ choices. In particular $W_0$ is progression-free and each member of $\mathcal D$ has multiplicity one.
2. Every interval of length $O(H)$ contains $O(sH/N+\log N)$ points of $W_0$, and therefore $O(s^2H/N+s\log N)$ differences in $\mathcal D$. The latter follows by summing the interval estimate over $v_j$. All gaps in the sorted $W_0$, including the two boundary gaps, are $O(N\log N/s)$. These statements follow from binomial tails and a union bound over integer intervals, using a grid of mesh a sufficiently large constant times $N\log N/s$ for the gap estimate. Also a constant fraction of the differences belong to each of $[0,N/4]$ and $[-N/4,0]$ by binomial concentration in fixed subintervals of length $N/8$.
3. Uniformly in integer $z$ and nonzero $m,n\in\{-2,-1,1,2\}$,

   $$\#\{d\in\mathcal D:nd\in m A+z\}=O(Q),$$

   where $mA=\{ma:a\in A\}$. For fixed $u,z,m,n$, the number of $v_j$ with $n(u-v_j)\in mA+z$ is $O(\log N)$ simultaneously with high probability. Its mean is at most $sr/N$, and only $O(N^2)$ nonvacuous choices of $u,z$ need to be checked. Condition on such $v_j$. The corresponding counts for the independent $u_i$ are bounded by $O(\log N)$ and their total expectation is at most $s^2 r/N=Q$. The scalar Hoeffding inequality and another union bound give error $O(\sqrt{s}(\log N)^{3/2})=o(Q)$.
4. On $A_c$ make a weighted undirected graph $G$, putting in an edge $xy$ for each realization of $x-y\in\mathcal D$, with the reverse edge as well. Its adjacency matrix $G$ has a decomposition $G=K+Z$ with, for all vertices $x,y$,

   $$k=c_\epsilon s^2/N\le K_{xy}\le K_0=2s^2/N,\qquad \|Z\|_{2\to2}\le E.$$

   For the oriented matrix, conditional on the $v_j$, the mean entry is $(s/N)\#\{j:0\le x-y+v_j<N\}$. Its lower bound follows because $|x-y|\le(1-2\epsilon)N$, and each of the first and last $\epsilon N$ coordinates holds at least $\epsilon s/2$ of the $v_j$ with high probability. The upper bound is $s^2/N$. In the oriented summand for a single $u_i$, all row and column sums are $O(\log N)$, by the same uniform $v_j$-translate bound used in item 3 (also with the reflected $A$). Its operator norm is therefore $O(\log N)$. Conditional independence over $i$ gives an operator-norm deviation $O(\sqrt{s}(\log N)^{3/2})$ with failure probability $o(1)$ by matrix Hoeffding on the self-adjoint dilations. Adding the transpose proves the stated estimate with a sufficiently large constant $C_0$. See [Tropp, User-friendly tail bounds for sums of random matrices](https://arxiv.org/abs/1004.4389).
5. Remove from $A_c$ its intersection with $W_0$ and every old point participating in a nonconstant progression meeting $W_0$ in $A\cup W_0$. This costs $o(r)$ points with high probability. Progressions involving at least two cloud coordinates account for $O(s^2)$ old points. The expected cost from one cloud point and two old ones is $O(sr^2/N)=o(r)$. Apply Markov's inequality.

Fix a realization satisfying these properties, and call the set left after item 5 $A_0$. Then $A_0\cup W_0$ is progression-free and $|A_0|\ge(1-\gamma(\epsilon)-o(1))r$.

**Short paths after the first deletion.** Inside $A_0$ successively remove any vertex of weighted degree below $kr/8$ in the remaining graph. The process removes $o(r)$ vertices. Indeed if removed vertices form $T$ and the remaining set is $F$, then $e(T,F)\le kr|T|/8$, while item 4 gives

$$e(T,F)\ge k|T||F|-E\sqrt{|T||F|}.$$

While $|F|\ge r/3$ this implies $|T|=O((E/(kr))^2 r)=o(r)$. As $|A_0|>r/2$ for small fixed $\epsilon$ and large $N$, the process cannot cross the threshold $r/3$. Write $B$ for the final set.

The induced graph on $B$ has diameter $O_\epsilon(\log N)$. If a nonempty $X\subset B$ has size at most $kr/(64K_0)$ and its neighbor set has size at most $2|X|$, then item 4 bounds the outgoing weight to that set by $2K_0|X|^2+\sqrt2 E|X|<kr|X|/8$, contradicting minimum degree. Thus graph balls grow by a factor of at least two up to that size. Any two balls above this threshold have an edge between them, from the lower bound $k|X||X'|-E\sqrt{|X||X'|}>0$. Choose $b\in B$ and fix for each $a\in B$ a path from $b$ to $a$ of at most $O_\epsilon(\log N)$ vertices. Put $W=W_0\cup\{b\}$, still progression-free.

**Calibrating the cloud.** List the consecutive positive differences of the sorted $W$. The maximum is $O(N\log N/s)$. Choose $k'\ge3$ minimal with $D=(3^{k'}-1)/2$ at least this maximum. For all large $N$, $189D\le H$. Sparse calibration gives a progression-free rigid $Y\subset[0,H]$ with $0\in Y$, containing all the listed differences in $Y-Y$. Write $t=|Y|=O((s+\log N)\log N)$. For every shift $h$, every Freiman homomorphism on a set containing $W$ and $h+Y$ has one slope $\lambda$ on $h+Y$. Equal differences transfer slope $\lambda$ onto consecutive members of $W$, so $F$ is affine with that slope on $W$. Their intercepts will be identified below.

**Choosing the translate.** Let $h$ range over the $N-H$ legal shifts $0\le h<N-H$. All but $o(N)$ shifts give a disjoint progression-free union $W\cup(h+Y)$, since intersections and mixed progressions exclude at most $O(st+s^2t+st^2)=o(N)$ shifts. Call a point of $B$ deleted if it coincides with a point of $h+Y$ or belongs to a nonconstant progression in $(B\cup W)\cup(h+Y)$ using at least one point of $h+Y$ other than that old point. Uniformly for an individual old point, its probability of deletion under a uniform legal shift is $O((t(r+s)+t^2)/N)$. Indeed, one shifted point and a specified other old point determine at most constantly many shifts for each choice of shifted label. For two shifted points and one old point the coefficient of the common shift is nonzero because the coefficients of a progression sum to zero and the old coefficient is nonzero. Consequently the expected number of $a\in B$ for which the fixed $b$-to-$a$ path loses a vertex is $o(r)$. Outside $o(N)$ exceptional shifts the number is $o(r)$, by Markov with a vanishing threshold slower than the expectation divided by $r$.

We also need at least one surviving path whose endpoint $a$ satisfies $h-a\in\mathcal D$. Consider all pairs $(a,d)\in B\times\mathcal D$ with $h=a+d$ legal. There are $\gg r s^2$ pairs: one of the two one-sided intervals in item 2 is legal for each $a\in A_c$ for all large $N$. Each fixed $h$ occurs in $O(Q)$ pairs by item 3. Thus the exceptional $o(N)$ shifts above, including those with a progression in $W\cup(h+Y)$, cost only $o(rs^2)$ pairs.

For a fixed $a$ and a fixed path vertex $x$, bound the number of differences $d$ for which $x$ is deleted at $h=a+d$.

- A coincidence or a progression with two shifted points implies $|h-x|\le 3H$. Item 2 bounds the number of $d$ by $O(s^2H/N+s\log N)$.
- A progression with one shifted point and a second point in $B\cup\{b\}$ yields $nd\in mA+z$ for each choice of $y\in Y$, where $z$ depends on $x,a,y$ and $1\le|m|,|n|\le2$. The number of $d$ is $O(tQ)$ by item 3.
- It remains to count progressions with one shifted point and a second point $w\in W_0$. For each possible assignment of coefficients this gives
  $$\mu(u_i-v_j)+\nu w=z-\mu y,$$
  with $z$ fixed by $x,a$, and $1\le|\mu|,|\nu|\le2$. For each $y$, item 1 implies that all representations of the right side have the same formal coefficient vector on the cloud coordinates. If none of the three formal terms cancels completely with another at the same label, there are at most a constant number of index assignments, since every label used remains visible in the coefficient vector. Complete cancellation leaves $\pm\mu$ times one cloud coordinate and at most $O(s)$ index assignments for that value. As $y$ runs over $Y\subset[0,H]$, these remaining coordinates lie in two intervals of length $H$. Item 2 thus bounds the total number of differences by $O(t+s(sH/N+\log N))$.

Adding these bounds over $O_\epsilon(\log N)$ vertices gives $o(s^2)$ forbidden differences for each path, since $H/N\ll(\log N)^{-3}$ and $t\alpha\log N=o(1)$. Thus $o(rs^2)$ candidate pairs have a deleted vertex on the corresponding path. A legal pair remains outside all exceptional shifts.

For its shift $h$, retain $W\cup(h+Y)$ together with the vertices on every entirely surviving fixed path. This gives a progression-free set $X\subset[0,N)$ of cardinality at least $(1-\gamma(\epsilon)-o(1))r$. Every graph edge on these paths has, up to sign, a difference from $U-V=\mathcal D$, so the slope on $W$ propagates to every path starting at $b\in W$. For the chosen surviving pair, $h-a\in\mathcal D$, which propagates the same affine function to $h\in h+Y$. Rigidity of $h+Y$ and its already shared slope now identify its intercept. Every Freiman homomorphism on $X$ is affine. Taking first the lower limit as $N\to\infty$ and then $\epsilon\downarrow0$ proves the ratio.

## Target groups and short additive relations

The same ratio holds if rigidity is required simultaneously over **every abelian target group**. Precisely, for the constructed $X$, each function $F:X\to G$ preserving two-term sums has the form $F(x)=c+x\lambda$ for unique $c,\lambda\in G$. Thus the abelian group presented by generators $[x]$ for $x\in X$ and relations $[a]+[b]=[c]+[d]$ whenever $a+b=c+d$ is isomorphic to $\mathbb Z^2$ under $[x]\mapsto(1,x)$.

To prove this, define $T:\mathbb Z^{14}\to\mathbb Z^2$ by $e_p\mapsto(1,p)$ on the pattern $P$. It is onto since $0,4,75\in P$ and $19\cdot4-75=1$. Let $L$ be the lattice generated by the twelve rows in the table. It is contained in $\ker T$. The induced map

$$\mathbb Z^{14}/(L+\langle e_0,e_4\rangle)\longrightarrow
\mathbb Z^2/\langle(1,0),(1,4)\rangle$$

is a surjection between groups of order four, by the displayed minor determinant and the determinant of the two image vectors. Consequently any element of $\ker T$ belongs to $L+\langle e_0,e_4\rangle$. The restriction of $T$ to $\langle e_0,e_4\rangle$ is injective, giving $L=\ker T$. Every homomorphism on the high digits preserving the twelve relations is therefore affine over $G$.

In the low calibration no division is necessary. The balanced ternary expansions of $2,5,7$ give $h(2)=-\lambda_0+\lambda_1$, $h(5)=-\lambda_0-\lambda_1+\lambda_2$, and $h(7)=\lambda_0-\lambda_1+\lambda_2$. Hence $h(2)+h(5)=h(7)$ gives $\lambda_1=3\lambda_0$. The other recurrences yield $\lambda_i=3^i\lambda_0$ throughout. The carry equality and all arguments using differences along paths hold in an arbitrary abelian group. Uniqueness follows because the translated calibrator contains two points at distance one.

The numerical hypotheses allow a second requirement simultaneously. For each $N$ prescribe any progression-free $J\subset[0,N)$ with $|J|\le s$ and diameter at most $N/(\log N)^4$. The near-maximizing $X$ above can be required to contain a translate of $J$. Use $J-\min J$ as the input block in sparse calibration, including all its elements in the list of low differences whose balanced ternary parts need digit-prefix chains. The maximum difference then still gives $189D\le H$ for large $N$, and the size remains $O((s+\log N)\log N)$. All subsequent arguments use these same size and diameter bounds. Empty $J$ requires no change. In particular the universal rigidity result is compatible with arbitrary prescribed local progression-free patterns of this size.

There is a quantitative obstruction to using the graph $G$ to lift the entire extremizer to independently labelled coordinates. Write $Q=\alpha s^2$ and use the central core $B$ before translating the calibrator. Its minimum degree $d_0$ is bounded below by $k r/8\gg_\epsilon Q$. The uniform translate bound for single anchors gives an upper bound $L=O(\log N)$ for the number of incident edges at a vertex using a given $u_i$ or $v_j$ in a given sign. This holds for both clouds, by applying the same binomial bound separately to each. Label an oriented edge by the formal integer vector $e_i-e_{s+j}$ whenever its value difference is $u_i-v_j$, and use the negative label in reverse. Bounded-order dissociation ensures uniqueness.

For any finite set of integer vectors $V$ with edges differing by two such unit coordinates, suppose at most $L$ incident edges can use each coordinate in each sign at each vertex. Then $|E(V)|\le 2L|V|\log_2|V|$. Order the coordinates. For an edge, take the first differing coordinate. The two endpoints lie in different children of their common prefix cluster, so at least one child has size at most half the parent. Charge the edge to one such endpoint and coordinate. Each vertex has at most $\log_2|V|$ charged coordinate levels, and each level receives at most $2L$ edge charges.

A connected graph with these formal labels lifts to distinct integer vectors if every cycle label sum vanishes. Indeed integrate the labels along paths from a fixed base point. Actual integer positions are recovered by evaluating the resulting vectors on the cloud coordinates, so distinct vertices have distinct images up to the common translation. More locally, if all cycles of length at most $2t+1$ in the graph have zero label sum, every radius-$t$ ball embeds with all its induced edges. Use a shortest-path tree of the ball and its fundamental cycles, each of length at most $2t+1$. Applying the edge bound to successive balls $V_i$ of radii $i\le t$ gives

$$d_0|V_{i-1}|\le2|E(V_i)|\le4L|V_i|\log_2 r.$$

As $d_0/(4L\log_2 r)\to\infty$, this is impossible at $t>\log r/\log(d_0/(4L\log_2 r))$. Thus from every vertex the core contains, within this radius rounded up by one, a cycle whose formal label sum is nonzero though its value on the integer anchors vanishes. Its length is at most $2t+1$. With the chosen $s=\lceil\alpha^{-3/4}\rceil$ this is $O_\epsilon(\log N/\log(1/\alpha))$. The diameter has this same upper bound: if $Y$ is the neighbor set of $X\subset B$ and $K_0|Y|\le d_0/2$, the matrix estimate yields $d_0|X|\le(d_0/2)|X|+E\sqrt{|X||Y|}$, hence $|Y|\ge(d_0/(2E))^2|X|$. The factor is a positive power of $1/\alpha$ up to powers of $\log N$. Once two balls have sizes above $d_0/(2K_0)\gg_\epsilon r$, the lower mixing bound joins them.

This argument alone permits all the densities in the current gap. For instance, for a sufficiently small fixed $c>0$, the same random clouds have no nonzero integer relation of coefficient $\ell^1$ norm at most $c\log N/\log s$ with probability $1-o(1)$, by the union bound $\sum_{j\le c\log N/\log s}(4s)^j/N=o(1)$. In the opposite direction, any $s$ positive anchors in $[0,N)$ have two distinct subsets of size $j$ with equal sums as soon as $\binom{s}{j}>jN+1$. Here $s$ grows faster than every power of $\log N$, and $j=\lceil2\log N/\log s\rceil$ already meets that inequality for all large $N$. The forced nonzero formal cycles and the unavoidable integer relations therefore occur at the same order of word length.

## Injective models in fixed odd characteristic

Fix an odd prime $p$. Suppose $A\subset[0,N)$ admits an injective Freiman two-homomorphism $f$ into an arbitrary vector space over $\mathbb F_p$, such that $B=f(A)$ avoids nonconstant three-term progressions. Then there is $\eta_p>0$ such that $|A|\ll_p N^{1-\eta_p}$, independently of the target dimension. In particular a Behrend-size integer set cannot be modeled this way even if the dimension is unrestricted.

Write $r=|A|>0$. The two-sum map on $A$ descends to a surjection $A+A\to B+B$, hence $|B+B|\le 2N$. The Plünnecke–Ruzsa inequality gives $|2B-2B|\le (2N/r)^4r$. Let $t=\lceil\log_p(|2B-2B|+1)\rceil$. A uniform linear map from the finite span of $B$ to $\mathbb F_p^t$ has positive probability of killing no nonzero member of $2B-2B$, by a union bound. Its restriction to $B$ preserves cardinality and introduces no progression, since each midpoint defect lies in $2B-2B$. If the cap-set exponent gives size at most $C_p(p^t)^{1-\epsilon_p}$ in this target, rearrangement yields the claim with $\eta_p=\epsilon_p/(4-3\epsilon_p)$. This proof combines the usual random model with the finite-field cap-set bound. [Petridis](https://arxiv.org/abs/1101.3507) · [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

The class of such integer sets is closed under subsets, injective affine changes of integer coordinates in either direction, and actual no-carry digit products. For the last assertion, a two-sum equality in a digit product in base at least twice the low-digit range gives an equality in each digit. Taking the product of the two injective model maps therefore preserves two-sums, and a Cartesian product of two progression-free images over $\mathbb F_p$ is progression-free.
