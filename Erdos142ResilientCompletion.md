# Sites that can be added to a near-maximum set

Fix a progression length $k\ge3$ and an additive deficit $d\ge0$. Suppose $A\subset[0,N)$ contains no nonconstant $k$-term arithmetic progression and $|A|\ge r_k(N)-d$. Let $H$ be the set of sites outside $A$ that can each be added to $A$ without creating such a progression. There are positive integers $e=e(k,d)$ and $C=C(k,d)$ such that at every length
$$
 |H|^e\le C(N+1)^{e-1}.
$$
In particular $|H|/|A|\to0$ uniformly over these sets as $N\to\infty$. For $d=0$ maximality already gives $H=\varnothing$. For positive $d$ the estimate controls how many choices remain even when each proposed insertion is tested separately. [Power bound and uniform relative bound](Erdos142CompletionBlocks.lean)

## From two new sites to a progression among the old sites

Try to insert $m=d+1$ labeled sites from $H$. If the labels have distinct values, their joint insertion produces a nonconstant progression. At least two of its sites are new, since each is admissible on its own. Let $s<t$ be two of their positions and $l$ any third position. Writing $x_i,x_j$ for the two new sites and $z$ for the third site gives
$$
 (t-l)x_i+(l-s)x_j=(t-s)z.
$$
The coefficients on $x_i$ and $x_j$ are both nonzero. Record the positions and labels, and whether $z$ is old or is another labeled site. A repeated label value also gives a finite obstruction, recorded by the two labels involved. There are finitely many possible records independently of $N$. [Obstruction lemma](Erdos142CompletionShapes.lean)

The construction below lets the candidate tuple vary along a combinatorial line. For each choice of two labels and three positions, some letters on the line make the left side of the display follow a strictly increasing $k$-term progression, keeping every other labeled site fixed. If the same obstruction is recorded for every letter, an old $z$ must itself range along a nonconstant integer progression in $A$. If $z$ is a third labeled site, the right side is constant. Separate letters change the difference between any two specified label values, excluding a repeated-value record. The finite Hales–Jewett theorem provides a line with a constant record once there are sufficiently many coordinate blocks. [Line argument](Erdos142CompletionBlocks.lean)

## Building the coordinate blocks inside the candidate set

For nonzero integer coefficients $u,v$ of bounded magnitude, a sufficiently large $S\subset[0,N)$ has a $k$-term progression in $uS+vS$. Indeed, some sum $b$ has many representations, giving a large intersection $X=uS\cap(b-vS)$ and $b+(X-X)\subset uS+vS$. For $a=\lfloor k/2\rfloor$, associate to each tuple $(x_1,\ldots,x_a)\in X^a$ the $a-1$ integers $x_j-jx_1$, for $2\le j\le a$. Two tuples with the same record give a positive $h$ with $h,2h,\ldots,ah\in X-X$. Symmetry supplies all multiples from $-ah$ to $ah$. The verified sufficient cardinality threshold has exponent $1-1/(2a)$. Apply this estimate to every coefficient pair in the position equation to make one block. The coordinates for either individual label need not form a progression. [Weighted sumset estimate](Erdos142ThinSumset.lean)

To stack blocks, use the bipartite graph on $[0,N)$ whose edges satisfy $x+y\in H$. Counting common neighborhoods of a fixed number of vertices gives a set $S$ large enough for the weighted sumset estimate. Every subset $P\subset S$ of the bounded size needed by one block has a common neighborhood $T$ large enough for the remaining blocks. Thus $T+P\subset H$, and induction realizes all the needed words in $H$. Along a line, the variable blocks contribute progressions with positive steps, while fixed blocks translate them. [Common neighborhoods](Erdos142RichNeighborhood.lean) · [Induction and Hales–Jewett](Erdos142CompletionBlocks.lean)

For three terms a shorter proof uses a Hilbert cube with positive generators. On a line, toggling one or both new sites produces three old witnesses in arithmetic progression. Both arguments concern the original unrestricted interval maximum. They bound the number of available insertions at one length. The estimate required to identify the proposed periodic equivalent compares maxima at different lengths. [Three-term argument](Erdos142ResilientCompletion.lean) · [Cube estimate](Erdos142DenseHilbert.lean) · [Scale criterion](Erdos142ScaleCurvature.lean)

## Exchanging several sites at once

Fix a pattern of \(s\) distinct offsets and a cap \(A\) within a fixed additive deficit \(d\) of the unrestricted maximum. Count the starting positions at which all \(s\) sites are new and can be inserted after removing fewer than \(s\) old sites. The removed sites can depend on the starting position. The count is \(O_{k,s,d}(N^{1-\eta})\) for some \(\eta=\eta(k,s,d)>0\), uniformly in the offsets, even when they vary with \(N\). In particular it is \(o(|A|)\). [Finite and relative exchange bounds](Erdos142PacketExchange.lean)

To see why a profitable exchange is rare, try \(d+1\) starting positions at once and remove the union of their individual deletion sets. If the packets are disjoint, their total gain exceeds the available deficit. A resulting forbidden progression therefore uses sites from at least two packets, since each packet works with the retained old sites on its own. Coincident packet sites and these mixed progressions both give finite records for the line argument above. Each fixed offset contributes a constant to the corresponding position equation, so the variation along a line still forces an old progression or contradicts an equality of new sites.
