# Disjoint tuples with prescribed midpoint defects

Fix $k\ge3$, an interval length $N$, a prime $2N\le p\le4N$, and a $k$-progression-free set $A\subset[0,N)$ with $a=|A|\ge c\,r_k(N)>0$. For every nonzero $u\in\mathbb F_p$, there is a nonzero vector of integers $b=(b_0,\ldots,b_{k-3})$ with $|b_i|\le 2t$, where $t$ depends only on $c$, such that at least $\gamma_{c,k}a$ pairwise disjoint supports of tuples in $A$ have
\[
 u(x_j+x_{j+2}-2x_{j+1})=b_j\pmod p\qquad(0\le j\le k-3).
\]
Every chosen tuple has its entries in the same order as a nondecreasing arithmetic progression under the chart $g(x)=\lfloor(ux\bmod p)/t\rfloor$. At an individual multiplier the chart progression may be constant and a tuple may repeat sites within its support. For all but $O_{c,k}(a/p)$ of the multipliers as a proportion, one may require $k$ distinct sites within each tuple as well, with a smaller fixed $\gamma_{c,k}>0$. [Finite packing and collision estimates](Erdos142DefectPatterns.lean)

Choose $j$ with $4/c\le 2^j$, take $N\ge3^j$, and put $t=8\cdot3^j$ and $H=\lfloor N/3^j\rfloor$. Then $p\le tH$ and the digit inequality $2^jr_k(H)\le r_k(3^jH)\le r_k(N)$ gives $r_k(H)\le a/4$. If three consecutive chart coordinates form an arithmetic progression, their original modular midpoint defect multiplied by $u$ is an integer between $-2t$ and $2t$ modulo $p$. This follows by writing each residue as $t$ times its chart index plus its remainder.

For each nonzero vector of such residues, choose a maximal matching of the supports of all aligned tuples with that vector. Its union meets every such tuple and uses at most $k$ sites per member. Remove these unions. Equal chart indices at two remaining distinct sites would give an aligned nonconstant tuple by using the first site once and repeating the second. A nonconstant progression in the remaining chart image would lift either to a covered tuple or to $k$ original sites with vanishing consecutive midpoint defects. Since $p\ge2N$, the latter equalities would hold over the integers. The source sequence would then be an ordinary progression, possibly in decreasing order. Thus the chart is injective on the remainder and holds at most $r_k(H)$ sites. With at most $(4t+2)^{k-2}$ vectors, some matching has more than $\lfloor a/[4k(4t+2)^{k-2}]\rfloor$ members. [Kernel-checked theorem **near_max**](Erdos142DefectPatterns.lean)

For the distinct-site version, an ordered pair of distinct sites $x,y$ in the same chart bin must have $u(x-y)$ in the same short residue interval. A fixed pair meets this condition at at most $4t+2$ multipliers. Thus the total number of candidate ordered collisions across all $p$ multipliers is at most $(4t+2)a^2$. Outside a proportion $O(t a/p)$, removing all collision endpoints costs at most $a/4$. The remaining chart is injective before matching starts, so a nonzero pattern can only come from distinct sites. [Theorems **total_clashes** and **distinct_packing**](Erdos142DefectPatterns.lean)

At three terms the same argument works directly with transversals of the individual defects. Let $T_d\subseteq A$ meet every triple with nonzero defect $d=x+z-2y\bmod p$. For every $u$ and $p\le Ht$ it gives
\[
 |A|\le r_k(H)+\sum_{\substack{d\ne0\\ud\in[-2t,2t]\bmod p}} |T_d|.
\]
This inequality uses the three-term midpoint identities to protect the chart even for $k>3$. Averaging over $u$ gives $p(|A|-r_k(H))\le(4t+2)\sum_{d\ne0}|T_d|$. The vector result retains the joint information from the $k-2$ identities. [Individual and averaged transversal bounds](Erdos142DefectTransversals.lean)

For $k=3$, a matching at defect $d$ can be written as rows $(y+e,y,y+f)$ with $e+f=d$. Two independent uniform rows give a three-term progression of coordinatewise differences by subtraction. If the matching has $m$ rows, each of the three marginal laws is the difference law of a subset of $A$ of size $m$. It is bounded pointwise by $(a/m)^2$ times the difference law of two independent uniform points of $A$. The difference progression is constant precisely when the two rows have the same $e$. Thus if constancy has probability at least $\eta$, some fixed shape occurs on a set $B$ of at least $\eta m$ bases and $B+\{0,e,f\}\subseteq A$. If the probability is small, the construction gives a coupling of three spread-out difference laws with an exact progression relation. Turning this alternative into an upper estimate for $r_3(N)$ at exceptional lengths remains open.

## A common defect with many different first steps

One can choose the rows of a common defect so that repetitions of their first displacement are rare. Suppose \(a=|A|>0\) and \(r_k(N)\le 2^z a\). Choose any integer \(m\ge1\) and put
\[
 D=2^{m^2},\qquad j=8m+z+9,\qquad t=8\cdot3^j,\qquad H=\lfloor N/3^j\rfloor .
\]
Assume \(N\ge3^j\). For all but \(O(ta/p)\) of the multipliers as a proportion, there is a nonzero defect vector and a matching of \(M\) rows in its chart with
\[
 |M|\ge\frac{a}{4k(4t+2)^{k-2}},\qquad
 \max_s\#\{x\in M:u(x_1-x_0)=s\}\le 2(\lfloor a/D\rfloor+1).
\]
The supports are disjoint in the original set. For two independent uniform rows, their coordinatewise difference, multiplied by \(u\), is an exact \(k\)-term progression. Its step vanishes with probability at most \(2(\lfloor a/D\rfloor+1)/|M|\). For fixed \(k,z,m\), the exceptional proportion tends to zero with \(N\). The limiting upper bound for the probability of a zero step is \(2^{-m^2+O_{k,z}(m+1)}\). Each individual coordinate of the difference progression has distribution bounded pointwise by \((a/|M|)^2\) times the law of \(u(X-Y)\) for two independent uniform sites of \(A\). [Matching, first displacements, difference progressions and marginal counts](Erdos142SpreadRows.lean)

Choose one original representative of each occupied chart site and let \(B\subset[0,H)\) be the occupied sites. Outside the exceptional set, removing chart collisions costs at most half of \(A\), so \(|B|\ge a/2\). Choose a largest matching of positive-step progressions in \(B\) with at most \(q=\lfloor a/D\rfloor+1\) uses of each chart difference. If its edges use fewer than half the sites, every progression on the remaining set \(V\) must use a difference whose quota is full. There are at most \(D\) such differences and at most \(D|V|\) progressions. Sparse extraction then gives \(7|V|r_k(D)\le128D r_k(H)\). But \(D\le2^{8m}r_k(D)\) by Behrend's bound and \(2^j r_k(H)\le r_k(N)\) by the ternary construction, contradicting \(|V|\ge a/4\). Thus the original matching has at least \(|B|/(2k)\) rows. Partition by the at most \((4t+2)^{k-2}\) nonzero defect vectors. A positive chart difference from a fixed original displacement \(s/u\) must equal \(\lfloor(s\bmod p)/t\rfloor\) or the next integer, which gives the stated bound on repetitions. [Extraction inequality](Erdos142SparseExtraction.lean) · [Triadic interval bound](Erdos142Summatory.lean)
