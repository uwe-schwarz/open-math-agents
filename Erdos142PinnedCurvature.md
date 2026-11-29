# Sparse prescribed sites and three-scale growth

Ordinary cap cardinalities on the full interval can violate the three-scale curvature inequality if a sparse set of sites must be included. There are two versions. The finite-scale model satisfies a strong geometric replacement property after arbitrary bounded deletions. A single infinite set of prescribed sites gives infinitely many violations for the corresponding conditioned maximum.

## A sparse set completing almost every target many times

Write \(B_L\) for the nonnegative integers below \(L\) whose ternary digits are all zero or one. This ordinary cap has size \(O(L^{\log_3 2})\). Every \(0\le y<L\) has a representation \(y=2b-c\) with \(b,c\in B_L\). The pairs of digits producing \(0,1,2\) are respectively \((0,0),(1,1),(1,0)\). This choice ensures \(b,c\le y\).

For some absolute \(\delta>0\), all but \(O(L^{1-\delta})\) heights have more than \(L^{1/300}\) distinct such representations for sufficiently large \(L\). Put \(s=\lfloor\log_3(L)/4\rfloor\) and split the low \(2s\) ternary places into consecutive disjoint pairs. A low-to-high digit pair \((2,0)\) permits a second representation: the low digit contributes \(2\cdot0-1=-1\), and the next digit contributes \(3(2\cdot1-1)=3\). The choices on different pairs are independent. Excluding the last \(3^{2s}\) heights guarantees that altering the low digits still leaves \(b,c<L\). On a full period of \(3^{2s}\) low residues the fraction with fewer than \(s/36\) such pairs is at most
\[
 (2^{1/36}\,17/18)^s.
\]
Indeed the mean of \(2^{-h}\), where \(h\) counts selected pairs, is \((17/18)^s\). An incomplete period costs at most \(3^{2s}\). Finally \(2^{s/36}\gg L^{\log 2/(144\log 3)}>L^{1/300}\). Any fixed deleted high site destroys at most two representations, since it can be \(b\) or \(c\), and either coordinate fixes the other.

Use the following low residue sets modulo 28:
\[
 U=\{0,17,19,20,25,26\},\qquad V=\{1,16\},\qquad T=U\cup V.
\]
They satisfy \(2U-U=(\mathbb Z/28)\setminus V\), and \(T\) is a cyclic cap, including the case of coincident endpoints. Both finite identities follow by evaluating the 36 ordered differences \(2u-v\) for \(u,v\in U\) and the 64 ordered differences for \(u,v\in T\), with \(2u-v\in T\) possible only for \(u=v\). [Kernel-checked tag certificate and prefix representation](Erdos142PinnedDigits.lean)

The interval has a useful exact averaging law at \(L=3^n\). There are \(6^n\) equally weighted triples \((Y,b,c)\), with \(Y\in[0,3^n)\), \(b,c\in B_{3^n}\), and \(Y=2b-c\) as ordinary integers. Every \(Y\) occurs exactly \(2^n\) times, and each possible \(b\) or \(c\) occurs at most \(4\cdot3^n\) times in its role.

For the cyclic law first take independent digit pairs with probabilities \(1/3,1/3,1/6,1/6\) for \((0,0),(1,1),(0,1),(1,0)\) respectively. Each binary word is uniform. The raw digit \(2b_i-c_i\) is uniform modulo three, and remains so after the incoming carry has been fixed. Hence \(2b-c\bmod3^n\) is uniform. To obtain the ordinary law, use induction and write \(R=3^{n-1}\). Choose the top target digit \(j\) uniformly. For \(j=0,1\), draw the lower cyclic law. Its ordinary lower output equals \(t-eR\), where \(t\in[0,R)\) is uniform and \(e\in\{0,1\}\). Choose a top pair realizing \(j+e\in\{0,1,2\}\) as an ordinary digit defect. For \(j=2\), take top pair \((1,0)\) and the already repaired ordinary law below. The output is exactly uniform. The maximum relative density of a binary role marginal satisfies \(C_n\le4/3+(2/3)C_{n-1}\le4\): both nonrecursive top digits together have mass \(2/3\) and uniform lower words, and assigning a specified top bit costs at most a factor two. [Kernel-checked ordinary law and its counting inequality](Erdos142PinnedTransport.lean)

In particular, for every ordinary cap \(A\subset[0,3^n)\),
\[
  2^n |A\setminus B_{3^n}|
     \le 8\cdot 3^n |B_{3^n}\setminus A|.
\]
Every represented target in the left-hand difference must lose at least one endpoint from the ternary cube. Thus every near-maximizer omits at least \(|B_{3^n}|^{1-o(1)}\) of the sites of that particular sparse cube. The same bound applies after translation to a window of length \(3^n\) using the actual mass of the cap in the window.

## Full-interval finite-scale examples with unweighted cardinality

At length \(28L\) assign heights \(B_L\) to each of the six residues in \(U\). At one or both residues of \(V\), put a genuine ordinary maximum in \([0,L)\); at the other, if there is one, put \(B_L\). Take all sites \(t+28z\) in these columns. The union is an ordinary cap because any progression projects to a constant progression in \(T\).

A point in a residue outside \(T\) has an endpoint completion from two of the \(U\) columns except possibly at the two boundary heights. Indeed choose \(t\equiv 2u-v\bmod28\) with \(u,v\in U\). The required high equation is \(2b-c=y-(2u-v-t)/28\), with the correction in \(\{-1,0,1\}\). The same high representation also completes every missing height in a \(B_L\) column. For all but \(O(L^{1-\delta})\) targets in these columns, arbitrary removal of as many as \(L^{1/400}\) old sites cannot destroy all completions. This statement allows the deleted sites to depend on the target.

The entire cap is within \(O(1)\) of the conditioned maximum requiring just its \(O(L^{\log_3 2})\) specified ternary sites. All but \(O(1)\) further positions outside the free columns are already blocked, and the free columns have maximum cardinality. Its full-interval individually addable set after any fixed number of deletions has size \(O_d(L^{1-\delta_d})\). In the free residues this follows from the unconditioned bounded-deficit theorem at length \(L\). [Coordinate-block completion theorem](Erdos142CompletionBlocks.lean)

More generally a prescribed packet of \(m\) distinct sites, translated by a common integer, can only meet a prescribed column or a residue outside \(T\) after fewer than \(m\) arbitrary removals at \(O_m(L^{1-\delta})\) starts, if it is originally disjoint from the source. Each such packet must hit one of the exceptional target sites just counted. If all packet sites are in free columns, at least one of those columns receives more new sites than it loses. Conditional on the residue of the start modulo 28, the subpacket in that column is a fixed translated pattern in its height coordinates. Thus a full-interval bound for bounded-size packet replacement in unconditioned maxima transfers to this model, with a union over 28 phases and the two free columns.

At lengths \(28L,56L,112L\), take respectively two, one, and two free columns. If \(a_M\) denotes each resulting ordinary cardinality, then
\[
 \frac{a_{112L}a_{28L}}{a_{56L}^2}
  =(4+o(1))\frac{r_3(4L)r_3(L)}{r_3(2L)^2}\ge2-o(1),
\]
by \(r_3(4L)\ge r_3(2L)\), \(r_3(2L)\le2r_3(L)\), and \(L^{\log_3 2}=o(r_3(L))\). The three sizes are each a fixed positive fraction of the true interval maximum by partition into columns' lengths. The choice of the prescribed free residues here depends on which of the three lengths is being tested.

## One fixed cap with packet replacement at all three lengths

Put the infinite ternary cap in each of the six residues of \(U\), and leave residue \(1\) free. In residue \(16\) choose a sequence \(K_j=3^{n_j}\) growing so rapidly that \(M_j=6K_{j-1}+1=K_j^{o(1)}\), with \(M_1=0\). In the \(j\)-th height range prescribe
\[
  \big(\{0,K_j,3K_j\}+B_{K_j}\big)\cap[M_j,6K_j).
\]
Every such height has only binary ternary digits. Thus the full prescribed set \(Q\) is an ordinary cap and has \(O(N^{\log_3 2})\) sites below \(N\). Let \(V_Q(N)\) denote the largest ordinary cardinality on \([0,N)\) subject to containing \(Q\cap[0,N)\). The free residue gives \(V_Q(N)\gg r_3(N)\) at every large length.

Write \(K=K_j\), \(w=(K-1)/2\), and \(p=\lfloor9K/8\rfloor\). In label \(16\), the three complete blocks before the previous omissions are \(gK+B_K\), \(g=0,1,3\). Only the first block has omissions, all below \(M_j\). The two active blocks at height \(2p\) have labels \(0,1\). At height \(p\) the block at label 1 is truncated.

The full cube has ordinary endpoint set \(2B_K-B_K=[-w,2w]\cap\mathbb Z\). The nonnegative part follows from digits. Reflecting both endpoints about \(w/2\) gives the rest. Consequently the full blocks at labels \(g,h\) cover \((2g-h)K+[-w,2w]\). At \(4p\) the labels \(0,1,2,3\) are all available as \(2g-h\), covering every height below \(4K\). For heights below \(K\) use labels \((0,0)\), from \(K\) to \(2K-1\) use \((1,1)\), from \(2K\) to \(3K-1\) use \((1,0)\), and from \(3K\) to \(4K-1\) use \((3,3)\). The same choices apply within the two shorter prefixes. For the truncated block at the smallest height, the original digit representation has endpoints at most the target.

The effect of missing a whole low prefix is especially small. On a full positive target interval \(0\le z<K\), all but \(O((M_j+1)^2(1+n_j))\) targets admit a representation \(2b-c=z\) in which both endpoints exceed \(M_j\). To see this, start with the digit representation. If \(b\le M_j\), then \(z\le2M_j\). If \(c\le M_j\), let \(J\) be the first ternary place with \(3^J>M_j\). Two consecutive digits \((1,0)\) of \(b\), read from low to high at positions \(i,i+1\) with \(i\ge J\), allow replacing the old pairs \((1,0),(0,0)\) of endpoint digits by \((0,1),(1,1)\). The represented number stays the same and both new endpoints exceed \(M_j\). In the remaining case the high bits of \(b\) are zeros followed by ones. There are at most \(n_j+1\) high strings, at most \(3(M_j+1)\) lower strings, and at most \(M_j+1\) values of \(c\). This argument is needed only in complete blocks with label 0. The truncation at label 1 contains the full unaltered prefix.

At height \(4p\), the interval \(F=[4K,4p)\) is freely available in residue 16. Two pins have maximum extrapolation \(4K-1\) unless their label defect is 5 or 6, in which case the lowest extrapolation is \(5K-w>4p-1\). Their midpoint is at most \(3K+w\). Two sites in \(F\) extrapolate down to at least \(8K-(4p-1)>3K+w\), above the largest pin. All midpoint and remaining endpoint cases follow from these bounds. Thus any ordinary cap on \(F\) can coexist with all compulsory sites.

These observations give, for \(h=p,2p,4p\), up to \(O(K^{\log_3 2+o(1)})\) additive error,
\[
 V_Q(28p)=r_3(p),\quad V_Q(56p)=r_3(2p),\quad
 V_Q(112p)=r_3(4p)+r_3(4p-4K).
\]
Indeed each available free interval can take an ordinary maximum. Every cap extending the prescribed sites has at most \(K^{o(1)}\) sites outside those free regions and the pins. The six permanent guard columns cover all other residue classes up to a bounded number of boundary sites.

The scales can be selected so that \(r_3(\lfloor\lambda K_j\rfloor)/(\lambda r_3(K_j))\to1\) simultaneously for each fixed \(\lambda>0\). The successive losses of logarithmic density on powers of three are nonnegative by partition. Their sum through \(3^n\) is \(o(n)\) by Behrend's lower bound. For each fixed \(j\) there are arbitrarily late windows from \(3^{n-j}\) to \(3^{n+j}\) of total loss less than \(1/j\). Choose one past the threshold for the preceding growth requirement. Partitioning a length \(\lfloor\lambda3^n\rfloor\) into pieces of length \(3^{n-j}\) gives the required upper estimate. Partitioning the large endpoint \(3^{n+j}\) into pieces of length \(\lfloor\lambda3^n\rfloor\) gives the lower estimate. Both relative rounding errors tend to zero. The same sandwich permits bounded additive errors in lengths. It follows that
\[
 \limsup_{N\to\infty}\frac{V_Q(4N)V_Q(N)}{V_Q(2N)^2}\ \ge\ 1+\frac{1/2}{9/2}=\frac{10}{9}.
\]

Every exact \(Q\)-conditioned optimizer at all three tested lengths also passes the equal-weight replacement test on the whole interval. Fix a positive \(m\) and an arbitrary \(m\)-site packet of integer offsets. Consider translates disjoint from the optimizer which can be inserted after deleting fewer than \(m\) old points, chosen separately for each translate. If an incoming site lies outside the free regions, the many-representations estimate bounds the number of possible starts by \(O_m(K^{1-\delta})\). Its \(K^{1/300}\) representations survive the old prefix omissions and the fresh deletions. For incoming sites in the truncated block, apply the estimate to that actual prefix length. For sites inside the free regions, a successful swap must delete some compulsory site whose restoration would create a progression, by constrained maximality. Such a progression contains at least one incoming site. It also contains an exceptional old site outside the free regions and the pins: the tag certificate and the preceding interval separation exclude all other cases. The pair consisting of this old exceptional site and the compulsory site identifies at most three possible locations of the new site. This bounds the remaining starts by \(O_m(K^{\log_3 2+o(1)})\). Excluding boundary exceptions or the finitely many initial scales only changes constants.

## A larger curvature excess with the simpler fourth-scale condition

A separate fixed prescribed set gives \(11/8\) using just the first two lengths' packet condition. Write \(a_j=(3^{n_j}+1)/2\). In residue 16 prescribe every binary ternary height between \(4a_{j-1}\) and \(a_j-1\), with no further sites before \(4a_j\). Use the same six permanent guard columns. The first two capacities at heights \(a=a_j\) and \(2a\) are \((1+o(1))r_3(a)\) and \((1+o(1))r_3(2a)\), by the same endpoint coverage (with one boundary site at \(2a-1\)). The packet proof for these two heights still applies. At height \(4a\), a fresh maximum in \([\lceil5a/2\rceil,4a)\) coexists with all pins of maximum height \(a-1\). Two fresh sites extrapolate down to strictly above \(a-1\), and two pins extrapolate up to less than \(2a\). On regular scales as above the curvature lower bound is therefore \((4+3/2)/4=11/8\). This last construction does not establish the packet estimate at the fourth scale. The unrestricted curvature inequality for \(r_3\) remains open.

## Uniform occupation at each of the three lengths

There is also one sparse prescribed cap $Q$ and an unbounded sequence $N$ for which both doubling ratios lie in $[1-o(1),2+o(1)]$ and
\[
 \frac{V_Q(2N)}{V_Q(N)}\longrightarrow\frac43,\qquad
 \frac{V_Q(4N)}{V_Q(2N)}\longrightarrow2.
\]
At each of these three lengths $M$, every cap attaining $(1-o(1))V_Q(M)$ and containing the prescribed sites has asymptotically uniform macroscopic occupation. For each fixed $0\le a<b\le1$, its share of sites in $[aM,bM)$ tends to $b-a$. The capacities stay within fixed positive factors of $r_3(M)$.

Use the seven guard residues $U=\{4,5,8,9,15,18,34\}$ and three free residues $V=\{17,20,24\}$ modulo 37. The endpoint set $2U-U$ is the complement of $V$, and $U\cup V$ is a cyclic cap. Prescribe the infinite ternary cap on each guard residue. Leave two residues of $V$ unrestricted. In the third prescribe the sequence of finite blocks below. [Finite tag identities](Erdos142PinnedDigits.lean)

Write $p=(3^n-1)/2$ and $B=B_{3^n}$, so $\max B=p$. After the previous stage the largest prescribed height in the third free residue is at most $M$. Using the regular windows above, choose $n$ large enough that $M=p^{o(1)}$ along the sequence. Before adding the present stage's sites, the third residue can fit $(1-o(1))r_3(p)$ sites below $p$ while retaining all earlier sites. This follows by taking the regular window beyond the threshold for prescribing that finite prefix with relative loss tending to zero. [Finite-prefix extension theorem](Erdos142AffinePairs.lean)

The two new blocks are $p+B$ and $3p+1+B$. Their union is $p+B_{3^{n+1}}$, an ordinary cap. We can remove $p^{o(1)}$ new sites to prevent every progression meeting earlier sites. One new site and two earlier sites cannot form a progression since $p>2M$. If an earlier site $x\le M$ is completed by two sites of the first block, then $x=p+2b-c\ge2b$ with $b,c\in B$. Remove first-block sites with $b\le M$. The second block by itself extrapolates down only to $2p+1$. The remaining possible cross-block equation is $2b-c=p+1+x$. Choose $J$ minimal with $3^J>2M+4$. Every digit at positions $J$ through $n-1$ of $p+1+x$ is one. The possible incoming carries in $2b-c$ are zero and minus one. With zero carry, a digit one forces the pair $(1,1)$ and the carry remains zero. With carry minus one it permits $(0,1)$, retaining the carry, or $(1,0)$, changing it to zero. Thus across all $x\le M$ there are at most $(n+1)4^J$ endpoint pairs. Remove their upper-block sites. Later stages start above both blocks. This defines one cap whose prescribed sites below any height $H$ number $O(H^{\log_3 2})$, by rapid growth and the cube size bound.

At height $2p$, the first block alone completes all but $O(p^{1-\delta})$ targets, for an absolute $\delta>0$. For a target $y$, its relative height $y-p$ lies in $[-p,p)$. The positive heights obey the many-representations estimate above for $B$, and reflection of both endpoints by $b\mapsto p-b$ gives the negative heights from positive heights $p-(y-p)\in[0,2p]$. The $p^{o(1)}$ omitted sites and the endpoint at $2p$ destroy at most twice their number of representations per target. The same argument at height $4p$ uses the union as the larger translated cube, with at most two further endpoint omissions from the interval boundary. Consequently a cap containing the pins has only $o(r_3(p))$ sites in the third residue at heights $2p$ and $4p$. The count includes the pins themselves. The permanent guards and all residues outside $U\cup V$ likewise contribute $o(r_3(p))$ in total by the guard covering identity and the ternary endpoint representation.

Set $N=37p$. The three capacities are $(3+o(1))r_3(p)$, $(4+o(1))r_3(p)$ and $(8+o(1))r_3(p)$, since a simultaneous choice of caps in the free residues yields a cap and $r_3(\lfloor\lambda p\rfloor)\sim\lambda r_3(p)$ on these scales for every fixed $\lambda>0$. Each unrestricted column of any near-maximizer must attain its own capacity up to $o(r_3(p))$. For $h=p,2p,4p$, a cap in $[0,h)$ of that size has uniform macroscopic occupation. Partition it into $q$ roughly equal intervals for fixed $q$. Every interval contains at most $r_3(\lceil h/q\rceil)\sim r_3(h)/q$ sites, so each interval attains that bound up to $o(r_3(h))$. Taking $q$ arbitrarily large gives the assertion for every interval, including in the third residue when it is live at the first length. In particular the three-scale curvature ratio tends to $3/2$ with no macroscopic one-site bias at any tested length.

This example has a different calibrated population at each length. In any model admitting a single random cap on $[0,2N)$ with equal expected occupation of the two halves and expected first-half size at least $(1-\varepsilon)V_Q(N)$, the capacity at $2N$ is at least $2(1-\varepsilon)V_Q(N)$ provided the random cap respects the required pins. This follows by adding the two expectations. In the example, the mismatch of the two length scales occurs in one residue even though their separately normalized spatial measures both converge to Lebesgue measure. The example addresses one-point occupation and fixed-fraction extremality. The unrestricted interval maximum and a coupling of its two half-interval optimizers are separate questions.
