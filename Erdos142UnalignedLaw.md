# Integer caps and signed laws with unaligned units

For a triple write \(D=x+z-2y\). Fix a positive integer \(q\) dividing every nonzero defect in the law, and write \(m=D/q\). The signed drift bound \(\zeta\) means that
\[
 |\mathbb E[\operatorname{sgn}(m)(f(x)+f(z)-2f(y))]|\le\zeta
 \qquad (0\le f\le1).
\]
At phase zero a unit is incompatible with binary digit insertion when its residues have defect \(-q\operatorname{sgn}(m)\). Indeed, the defect of the bit-zero placement is \(2D-\Delta(x\bmod q)\), whereas the three free bits can change it by at most \(2q\). There are genuine ordinary caps with a diffuse signed law of mean absolute defect strictly less than two, yet no unit row in the entire source is compatible at a prescribed phase. The construction reaches size at least \(r_3(N)/F(N)\) for every arbitrarily slowly divergent \(F\). [Phase and sign identities](Erdos142OppositePhases.lean)

## The sharp two-tag example

For every \(F(N)\to\infty\) and all sufficiently large \(N\) there is an ordinary cap \(A\subset[0,N)\) of size at least \(r_3(N)/F(N)\), with a radix \(q=o(N)\) such that every unit in the source is incompatible at phase zero. One law on the source has signed error \(O(q/N)\), mean absolute defect tending to \(3/2\) and unit mass at least one half. Its unsigned pooled marginal, with weights \(1/4,1/2,1/4\) on the three roles, is within \(O(q/N)\) of uniform in total variation, and every role has point masses \(O(1/|A|)\).

Use the tags \(J=\{-1,0\}\) modulo six and radix two. A positive unit can only have tags \((0,-1,0)\), and a negative unit only \((-1,0,-1)\). In both cases the tag residues modulo two have the opposite defect. Zero defect requires all tags equal. Let \(S_n\) consist of the \(n\)-digit ternary words on \(0,1\), a cyclic and ordinary cap with uniform law \(U_n\). Its canonical signed high laws on cyclic defects \(\pm1\) have equal normalized endpoint marginals on the left and right. Write them as \(E_+, E_-\), and the center marginals as \(C_+,C_-\). They obey \(E_++C_-=E_-+C_+=2U_n\). Each cyclic defect wraps in the ordinary integer chart with probability exactly \(3^{-n}\). [Explicit ternary recursion and identities](Erdos142AllDefectCaps.md)

Take the following four rows with equal probability. The actual site is its tag plus six times its high word, followed by a common translation by two to make every site nonnegative.

| nominal defect in radix units | tags | high words |
|---:|---|---|
| +1 | \((0,-1,0)\) | one common \(U_n\) word |
| −1 | \((-1,0,-1)\) | one common \(U_n\) word |
| +2 | \((-1,0,-1)\) | canonical positive law |
| −2 | \((0,-1,0)\) | canonical negative law |

Before deleting high wraps the signed charge at tag zero equals a multiple of \(2U_n-C_+-E_-\), and at tag minus one a multiple of \(E_++C_--2U_n\). Both vanish as measures. The unsigned marginal at tag zero is \(U_n/4+(C_++E_-)/8=U_n/2\), with the reflected identity at tag minus one. Thus the unsigned marginal is exactly uniform on the whole source. After conditioning on no wrap, write \(a=3^{-n}\). The wrap event has mass \(a/2\) and occurs only on doubles. Ordinary defects and signed drift satisfy
\[
 \mathbb E|m|=\frac{3/2-a}{1-a/2},\qquad
 \Pr(|m|=1)=\frac{1/2}{1-a/2},\qquad
 \zeta\le\frac{a}{1-a/2}.
\]
Conditioning changes the pooled marginal by at most \(a/2\) in total variation. The source \(J+6S_n+2\) is an ordinary cap by successive reduction on the two digit sets. Let \(g=\lfloor N/(10\cdot3^n)\rfloor\) and \(B\) be a maximum ordinary cap in \([0,\lfloor g/2\rfloor)\). Appending an identical independent lower word from \(B\) gives the source \(A=B+g(J+6S_n+2)\) and radix \(q=2g\). It preserves all properties: an ordinary progression or unit must first have zero low-word defect by reduction modulo \(g\), forcing its three low words equal. Interval partition gives \(|A|\gg(2/3)^n r_3(N)\) and \(q/N\asymp3^{-n}\) when \(3^n=o(N)\). Let \(n\to\infty\) sufficiently slowly.

For any source with all units incompatible at a phase, testing signed drift against the shifted residue divided by \(q\) shows \(2p_1\le1+\zeta\), where \(p_1\) is the unit mass. Indeed the signed residue defect equals minus one on every unit and is at most one elsewhere. Since \(\mathbb E|m|\ge2-p_1\), its limit inferior is at least \(3/2\) when signed drift vanishes. The example attains this value. Its unit rows have repeated source endpoints.

## A version with three distinct sites in every row

The construction below has the same size and drift estimates, a mean below \(30/17\), and unit mass at least \(11/34\). It also has a source-wide exclusion of compatible units at phase zero. All sampled rows have three distinct sites.

## Two high-word laws with unequal weights

Write \(S_n\) for the nonnegative integers with \(n\) ternary digits in \(\{0,1\}\), and \(U_n\) for their uniform law. Its cyclic positive and negative laws from the ternary-cube construction have endpoint and center marginals satisfying
\[
 E_+ + C_-=E_-+C_+=2U_n .
\]
Each signed cyclic target fails as an ordinary integer target with probability \(3^{-n}\). The underlying recursion appends a common uniform high word on the two low noncarry branches, and the same signed law recursively on the carry branch. [Proof of the two marginal identities](Erdos142AllDefectCaps.md)

Take \(n\ge1\), and let \(E_+,C_+,E_-,C_-\) now denote the canonical marginals at length \(n-1\). Construct a new positive law on \(S_n\) using the low row \((0,1,0)\) with probability \(1/5\) and one of \((0,0,1),(1,0,0)\) with probability \(2/5\) each. In the first case append the old canonical positive law. In the two other cases append one common uniform high word. For the new negative law always use the low row \((1,0,1)\) and append the old canonical negative law.

Write \(e_+,c_+,e_-,c_-\) for the new normalized endpoint and midpoint marginals, and let \(U=U_{n-1}\). Their measures on the low-bit halves are as follows.

| measure | low bit 0 | low bit 1 |
|---|---|---|
| \(5e_+\) | \(2U+E_+\) | \(2U\) |
| \(5c_+\) | \(4U\) | \(C_+\) |
| \(e_-\) | zero | \(E_-\) |
| \(c_-\) | \(C_-\) | zero |

The two canonical identities give \(5(e_+-c_+)=e_--c_-\) on each half. All new marginals have density at most four relative to \(U_n\). For \(t=3^{-(n-1)}\) the positive high row fails its ordinary target with probability \(t/5\), and the negative high row fails with probability \(t\).

## Three low tags

Take the cyclic tags \(J=\{7,8,12\}\) modulo fifteen, with radix three. The possible low defects modulo fifteen are as follows. The endpoint pairs, in column order, are \((7,7),(7,8),(7,12),(8,8),(8,12),(12,12)\).

| center | residues of the six defects |
|---:|---|
| 7 | 0, 1, 5, 2, 6, 10 |
| 8 | 13, 14, 3, 0, 4, 8 |
| 12 | 5, 6, 10, 7, 11, 0 |

Only the three constant rows have zero defect. The sole unit row modulo fifteen is \((7,8,12)\) and its endpoint reversal, with defect \(+3\). Its residues modulo three have defect \(-3\). [Kernel-checked finite classification](Erdos142SameLawRadices.lean)

Write \(M=(10c_++e_-)/11\). A common high word means a single word used across all three roles with law \(M\). Use the following five rows, symmetrizing the endpoints. In the high part, append fifteen times each coordinate of the indicated high row.

| row | low sites \((x,y,z)\) | ordinary target \(m\) in units of three | weight | high row |
|---|---|---:|---:|---|
| a+ | \((7,8,12)\) | +1 | 11/34 | common |
| b+ | \((7,12,8)\) | +2 | 10/34 | positive |
| c+ | \((8,7,12)\) | +2 | 11/34 | common |
| a− | \((7,8,12)\) | −4 | 1/34 | negative |
| c− | \((8,7,12)\) | −3 | 1/34 | negative |

The nominal signed charge at each site of \(J+15S_n\) is zero. At tag 12 this is the measure equality \(10c_+=11M-e_-\). At either of the other tags it is \(2(11M-c_-)=10e_++11M-e_-\), which follows by substituting the definition of \(M\) and the unequal-weight high identity. All marginal and site-load bounds follow from the bounded densities of the high laws relative to \(U_n\).

Discard the rows where a high defect wraps. With \(t=3^{-(n-1)}\), their probability is \(2t/17\), and their contribution to the unconditioned expectation of \(|m|\) is \(11t/34\). Thus the retained ordinary law has
\[
 \mathbb E|m|=\frac{60-11t}{34-4t}<30/17,\qquad
 \Pr(|m|=1)=\frac{11}{34-4t},\qquad
 \zeta\le\frac{4t}{17-2t}.
\]
The last inequality follows since the signed test on each discarded row has absolute value at most two. Projecting any ordinary progression modulo fifteen first forces equal low tags, and then the ternary cap forces equality of the high words. All five rows in the law itself have three distinct tags.

## Transfer to the given interval

Take \(g=\lfloor N/(20\cdot3^n)\rfloor\) and let \(B\) be a maximum ordinary cap in \([0,\lfloor g/2\rfloor)\). Form \(A=B+g(J+15S_n)\) and increase the radix to \(q=3g\). This fits in \([0,N)\). Any ordinary progression forces the lower-word defect to be divisible by \(g\). Its absolute value is less than \(g\), so all three lower words coincide and the high cap proves triviality. The same divisibility argument for a unit defect shows that all lower words equal some \(b\in B\); the high tags must be the single unit row in the table. The three actual residues modulo \(3g\) are then \(g+b,2g+b,b\), in either endpoint order, giving defect \(-3g\). Thus no unit in the entire source is compatible at phase zero.

Append the same independent uniform \(b\in B\) in all three roles. The signed drift bound persists by conditioning on \(b\), and each role's maximum point mass is divided by \(|B|\). For \(3^n=o(N)\), interval partition gives
\[
 |A|=3\cdot2^n r_3(\lfloor g/2\rfloor)\gg(2/3)^n r_3(N),
 \qquad q/N\asymp3^{-n}.
\]
Given \(F(N)\to\infty\), choose \(n\to\infty\) sufficiently slowly that the cardinality bound is at least \(r_3(N)/F(N)\). The construction leaves open the case \(|A|/r_3(N)\to1\). Its unsigned role marginal has a bounded density relative to uniform measure; exact uniformity on the full source does not follow from the high-word identities.

## Uniform lower fibers for the three-distinct-site example

The unsigned marginal of the three-tag law can additionally be brought within \(O(q/N)\) of uniform measure on the enlarged source, and every nonzero pair overlap can be made \(o(|A|)\). To see this, replace the identical lower words in the last construction by different caps in each high fiber. Let \(u_x\) be the conditioned high site's pooled role marginal. Then \(u_x\asymp2^{-n}\) uniformly in the site. For the lower estimate, the common high law \(M\) has measures \(8U/11\) on the low-zero half and \((2C_++E_-)/11\ge2U/11\) on the low-one half. Every site of each of the three tags receives this law with an absolute positive coefficient from a surviving common-word row.

Choose a prime \(p\asymp N/3^n\) sufficiently small that the construction still fits in the interval, and put \(g=2p\), \(q=3g\). Let \(s=r_3(\lfloor p/2\rfloor)\) and \(m_x=\lfloor c2^n u_x s\rfloor\), where \(c>0\) is a small absolute constant ensuring \(m_x\le s\). At each high site start with any size-\(m_x\) subset of a maximum in the half interval. It is a cyclic cap modulo \(p\). Take an independent uniform affine image in \(\mathbb F_p\), using its representatives \(B_x\) in \([0,p)\). Form \(A=\bigcup_x(gx+B_x)\). Its size satisfies the same lower bound up to an absolute constant because \(m_x\asymp s\). Its cap property holds: a progression forces the lower-word defect to vanish since its absolute value is less than \(g\), then forces the high sites equal, and then lies in a single cap. At a unit, the lower words can differ, but their zero defect still gives the same unfavorable residue defect \(-q\).

For each retained high row, lift it by a uniform ordinary progression among its three masks, conditioning away the exceptional vertices described below. All three masks for this row are independent. Let \(D=\lfloor\sqrt p\rfloor\), and count lower progressions of steps \(-D\le d\le D\) in the ordinary interval. For site \(b\) of role \(j\), denote its degree by \(d_j(b)\), and put \(M_j=(2D+1)m_{j'}m_{j''}/p^2\). Conditional on that site's membership, the other two masks are still independent. If the site lies at least \(2D\) from both boundaries, its mean degree is \(M_j\); everywhere it is at most \(M_j\). For different steps, each of the other two masks is queried at distinct residues, so their joint indicators have nonpositive covariance by two-transitivity. The variance is therefore at most \(M_j\). Averaging over the role's own mask gives
\[
 \mathbb E\frac{1}{m_j}\sum_{b\in B_j}(d_j(b)/M_j-1)^2
 \ll M_j^{-1}+D/p=p^{-1/2+o(1)}.
\]
Here \(s=p^{1-o(1)}\) follows already from Behrend's lower bound. For \(n=o(\log p)\) the number of high rows is \(p^{o(1)}\). Markov's inequality gives the simultaneous upper bound \(p^{-1/4}\) for every row and role with probability tending to one. For a fixed row let \(V=m_jM_j\), independent of \(j\). Its number of lower edges is \(V(1+O(p^{-1/8}))\) by Cauchy–Schwarz. Discard edges touching any vertex with \(d_j(b)>2M_j\). These cost at most \(6Vp^{-1/4}\), using \(z\mathbf1_{z>2}\le2(z-1)^2\). Each marginal of a uniform retained edge has point masses at most \(3/m_j\) and is within \(O(p^{-1/8})\) of uniform on its mask in total variation.

Test signed drift first against the fiber averages of the observable. The replacement of the uniform fiber laws by the actual lower-edge marginals adds at most \(O(p^{-1/8})\) to the signed error. Similarly the pooled marginal differs by \(O(p^{-1/8}+1/s)\) from uniform on all of \(A\): the target fiber masses \(m_x/\sum m_z\) differ from \(u_x\) in total variation by \(O(1/s)\) owing to integer rounding. These errors are smaller than \(q/N\asymp3^{-n}\) for the slow choice of \(n\) above. The pointwise load bound follows from \(m_x\asymp 2^n s u_x\) and the conditional point-mass estimate.

Finally fix \(\theta>0\). A physical shift determines at most one possible low difference in \((-p,p)\), and hence at most one high displacement, because \(g=2p\). For zero high displacement and nonzero shift, each column has probability \(p^{-c_\theta}\) of overlap at least \(\theta s\) for some \(c_\theta>0\): its random multiplier sends the prescribed low difference to a uniformly random nonzero residue, and the polynomial popular-period bound applies to the cyclic cap. For nonzero high displacement the two masks in each candidate column pair are independent. The intersection count before restricting the ordinary low difference has mean \(m_xm_y/p=o(s)\) by Roth's theorem, and variance at most this mean by two-transitivity. The probability of exceeding \(\theta s\) is consequently \(O_\theta(1/p)\). The graph of all candidate column pairs has degree at most two. A macroscopic overlap thus requires \(\gg_\theta 2^n\) disjoint heavy pairs, or that many independent heavy columns in the zero-displacement case. There are at most \(2^{O(2^n)}\) subfamilies and \(O(N)\) shifts. As \(n\to\infty\) the union bound tends to zero. A diagonal choice of \(\theta\to0\) gives the claimed simultaneous overlap bound. [Polynomial bound on popular periods](Erdos142PopularPeriods.lean)
