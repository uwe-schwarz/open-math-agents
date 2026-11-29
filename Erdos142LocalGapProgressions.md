# Progressions within a fraction of each site's next gap

Fix \(k\ge3\) and \(0<\eta<1\). There are constants \(C>0\) and \(s<1\), depending only on \(k,\eta\), with the following property. Let \(S\subseteq\{0,\ldots,N-1\}\) have more than \(C N^s\) sites. There are distinct increasing \(a_0,\ldots,a_{k-1}\in S\), each with an immediate successor \(a_j^+\) in \(S\), and integers \(x,d\) satisfying
\[
 d\ge\max_j(a_j^+-a_j)>0,\qquad
 0\le x+jd-a_j<\eta(a_j^+-a_j)\quad(0\le j<k).
\]
For a progression-free \(S\), at least one of the displacements is positive. The permitted displacement can differ at every site and always points to the right.

Choose an integer \(B\ge4\) such that \(2r_k(B)<\eta(B-2)\). Szemerédi's theorem gives such a \(B\). Suppose \(S\) meets each of \(B\) consecutive bins of \(w\) integer sites. Let \(l,r\) be its first and last sites in their union. Then \(r-l\ge(B-2)w\). Every consecutive gap \(g\) between \(l\) and \(r\) has \(g\le2w\), since two successive occupied bins have width \(w\) each. In a gap starting at \(a\), mark the integers \(a+e\) with \(0\le e<\eta g\). The marked sets are disjoint and have at least \(\eta(r-l)\) sites in total. Some residue modulo \(2w\) contains more than \(r_k(B)\) marked sites. Its quotient sites occupy an interval of length at most \(B\). Hence they contain a nonconstant \(k\)-term progression. Lifting gives a common difference \(d\ge2w\). Two terms cannot come from one gap. The starting sites of the selected gaps and their successors have the required properties in \(S\).

If \(S\) contains no such pattern, every interval in the \(B\)-adic subdivision of \([0,B^h)\) has an empty child whenever it is subdivided into \(B\) bins. Induction shows there are at most \((B-1)^h\) occupied sites. Covering \([0,N)\) by the smallest such \(B\)-adic interval proves the claim with \(s=\log(B-1)/\log B\) and \(C=B\). All patterns found inside a subinterval use successors in that same subinterval, so restriction to a consecutive block preserves the successor relation needed for this argument.

The number of disjoint witnesses has a bound polynomial in the density. If \(|S|=\alpha N\), choose \(M=\lceil(4C/\alpha)^{1/(1-s)}\rceil\) and assume \(N\ge M\). Split the interval into blocks of length \(M\) and one possible shorter block. Blocks with no witness have at most \(2N C M^{s-1}\le |S|/2\) sites in total. At least \(|S|/(2M)\) blocks therefore give pairwise disjoint witnesses, each of span at most \(M\) including the selected successors. In particular, a sequence of actual \(k\)-term progression-free sets of size \(N^{1-o(1)}\) has \(N^{1-o(1)}\) disjoint witnesses of span \(N^{o(1)}\) for each fixed \(\eta\). This applies to extremizers by the Behrend lower bound at length three. This count permits a vanishing fraction of the original sites.

A power-size hypothesis has substance. For a large enough fixed base \(L\), take digit words of length \(h\) over \(\{0,1\}\) in radix \(L\). In any three increasing words, their highest differing digit splits them into two groups. One consecutive gap is at most \((L^j-1)/(L-1)\) and the other is at least \(L^j-(L^j-1)/(L-1)\). Their ratio exceeds \(L-2\). The gap ratio of successive sites displaced by amounts in \([0,\eta d)\) from an ordinary progression is at most \((1+\eta)/(1-\eta)\). Choosing \(L-2>(1+\eta)/(1-\eta)\) excludes the pattern in sets of size \(2^h=(L^h)^{\log_L2}\).

The finite tree bound and the existence of an admissible base have kernel-checked proofs. The Lean proof uses bins of width \(w\), stride \(3w\), and precision \(1/H\). Choosing \(1/H\le\eta\) gives the stated threshold with a possibly larger base. [Finite and all-depth theorems](Erdos142LocalGapProgressions.lean)

Known metric estimates for approximate progressions measure all errors against their common difference. The individual successor gaps enter the statement here. [Fraser, Shmerkin and Yavicoli](https://arxiv.org/abs/1910.10074)

## Many integer translates simultaneously

Fix \(k\ge3\), a finite \(k\)-progression-free palette \(C\subseteq[0,L]\) with at least two elements, and an integer \(m\ge1\). Write \(K=2k(L+1)\). Given a \(k\)-free \(A\subseteq[0,N)\), call the owner \(a\in A\) safe at \(t\) if
\[
 u t\ne v|b-a|\quad
 (b\in A\setminus\{a\},\;1\le u\le K,\;1\le v\le k).
\]
One owner is unsafe at at most \(Kk\,r_k(4Km+1)\) shifts \(m\le t<2m\). Indeed every possible \(b\) is within \(2Km\) of \(a\), and each \((b,u,v)\) forbids at most one shift. This is \(o_k(m)\) for a fixed palette. For any specified set of eligible owners \(E\subseteq A\), double counting and Markov's inequality show that, outside a proportion at most \(\sqrt{Kk\,r_k(4Km+1)/m}\) of shifts, the unsafe proportion of \(E\) is at most the same number. The estimate is uniform in the original interval and cap.

If \(a\) is safe, the points \(a+ct\), \(c\in C\), cannot coincide with points in another cell \(b+C t\). A coincidence would give \(|b-a|=|c-c'|t\). Moreover, a nonconstant \(k\)-AP in the union of safe cells uses \(k\) different owners. For suppose \(x_i=a+c_it\), \(x_j=a+c_jt\) are two terms with the same owner, \(i<j\). If \(x_\ell=b+c_\ell t\) has \(b\ne a\), then
\[
 (j-i)(b-a)
   =[(\ell-i)(c_j-c_i)-(j-i)(c_\ell-c_i)]t .
\]
The nonzero coefficient has absolute value at most \(2kL\), contradicting safety. If all owners agree, the palette coordinates themselves form a nonconstant \(k\)-AP. The same reasoning applies when some owners only carry the base mark \(0\), possibly unsafe, and **all owners carrying multiple marks are safe against the entire original set**.

Take all owners eligible. For a shift with unsafe proportion at most \(\delta\), any residual subset \(U\) of safe owners with \(|C|\,|U|>r_k(N+2Lm)\) still supports a nonconstant translated \(k\)-AP on \(k\) distinct owners. Greedily take disjoint owner supports. The fraction of \(A\) left unmatched is at most
\[
 \delta+\frac{r_k(N+2Lm)}{|C|\,|A|}.
\]
For \(|A|/r_k(N)\to1\), the ratio \(r_k(N+2Lm)/|A|\) tends to one for fixed \(C,m\), by subadditivity and unbounded growth. Taking a cap palette of size greater than \(3/\varepsilon\) and then \(m\) large gives a matching covering \(1-\varepsilon\) of every near-maximum cap at every sufficiently large \(N\), at all but an \(\varepsilon\) fraction of the shifts in \([m,2m)\). All displacements are nonnegative multiples of the same shift. Since the input is a cap, each matched ordered tuple has a nonzero consecutive second-difference vector in \(-t\Delta^2(C^k)\). Sorting its owners still gives a monotone approximation with errors between zero and \(Lt\), though the sorted errors need not be multiples of \(t\).

For the local-gap conclusion keep \(C=\{0,1\}\) and give the second mark only to safe owners whose immediate successor is more than \(4m/\eta\) sites away. There are \(\gg_{k,m,\eta}|A|-1\) eligible owners. In fact take \(Q=\lceil4m/\eta\rceil+1\) and choose \(J\) with \(r_k(QJ)<J\). A run of \(J\) successive sites with all successive gaps below \(Q\) would lie in an interval of length \(QJ\), which is impossible. Therefore at least \(|A|/J-1\) gaps have length at least \(Q\). All extra marks are inside the corresponding gap and before the next owner. Thus an output \(k\)-AP gives increasing distinct original owners and bounded integral errors strictly below \(\eta\) times their individual next gaps for every shifted site. Every such \(k\)-AP has step at least \(m\). A shifted term is separated from the preceding owner's marks by at least \(t\) and from the following owner's marks by at least \(Q-t\). One terminal original site may have no successor; discarding that site costs one point and gives the exact successor condition on all owners.

The enlarged set inside \([0,N)\) has at least \(|A|+(1-\delta)(|A|/J-1)-1\) points. Given a maximal matching of disjoint owner supports, erase its owners and both marks per owner. The remaining points form a cap. Hence EVERY near-maximum input contains \(\gg_{k,m,\eta}|A|\) disjoint such local-gap tuples, for all the good shifts. This conclusion holds at every sufficiently large interval length. For \(k=3\) the source defects are in \(\{-2t,-t,t,2t\}\), and some single value has a linear-size matching. For \(k>3\), pigeonholing the finitely many role words gives a common nonzero defect vector on a positive fraction of the matching. The defect vector can depend on the input and shift.

A maximum input also has a one-shifted-site witness for each eligible safe \(a\). Insert just \(a+t\) into the original cap. Maximality gives an AP through the new point; safety excludes the old \(a\) from its other roles. Some single shifted role occurs for a positive fraction of the eligible owners. These individual completions can share old sites. The finite bad-shift count, its sum over arbitrary eligible owners, and the matching bound for whole safe cells are kernel-checked. The matching theorem bounds the unmatched cardinality multiplied by the palette size. The argument with extra marks restricted to large gaps is a paper consequence of the repeated-owner criterion. [Exceptional shifts, distinct owners and the matching](Erdos142BoundedJitter.lean)

## Near-uniform distributions in each position

Let \(n=|A|\), and suppose every subset of \(A\) of size greater than \(\delta n\) contains a row of a specified ordered \(k\)-tuple family. There is a subprobability distribution on these rows assigning at most \(1/n\) mass to each given site in each given role, of total mass at least \(1-O_k(\delta^{1/(k-1)})\) for \(k\ge3\). In particular the normalized distributions in **each** position approach uniformity in total variation as \(\delta\to0\).

Use the linear program for a fractional matching with a separate copy of \(A\) in each of the \(k\) roles, each site capacity \(1/n\). Its dual minimizes the mean of \(D(x)=\sum_j f_j(x)\), subject to nonnegative site costs and \(\sum_j f_j(x_j)\ge1\) on every row. Capping all costs at one preserves feasibility. For \(0<z<1\), partition the sites with \(D(x)<1-z\) using just the first \(k-1\) costs in intervals of width \(z/(2k)\). A row in any one class would have total cost at most \(D(x_{k-1})+(k-1)z/(2k)<1\). Thus each class has at most \(\delta n\) sites. Their total fraction is at most \(\min(1,C_k\delta z^{1-k})\). Integrate this estimate in \(z\) to bound the mean shortfall \((1-D)_+\); finite linear-programming duality gives the claim.

In the palette construction the independence fraction is at most the unsafe fraction plus \(r_k(N+2Lm)/(|C|n)\). The bound for bad shifts is uniform in \(N\). One may therefore take \(m\) proportional to \(N\), say \(m=\lfloor hN/(2L)\rfloor\) for \(0<h\le1\), and obtain the same role laws. Subadditivity gives \(r_k(N+2Lm)\le2r_k(N)\); on a hypothesized plateau of expansion \(1+h\) the factor improves to \(1+o(1)\) for a near-maximum input. Errors at these macroscopic shifts are multiples of \(t\).

Average the capacity-bounded laws over all good shifts in this macroscopic interval. Any fixed pair of owners \(a_i,a_j\) in two specified roles occurs with total weight \(O_{k,C,h}(1/N)\). To see this, the palette word in a realized row is nonaffine in its index: an affine word would give equal labels or a nonconstant AP in \(C\), and equal labels would give a nonconstant AP in \(A\). Some third index \(\ell\) thus obeys
\[
 t\big((\ell-i)(c_j-c_i)-(j-i)(c_\ell-c_i)\big)
  =(j-i)(a_\ell-a_i)-(\ell-i)(a_j-a_i),
\]
with nonzero left coefficient. There are at most \(O_{k,C}(n)\) possible shifts for the fixed two owners, by choosing \(\ell\), \(a_\ell\), and the bounded integer coefficient. The pair costs at most \(1/n\) at each shift. Dividing by the number of good shifts gives the bound. Once the total mass is normalized to one and bounded below by a constant, every two roles have joint entropy at least \(\log N-O_{k,C,h}(1)\), and either role conditioned on the other has entropy at least \(\log(N/n)-O_{k,C,h}(1)\). These conclusions and the fractional matching argument are paper proofs.

Finally, one binary palette keeps the three-term defects in the single orbit of \(t\) under signs and multiplication by powers of two. No three-term-progression-free palette with three or more labels can universally do so. Each pair difference arises as the second difference of a word with two labels equal. In any three increasing labels the two gaps and their sum would therefore all be powers of two times the same magnitude, forcing the two gaps to agree. Also, for \(3\nmid t\), the largest residue class of any \(A\) modulo three has size at least \(n/3\) and contains no row of defect \(\pm t\) or \(\pm2t\). This limits attempts to get arbitrarily small independence ratios with one fixed binary defect class.

## Quantitative scales for the averaged law

For fixed \(k\), let \(|A|=n\ge c\,r_k(N)\) with fixed \(c>0\), and put \(\alpha=n/N\). Write \(\gamma=\log_3 2\). The elementary inequality \(2r_k(x)\le r_k(3x)\) gives \(r_k(B)\ll_k(B/N)^\gamma r_k(N)\) for \(1\le B\le N\), by choosing the largest \(j\) with \(3^jB\le N\). Pick \(w=\alpha^a\), \(L=\lfloor\alpha^{-b}\rfloor\), and \(m=\lfloor wN/(2L)\rfloor\), where \(a,b>0\) are fixed. Take a Behrend cap \(C\subseteq[0,L]\), so \(|C|=L^{1-o(1)}\). Floors are harmless since \(\alpha=N^{-o(1)}\) and \(\alpha\to0\).

The mean unsafe fraction is \(O_{k,c}(\alpha L^2w^{\gamma-1})\), since \(4Km+1=O_k(wN)\). At each shift use the fractional matching on safe owners, with capacity \(1/n\) even on that subset. If at least half the owners are safe, its mass loss relative to the safe population is \(O_{k,c}(|C|^{-1/(k-1)})\), by the dual argument and subadditivity. The shifts with fewer safe owners cost at most twice the mean unsafe fraction. Averaging over every shift and then normalizing therefore gives individual-role total variation errors at most
\[
 O_{k,c}\big(\alpha L^2 w^{\gamma-1}+|C|^{-1/(k-1)}\big).
\]
In the two-role atom count, fixing the coefficient and two owners confines the third owner to an interval of length \(O_k(Lm)=O_k(wN)\). There are at most \(O_k(L)\) possible coefficients and choices of the third index. The resulting normalized joint atom bound is \(O_{k,c}(L^2 w^{\gamma-1}/N)\).

In particular put \(a=1/(2k-\gamma)\), \(b=(k-1)/(2k-\gamma)\). The error of each role is at most \(\alpha^{a-o(1)}\), and either role conditioned on any other has entropy at least \(a\log(1/\alpha)-O_{k,c}(1)\). With \(X_i\) denoting the source owners and \(Y_i=X_i+c_it\) the actual AP, one has \(|Y_i-X_i|\le wN\). For its common positive step \(d\), use the first three roles:
\[
 2\mathbb E d^2=\mathbb E(Y_0^2+Y_2^2-2Y_1^2)
       \ll_{k,c} N^2\alpha^{a-o(1)} .
\]
Indeed the three corresponding source squares have expectations differing by at most their marginal errors times \(N^2\). This provides a common submacroscopic upper bound on the typical step.

There is also a growing lower scale. A row with \(d\le V\) changes labels somewhere because a constant palette word would give an AP in \(A\). For at least one owner \(x\) it therefore has another owner \(y\) with \(|y-x+ht|\le kV\) for a nonzero integer \(|h|\le L\). For \(1\le V\le wN\), each fixed \(x,h\) allows \(O_k(V)\) shifts for each possible \(y\), and \(y\) lies in an interval of length \(O_k(wN)\). Average over \(t\) and use the role capacity \(1/n\) before normalization. This gives \(\Pr(d\le V)\ll_{k,c}V\alpha L^2w^{\gamma-1}\). With the displayed \(a,b\), typical steps exceed \(\alpha^{-a/2}\). The proof gives these conclusions at every large interval length for constant-factor extremizers. It does not require a plateau.

A preassigned finite statistic of the source can be held constant along every row. Apply the fractional matching argument separately on its classes of relative sizes \(p_j\). The total role-mass shortfall, besides discarded unsafe mass, is at most a constant times
\[
 \left(\frac{r_k(N+Lt)}{|C|n}\right)^{1/(k-1)}
 \sum_j p_j^{(k-2)/(k-1)} .
\]
For classes with fewer than half their sites safe, charge the whole class to twice its unsafe mass. For the others, apply the capacity estimate within the safe portion and sum. Thus the admissible prior information is measured by Rényi entropy of order \((k-2)/(k-1)\) relative to \(\log|C|\). Freezing many independent fine observations consumes that same total palette budget. With a macroscopic shift interval and the present collision bound \(L^2\alpha=o(1)\), that budget is at most \((1/2+o(1))\log(1/\alpha)\).

A cardinal consequence compares different fixed progression lengths. Let \(K\) be any integer for which every \(m\)-coloring of \(K\) consecutive indices has a monochromatic nonconstant \(k\)-AP. Then
\[
 \liminf_{N\to\infty}\frac{r_K(N)}{r_k(N)}\ \ge\ m .
\]
A union of \(m\) translates of one \(k\)-cap is \(K\)-free, by coloring each site by a translate that contains it. For any fixed \(T\), translate a maximum \(A\) by \(m\) independent uniform offsets in \([0,T)\). For two translates, after fixing the first, each of its sites belongs to the second with probability at most \(r_k(T)/T\), by the interval bound. The expected union size is at least \(m|A|-\binom m2 r_k(T)|A|/T\). All points lie in \([0,N+T)\), and returning to \([0,N)\) loses at most \(T\) sites. Send \(N\) to infinity, followed by \(T\). In particular for \(m=2,k=3,K=9\), some one of the six adjacent length ratios between \(r_3\) and \(r_9\) is at least \(2^{1/6}-o(1)\) at every large \(N\).
