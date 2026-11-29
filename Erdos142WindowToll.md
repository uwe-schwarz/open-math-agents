# The density cost of inserting an extremal window

For three-term progressions of common difference at most four, a maximum-density periodic word has at most four occupied sites in **every** nine-site interval. A genuine unrestricted cap in a nine-site interval can have five. There is an exact price for inserting such intervals into the periodic model. Write \(A\) for the occupied sites in a period of length \(P\), and \(M\) for the number of window starts modulo \(P\) at which at least five of the nine sites are occupied. Then
\[
 9|A|+M\le4P. \tag{1}
\]
This counts actual windows with multiplicity, including overlapping occurrences. Arbitrary translations, reversals, and joins still satisfy (1). [Lean proof](Erdos142WindowTollFour.lean)

The period-nine cap \(\{0,1,3,4\}\bmod9\) attains density \(4/9\). At this density (1) forces \(M=0\). The interval cap \(\{0,1,5,6,8\}\) has five sites, so using the best window from all optimal periodic orbits would underestimate \(r_3(9)\). Nine is the critical length: every three-term progression on those sites has step at most four.

The period-fourteen word \(10100010110001\) has six occupied sites. Its two five-site windows start at 6 and 8, with the first position numbered 0. It attains equality in (1). If the objective is occupied density plus a bonus \(b\) per five-site window per unit length, the best objective is exactly \(4/9\) for \(0\le b\le1/9\), and strictly exceeds \(4/9\) for every \(b>1/9\). The same two words determine the full tradeoff for limiting window frequencies \(t\in[0,1/7]\): the greatest possible limiting density is \(4/9-t/9\). Take long segments from both periodic words in the required proportions, with four zeros between segments and at the cyclic seam. Only a bounded number of windows meet the two seams. [Exact reward threshold](Erdos142WindowTollFour.lean)

## Local verification

For an eight-bit history \(s\), let \(P(s)\) be the integer potential recorded in the Lean file, with the least significant bit the latest read site. Appending \(x\in\{0,1\}\) gives the nine-bit word \(w=2s+x\) and the next history \(s'=w\bmod256\). Direct finite arithmetic checks
\[
  9x+\mathbf 1_{\{|w|\ge5\}}+P(s)\le4+P(s')
\]
for each admissible nine-bit word. Summing over the period proves (1). The formal proof uses the reverse reading order, which gives the same window statistics. The table was computed by starting all potentials at zero and iterating the update that retains the old value or raises \(P(s')\) to the displayed lower bound. The kernel checks the displayed inequalities directly, independently of how the table was obtained.

## The general finite-graph dichotomy

For cutoff \(D\), the graph of admissible \((k-1)D\)-bit histories presents the bounded-step words. Each edge appends one site. Its cycles give the periodic words, and every closed walk splits into simple cycles. The optimal density is rational, say \(a/p\). Assign each transition with appended bit \(x\) the integer deficit \(a-px\). Every closed walk has nonnegative total deficit.

Mark any family of admissible windows whose occurrence is determined by a single transition. This includes every prescribed length up to \((k-1)D+1\). If no optimal periodic orbit contains one of the marked windows, every simple cycle containing a mark has integer deficit at least 1. A simple cycle has at most \(V\) marks, where \(V\) is the number of histories. Decomposing closed walks consequently gives
\[
 \#\{\text{marks in a period of length }L\}
 \le V\bigl(aL-p|A|\bigr).
\]
Conversely, a marked optimal short cycle is an explicit periodic witness. Thus a positive limiting frequency of marked windows in words approaching the optimum forces occurrence in an exactly optimal periodic word. The Lean theorem proves the cycle-splitting bound for any finite quiver with integer edge statistics. This is an explicit discrete form of the general polyhedral rotation-set theory for finite-state shifts; the factor \(V\) comes from the short-cycle length bound. [Finite graph theorem](Erdos142WindowToll.lean) · [Ziemian, *Rotation sets for subshifts of finite type*](https://doi.org/10.4064/fm-146-2-189-201)

A finite word can always be inserted at arbitrarily small frequency into a sequence of periodic words whose density tends to the optimum: separate one copy from a long optimal segment by \(D\) zero sites on both sides. This gives no bound on the loss per inserted copy. The window-frequency inequality quantifies the distinction. Its constant depends on \(D\) and on the denominator of the optimum, so it gives no uniform relative estimate at increasing critical lengths.

## An elementary family with two forbidden directions

Fix even \(k\ge6\), and take cutoff \(D=2\). In a periodic admissible word of period \(P\), list the gaps \(g_i\) between successive unoccupied sites, repeated cyclically. There is always an unoccupied site, and the step-one condition gives \(g_i\le k\). If \(g_i=k\), its endpoints are of the same parity in the integer lift. Find the nearest unoccupied sites of the opposite parity before and after this gap. They exist because of the step-two condition, and their distance is at most \(2k\). Their separation is at least \(g_{i-1}+k+g_{i+1}\). Therefore \(g_{i-1}+g_{i+1}\le k\).

Let \(B\) denote the number of gaps of length \(k\), and let \(H=P-|A|\) be the number of holes. For each such gap its two neighbors have combined positive deficit \((k-1-g_{i-1})_++(k-1-g_{i+1})_+\ge k-2\). A gap is counted from at most two sides. Consequently
\[
  (k-1)H-P
   = \sum_i(k-1-g_i)_+ - B
   \ge (k-4)B/2.
\]
A word with one hole per \(k-1\) sites is admissible because \(k-1\) is odd. It attains the optimum \((k-2)/(k-1)\). Equality forces \(B=0\), then every gap to equal \(k-1\). Thus all optimal words are translations of this pattern. Every window of length \(2k-2\) in an optimal word has \(2k-4\) occupied sites. The unrestricted maximum at this length is \(2k-3\): remove one of the two central sites to hit all strings of \(k\) consecutive sites, and observe that a progression of step 2 already requires length \(2k-1\). In this family the interval lengths grow with \(k\). The three-term example and this varying-length family leave the fixed-\(k\), growing-\(N\) asymptotic open.

## A bound from every shift of a padded extremizer

Let \(a=r_k(n)\), \(p=n+D>0\), and pad an extremal \(n\)-site word with \(D\) zero sites to make a cyclic word \(W\). Denote the number of occupied sites in its \(n\)-window starting at \(j\) by \(b_j\). For \(0\le j<p\), the positions of the original interval that the new window omits form the single interval
\[
 [\max(0,j-D),\min(n,j)).
\]
Its length is \(m_j=\min(j,p-j,D,n)\). Its occupied sites are an unrestricted cap, so \(b_j\ge a-r_k(m_j)\). If \(g\) is a nondecreasing reward for window size and \(P(g)\) is the greatest periodic mean of occupied sites plus this reward under cutoff \(D\), then
\[
 a+\sum_{j=0}^{p-1}g\big((a-r_k(m_j))_+\big)\le pP(g).
\]
For rational-valued rewards the right-hand side is independently computable by a maximum mean cycle calculation, using histories of length \(\max(n-1,(k-1)D)\). The formal statement accepts any certified upper bound for this mean. [Exact window profile and reward bound](Erdos142WindowPressure.lean)

For the reward \(g(b)=\beta\,\mathbf1_{\{b\ge t\}}\), with \(\beta\ge0\), take any \(0\le h<n\). Either \(a<t+r_k(h)\), or
\[
  a+\beta J\le pP(g),\qquad
  J=\begin{cases}
       p,&\min(D,n)\le h,\\
       2h+1,& h<\min(D,n).
    \end{cases}
\]
In particular, for fixed \(k\ge3\) the inequality \(2^j r_k(\lfloor n/3^j\rfloor)\le r_k(n)\) permits a threshold within any fixed relative tolerance of the unrestricted maximum and \(J\) proportional to \(n\). If such windows are absent from all optimum orbits, the finite-graph bound admits a positive bonus while preserving \(P(g)=\rho_k(D)\). To guarantee a relative improvement when \(D\) grows proportionally to \(n\), this bonus must have order \(\rho_k(D)\). The elementary finite-graph guarantee can be much smaller.

An alternative reward uses no threshold depending on \(r_k(n)\). For \(1\le\ell\le D\), let \(P_{\ell}(\beta)\) be the greatest mean occupied density plus \(\beta\) times the frequency of wholly empty \(\ell\)-windows. The \(D\) padding zeros contain \(D-\ell+1\) such starts. Therefore
\[
 r_k(n)\le(n+D)P_{\ell}(\beta)-\beta(D-\ell+1).
\]
The original upper bound is the case \(\beta=0\). [Kernel-checked empty-window estimate](Erdos142WindowPressure.lean)

### A strict gain over every unweighted cutoff

At \(k=3,n=9\), the optimal unweighted guard bound is exactly \(52/9\). For \(D\le2\), the word \(110\) repeated cyclically has density \(2/3\). At \(D=3\), the cyclic word \(1100\) gives density \(1/2\). For all \(D\ge4\), the unrestricted cap \(\{0,1,3,4,9,10,12,13\}\) in fourteen sites gives \(\rho_3(D)\ge8/(14+D)\), and \(8(9+D)/(14+D)\ge52/9\). Cutoff four attains \(52/9\).

Rewarding a five-site window by \(1/9\) at cutoff four leaves the periodic optimum at \(4/9\) by (1). If \(r_3(9)\ge5\), the padded period of length thirteen contains at least one rewarded window. Hence the resulting upper estimate is \(13(4/9)-1/9=17/3<52/9\). In fact the true caps of sizes four and eight at lengths five and fourteen force every concave majorant of the unrestricted numbers to be at least \(52/9\) at nine. The marked-window bound is strictly below every such majorant. Both estimates round down to the same integer here. [Kernel-checked envelope and separation](Erdos142WindowTollExample.lean)

At seventeen sites an analogous certificate changes the integer upper bound. For cutoff twelve, let \(E\) count the empty ten-site windows in period \(p\). Integer edge potentials on 96,847 valid 24-bit histories give
\[
 208|W|+26E\le67p.
\]
Every legal cyclic history appears in this graph because starting with zeros and appending the history introduces no extra progressions. The checker generates all legal one-bit transitions, raises a potential whenever a transition violates the desired inequality, then checks every inequality on the final potential. Its greatest value is 726. The extremizer padded to length 29 has at least three empty ten-windows, giving \(r_3(17)\le1865/208<9\). In contrast, \(U_3(17)>9\) for the optimized unweighted envelope. Concavity gives \(26U_3(17)\ge25U_3(16)+U_3(42)\), where the first endpoint is at least \(168/19\) and the second is at least 16 by ternary replication of the fourteen-site cap. The edge-potential check here uses exact integer arithmetic in a standalone Python program. Lean checks the implication from that certificate to \(r_3(17)\le8\), and independently checks \(U_3(17)>9\). [Integer certificate program](Erdos142GuardPressure.py) · [Lean statements](Erdos142WindowTollExample.lean)

## When two cutoffs give the same upper bound

Suppose \(D>s\ge1\), \(R=\rho_k(D)<S=\rho_k(s)\), and
\[
 (x+D)R=(x+s)S,\qquad x\ge0.
\]
Take \(\ell=s+1\), write \(w\) for the occupied density of a periodic \(D\)-admissible word, and let \(z\) be its frequency of empty \((s+1)\)-windows. Always \(w\le R\) and \(w+Sz\le S\). For the latter, shorten each cyclic zero run of length \(g>s\) to \(s\). This removes precisely \((g-s)_+\) sites per run. The result is admissible at cutoff \(s\) because a progression with step at most \(s\) cannot cross the intervening \(s\) zeros. The empty word satisfies the inequality directly. For \(0<\beta<S\) these two bounds give
\[
 P_{s+1}(\beta)\le R+(\beta/S)(S-R).
\]
Equality requires a single periodic word attaining both bounds. This follows since the objective is a weighted average of the two bounds and every finite-range objective attains its maximum on a simple cycle.

Such a word has \(z>0\). Every zero run has length at most \(D\), since deleting excess zeros beyond \(D\) would preserve the occupied count and strictly improve its \(D\)-density. Write \(J\) for the number of runs of length \(g>s\), \(p\) for the period, \(H=pz\) for their total excess over \(s\), and \(\theta=H/(J(D-s))\le1\). In the compressed word the \(J\) intervening blocks have total length \(p-H-Js\). Each block, repeated with a guard of \(s\) zeros, is admissible at cutoff \(s\). Since their average padded density attains \(S\), every one has this density. Their mean length is
\[
 \frac{p-H}{J}-s=\theta(x+s)-s\le x.
\]
At least one block therefore has length \(m\le\lfloor x\rfloor\). If \(\lfloor x\rfloor\le(k-1)s+1\), this block is an unrestricted cap and \(r_k(m)/(m+s)=S\). In particular, if all such shorter unrestricted blocks have a strict density deficit at cutoff \(s\), then the empty-window upper bound is strictly below the two scalar lines at their crossing. This is a finite statement and gives a bound for the unrestricted integer problem when \(x\) is integral.

With adjacent cutoffs \(D=s+1\), every long run has exactly \(D\) zeros. Each intervening block individually attains both \(R\) and \(S\) when padded with \(D\) or \(s\) zeros respectively. This forces its length to equal \(x\), so equality requires \(x\) to be an integer. If \(x\) is an integer and \(x\le(k-1)D+1\), equality of the reward bound with the scalar crossing is **equivalent** to \(r_k(x)=(x+D)R\). To check the converse, repeat a true extremizer with a \(D\)-guard. It attains \(R\) and has at least one empty \(D\)-window. The two inequalities already force the frequency to be precisely \(1/(x+D)\), so the compressed bound attains \(S\).

There is also a quantitative estimate which only needs an upper bound for occupancies of short blocks. Put \(d=D-s\), \(e=R-w\), \(f=S-w-Sz\). Suppose every locally \(s\)-admissible word of length \(m\le M\) has at most \((S-\delta)(m+s)\) occupied sites. In any nonempty admissible periodic word the total excess \(T\) of zero runs beyond \(D\) satisfies \(T\le pe/R\), by compressing those runs to \(D\). Consequently the number \(J\) of runs longer than \(s\) satisfies \(dJ\ge p(z-e/R)\). If \(J>0\), shorten each to \(s\) again. A block of length \(m_i\) with \(b_i\) occupied sites has deficit \(L_i=S(m_i+s)-b_i\ge0\), and this is at least \(\delta s\) for \(m_i\le M\). Summing \(L_i+\delta s(m_i+s)/(M+s)\ge\delta s\) gives
\[
 f\ge\delta s\left[\frac{z-e/R}{d}-\frac{1-z}{M+s}\right]_+.
\]
For \(J=0\) the bracket is nonpositive. The empty word also satisfies the bound. The finite summation step is verified in Lean. The cyclic compression arguments in this section are given here as ordinary mathematical proofs. [Finite block estimate](Erdos142WindowPressure.lean)

At the displayed crossing the bracket would equal \((M-x)/((x+D)(M+s))\) if both \(e\) and \(f\) vanished. Consequently for \(M>x\) and \(\delta>0\) one gets a strict payoff. For a quantitative bound use
\[
 \frac{\delta s}{Rd}\, e
 +\left(1+\frac{\delta s}{S}\left(\frac1d+\frac1{M+s}\right)\right)f
 \ \ge\ \frac{\delta s(M-x)}{(x+D)(M+s)} .
\]
This follows by substituting \(z=(S-R+e-f)/S\) and dropping a nonnegative multiple of \(e\) on the right. At \(\beta=S/2\), the advantage in the upper bound over the common scalar crossing is at least \(x+D\) times half the right-hand side divided by the larger coefficient on the left. When \(s,d,M-x,x\) are comparable and \(R/S\) is bounded below, this saves a constant multiple of \((x+D)\delta\). Obtaining the requisite positive relative deficit uniformly at all relevant cutoffs remains open.
