# Completions through sites of an interval

Fix \(k\ge3\). Let \(A\subset[0,N)\) contain no nonconstant \(k\)-term arithmetic progression. A completion through \(x\) is a progression
\[
a,\ a+d,\ \ldots,\ a+(k-1)d,\qquad d>0,
\]
with \(x=a+id\) and all its other vertices in \(A\). A site in \(A\) has no completion. Write \(r=r_k(N)\), \(r_h=r_k(h)\), and \(\Delta=r-|A|\).

## The finite estimate

Fix a positive integer \(h\), a set \(W\subset[0,N)\), and \(m\) affine functions \(L(x)=u x+v\) with arbitrary real coefficients. There is a family of \(\nu\) vertex-disjoint completions through \(W\), each with \(d\ge h\) and \(\lvert d-L(x)\rvert>h\) for every listed function, such that
\[
 |W|r_h
 \ \le\ (N+h)\Delta+
 \bigl(2kh+1+(56h+4)m\bigr)|A|
 +(N+h+r_h)k\nu.
\]
If \(W\) has no such completions, the estimate holds with \(\nu=0\). The dependence on the number of functions is uniform in their slopes and intercepts. [Finite estimate and matching](Erdos142CompletionLines.lean)

Choose a fixed extremizer \(C\subset[0,h)\). For each \(0\le s<N+h\), insert the sites \(J_s=W\cap(s-C)\) after clearing old sites within \(kh\) of \(s\). The inserted set is progression-free. A mixed progression of short step has all its sites within the cleared interval. A progression of step at least \(h\) meets \(J_s\) at most once. Summing over \(s\), each site in \(W\) appears \(r_h\) times, and each old site is cleared at most \(2kh+1\) times. This gives the bound for an empty list of functions and a test set containing no remote completions. [Averaged local replacement](Erdos142RemoteCompletions.lean)

To exclude a line \(L\), consider a marked term \(x=a+id\) of a completion satisfying \(|d-L(x)|\le h\). One can choose another index at displacement \(p\in\{-2,-1,1,2\}\) from \(i\) such that \(|1+pu|\ge 1/3\). At either end one can use \(1,2\) or \(-1,-2\), because \(2(1+u)-(1+2u)=1\). At an interior site the choices \(1,-1\) also suffice. The old site \(y=x+pd\) then satisfies
\[
 \left|s-\frac{y-pv}{1+pu}\right|\le 7h
\]
whenever \(x\in J_s\). For fixed \(y,L,p\) at most \(14h+1\) integer shifts \(s\) satisfy this inequality. Delete these possible old sites in addition to the first clearance. Four displacements give the stated cost per line. Finally remove the at most \(k\nu\) vertices of a maximal disjoint family, and apply the bound with no remaining completions to the reduced source and test set. [Counting proof](Erdos142CompletionLines.lean) · [Matching argument](Erdos142RemoteCompletions.lean)

## Two consequences at different scales

For exact maximizers, there is an independently specified \(h=h_k(N)\to\infty\) such that every list of at most \(h\) affine functions leaves fewer than \(N/h\) sites without a completion of step at least \(h\) outside all the tubes. The Lean statement uses the integer fourth root of a reciprocal-density upper bound obtained from quantitative Szemerédi. It applies to every sufficiently large \(N\). [Growing-width theorem](Erdos142CompletionLines.lean) · [Reciprocal-density bound](Erdos142GeneralUpper.lean)

The finite inequality gives faster scales when combined with the interval density estimates. Write \(u=\log(N/r_k(N))\), and let \(b=\lceil\log_2 k\rceil\). The lower bound \(r_k(h)/h\ge\exp(-C_k(\log h)^{1/b})\) shows that for \(h=\lfloor\exp(c_k u^b)\rfloor\), with \(c_k>0\) sufficiently small, \(r_k(h)/h\ge e^{-u/4}\). For an exact maximum, the missing fraction is at most \(O_k((1+m)e^{-3u/4})\). In particular \(m\le e^{u/4}\) gives a missing fraction \(O_k(e^{-u/2})\). In the three-term case, put \(Y=(\log N/(1+\log\log N))^{1/6}\). The upper bound \(r_3(N)/N\le e^{-cY}\) and Behrend's lower bound permit the independently chosen widths \(h=\lfloor e^{c_1Y^2}\rfloor\) and menu sizes \(m\le e^{c_2 Y}\), with a missing fraction \(O(e^{-c_3Y})\) for suitable positive constants. These rates follow from the finite inequality. The separately encoded growing-width theorem uses the Ackermann threshold. [Lower estimates](Erdos142SlabResult.lean) · [Three-term upper estimate](Erdos142KMResultSix.lean)

For a sequence \(N_j\to\infty\), suppose all interval ratios converge to a tangent profile \(f(t)=\lim_j r_k(\lfloor tN_j\rfloor)/r_k(N_j)\) for \(t>0\). Tiling gives \(f(t)\le\lceil t/s\rceil f(s)\) when \(t/s\) is nonintegral. An endpoint tile of bounded length has vanishing normalized cardinality, so the same inequality holds at integer ratios. Consequently \(L=\lim_{s\downarrow0} f(s)/s=\sup_{t>0} f(t)/t\) exists, possibly with value infinity. If \(L\) is finite, every spatial limit of a cap of cardinality \((1-o(1))r_k(N_j)\), normalized by \(r_k(N_j)\), has density at most \(L\) relative to length. When \(L=1\), the spatial limit on \([0,1]\) is uniform and \(f(t)=t\) for \(0<t\le1\). These conclusions use only interval counts.

If \(L=\infty\), fix any \(\beta>0\) and any bound \(m\) on the menu size. Take \(0<t<1/2\) with \(\beta f(t)>2(2k+56m)t\). The finite matching theorem at \(h=\lfloor tN_j\rfloor\) implies, for all sufficiently large \(j\), a family of at least \(c_{k,\beta,m,f}r_k(N_j)\) vertex-disjoint completions through every \(W\) of size at least \(\beta N_j\). This holds for every source with relative extremal deficit \(o(1)\), and the affine menu may change with \(j\). Each common difference stays at least a fixed macroscopic distance from zero and from all the prescribed lines after normalization. For finite \(L\), the same argument applies whenever \(\beta L>2k+56m\), by taking a sufficiently small positive \(t\) and using the strict margin in the inequality.

An all-length asymptotic for \(r_k(N)\) would need further information. The matching estimate supplies a necessary condition for an extremizer to resist interval replacement. It gives no general method for preserving the old vertices and inserting the new charts simultaneously when the completions have dispersed directions.
