# Density records and simultaneous dilation losses

Fix \(k\ge3\), write \(r(n)=r_k(n)\), and set \(D(n)=r(n)/n\) for positive integer \(n\). Call \(z\) a forward density record when \(D(v)\le D(z)\) for every \(v\ge z\). These records concern the unrestricted maxima over actual progression-free sets.

Suppose \(r(2n)/r(n)\) does not converge to 2. Fix positive integers \(d,M\) and choose any \(J\) with \(2^J\ge6(M+1)\). There is some \(\theta_0>0\) such that for every \(0<\theta<\theta_0\) there are arbitrarily large forward records \(z\) with both properties
\[
 \begin{aligned}
 D(u)&\le e^{-\theta}D(z) &&\text{for every }u\ge z+\lfloor z/d\rfloor+1,\\
 D(u)&\ge(1-4dJ\theta)D(z) &&\text{for every }z\le u\le Mz .
 \end{aligned} \tag{1}
\]
In particular, for any compact real interval \([a,b]\subset(1,\infty)\), choose \(1+1/d<a\) and \(M>b\). At the same true record, *every* dilation on this interval incurs a relative loss of order \(\theta\), including noninteger dilations. The loss on the first line of (1) persists at all later lengths. This is a conditional description of what a failure would require.

## Exact finite records

The envelope \(G(n)=\sup_{v\ge n}D(v)\) satisfies the finite identity
\[
 G(n)=\max_{n\le v<2n}D(v).
\]
Indeed every length \(v\ge n\) splits into \(\lfloor v/n\rfloor-1\) pieces of length \(n\) and one piece of length \(n+(v\bmod n)\). Subadditivity bounds its density by a weighted average of the densities of those two lengths. Thus an actual extremizer at some \(z\in[n,2n)\) attains \(G(n)\). This finite identity still uses interval maxima in its input. [Exact record and envelope](Erdos142RecordDilation.lean)

Records give a useful bound on remainders. Suppose \(z\le u\) and \(v\ge2(z+u)\), with \(z\) a forward record. Split \(v\) into \(q=\lfloor(v-z)/u\rfloor\) pieces of length \(u\) and one remainder \(s\) with \(z\le s<z+u\). The remainder obeys the sharp bound \(r(s)\le sD(z)\). Thus
\[
 qu[D(z)-D(u)]\le v[D(z)-D(v)],\qquad qu\ge v/2.
\]
Taking the supremum over \(v\ge w\) gives
\[
 D(z)-D(u)\le2[D(z)-G(w)]\quad(w\ge2(z+u)). \tag{2}
\]
This comparison retains the size of the density deficit even when it is arbitrarily small. [Anchored remainder theorem](Erdos142RecordDilation.lean)

## Selecting the record

Covering a length \(v\) with \(\lceil v/u\rceil\) intervals gives \(D(v)\le(1+u/v)D(u)\). In particular, for all positive \(u,w\),
\[
 \log G(w)-\log D(u)\le u/w. \tag{3}
\]
Write \(T(n)=n+\lfloor n/d\rfloor+1\) and \(h(n)=\log G(n)-\log G(T(n))\ge0\). Iterating \(T\) at least doubles the argument in \(d\) steps, since each step adds more than the starting length divided by \(d\). A single step increases the argument by at most a factor of three.

If doubling fails, there are an \(e>0\) and arbitrarily large \(n\) with \(\log D(n)-\log D(2n)\ge e\). Choose \(J_0\) with \(2/2^{J_0}<e/2\). Applying (3) with \(u=2n\) and \(w=T^{dJ_0}(n)\) gives
\[
 \sum_{i<dJ_0}h(T^i(n))=\log G(n)-\log G(w)> e/2.
\]
Hence some fixed \(\theta_0>0\) is exceeded by \(h\) at arbitrarily large lengths.

For any fixed \(L\ge1\) and \(\theta>0\), arbitrarily large integer intervals \([b,Lb]\) have \(h(u)<\theta\) everywhere. Here are the details. For any fixed \(V\) and \(\epsilon>0\), arbitrarily large \(w\) satisfy \(\log D(w)-\log D(2^Vw)<\epsilon\). Otherwise every fixed \(V\)-step block eventually loses at least \(\epsilon\). Iterating would give loss linear in the number of blocks, whereas the total dyadic loss is at most \(\log2+4\sqrt{j\log2}\) on \(j\) consecutive doublings. To obtain the desired interval, take \(A>2/\theta\), \(2^V\ge3LA\), \(\epsilon=\theta/2\) and put \(b=Aw\). For \(b\le u\le Lb\), equation (3) gives \(\log G(u)\le\log D(w)+1/A\), and \(T(u)\le2^Vw\) gives \(G(T(u))\ge D(2^Vw)\). [Uniform dyadic estimate](Erdos142PeriodicWindows.lean) · [Quiet intervals](Erdos142RecordDilation.lean)

Take \(0<\theta<\theta_0\), \(L\ge\max(2,3^{dJ})\), and a length above any desired starting point with \(h\ge\theta\). Choose a later quiet interval \([b,Lb]\), and take the last \(n\le b\) with \(h(n)\ge\theta\). Then \(h(u)<\theta\) for every \(n<u\le Ln\). Also \(h(n)\le\theta+1/n\). Indeed \(\log G(n)-\log G(n+1)\le 1/n\), since either the maximum remains available or \(G(n)=D(n)\) and \(r(n+1)\ge r(n)\). Apply this observation at \(n\), using monotonicity of \(T\) and \(G\).

Let \(z\) attain \(G(n)\). The strict fall at \(T(n)\) forces \(n\le z<T(n)\le3n\). It gives the first line of (1) because \(T(z)\ge T(n)\). Choose \(n\ge1/\theta\). The sum of the next \(dJ\) envelope losses along the iterates of \(T\) is at most \(2dJ\theta\). The last iterate \(w\) satisfies \(w\ge2^Jn\ge2(M+1)z\), so (2) and \(1-e^{-x}\le x\) give the second line of (1).

## A finite-color criterion and its adaptive form

Suppose there are finitely many real dilations \(a_i>1\) and finite nonempty sets \(B_i\subset(0,\infty)\) such that
\[
 \min_i\min_{b\in B_i}\left|\frac{r(\lfloor a_i n\rfloor)}{r(n)}-b\right|\longrightarrow0.
\]
Then \(r(2n)/r(n)\to2\). Indeed choose a compact dilation interval containing all \(a_i\), and \(\theta>0\) smaller than the separation between the ideal and nonideal ratios after accounting for the constant in (1). At the records in (1), every ratio is close enough to its ideal value \(a_i\) to exclude all the other candidates. Its persistent loss also excludes \(a_i\). Floors change the normalization by \(O(1/n)\). This proves the implication. Together with the known doubling criterion it gives \(r(n)\sim n\rho_k(n)\), where \(\rho_k\) is defined by finite periodic words. [Single-dilation theorem](Erdos142SingleDilation.lean) · [Periodic equivalent](Erdos142PeriodicWindows.lean)

The hypotheses can be weakened further. It is enough to have \(1<a<b<\infty\), \(\delta>0\) and a function \(e(n)\to0\) such that at every sufficiently large forward record \(n\) there is some integer \(u\in[an,bn]\) with either \(D(u)\ge(1-e(n))D(n)\) or \(D(u)\le(1-\delta)D(n)\). The multiplier can vary continuously. Equation (1) rules out both alternatives on its witness sequence for small fixed \(\theta\). The existence of such an escape for actual progression-free extrema remains open. The usual characterization of regular variation addresses pointwise limits for sets of dilations. [Bingham and Ostaszewski, *Sequential regular variation*](https://doi.org/10.1093/qmathj/haaa019)

## Width of a near-optimal periodic padding

Every width \(s\ge1\) gives the upper bound \(r(n)\le(n+s)\rho_k(s)\). Suppose this bound is within a factor \(1+\epsilon\) of \(r(n)\) and a later length \(v\) has \(D(v)\ge\alpha D(n)\). Applying the same periodic bound at \(v\) gives
\[
 [\alpha v-(1+\epsilon)n]s\le (1+\epsilon-\alpha)nv.
\]
At the records in (1), take \(n=z\), \(v=Mz\) and \(\alpha=1-4dJ\theta\). When \(M>1\) and \(\theta,\epsilon\) are small, the right side gives \(s/z=O_{d,J,M}(\theta+\epsilon)\). Thus any proposed equivalence using the infimum over all such widths would require short near-optimal widths on these witness records as \(\theta\) tends to zero. [Lean statement and proof](Erdos142RecordDilation.lean)
