# Selecting a periodic cutoff for Erdős 142

Fix \(k\ge3\). Let \(r_k(n)\) be the unrestricted interval maximum and let \(\rho_k(D)\) be the maximum density of a periodic word avoiding \(k\)-term progressions of positive step at most \(D\). One can compute \(\rho_k(D)\) as the maximum mean weight of a cycle in the finite directed graph of admissible histories of length \((k-1)D\). The weight of an edge is its appended bit.

For \(x\ge0\) put
\[
 U_k(x)=\inf_{D\ge0}(x+D)\rho_k(D).
\]
At positive integer \(n\), choose a minimizing width \(D_k(n)\) from \(0,\ldots,9n\). Any choices in ties give
\[
 r_k(n)\sim n\rho_k(n)
 \quad\Longleftrightarrow\quad
 \frac{D_k(n)}n\longrightarrow0.
\]
The width on the right depends only on periodic words. The convergence of those widths is open. [Lean criterion](Erdos142PaddingEnvelope.lean) · [Bridge to the original maximum](upstream/Erdos142GeneralBridge.lean)

## Finite bounds

Repeat an ordinary cap of length \(n\) after \(D\) empty sites. This gives \(r_k(n)\le(n+D)\rho_k(D)\) for every \(D\). In the opposite direction, a length-\(n\) window in a word with cutoff \(D=\lfloor(n-1)/(k-1)\rfloor\) is an ordinary cap. Averaging its translates gives \(n\rho_k(D)\le r_k(n)\). Consequently
\[
 r_k(n)\le U_k(n)\le\frac{k}{k-1}r_k(n).
\]
For \(D\ge9n\), the ternary lift twice gives \(r_k(D)\ge4r_k(n)\), while padding at length \(D\) gives \(2D\rho_k(D)\ge r_k(D)\). This puts every such line at least as high as the trial line at cutoff \(n\), proving the finite search horizon.

There is also an approximation using integer word counts. Write \(a_{k,D}(L)\) for the maximum number of occupied sites in a length-\(L\) word avoiding steps through \(D\). Then
\[
 L U_k(n)\le
 \min_{0\le D\le9n}(n+D)a_{k,D}(L)
 \le(L+9n)U_k(n).
\]
This follows from \(L\rho_k(D)\le a_{k,D}(L)\le(L+D)\rho_k(D)\), evaluated at the appropriate minimizing width for each comparison. [Finite word estimate](Erdos142PaddingEnvelope.lean)

## Exact rational evaluation

Set \(M=(k-1)D\) and let \(C\) count the progression-free subsets of \([0,M)\). In this window every progression has step at most \(D\). If an admissible cyclic word has period \(p>C\), two positions have identical length-\(M\) histories. Cutting at both positions produces two shorter admissible cyclic words. Their densities average to the original density with weights equal to their lengths. Repeated splitting proves that some optimum has period at most \(C\).

Put \(L=DC^2+1\) and \(T=a_{k,D}(L)\). Then
\[
 \rho_k(D)=\max_{1\le q\le C}\frac{\lfloor qT/L\rfloor}{q}.
\]
Indeed, write the optimum as \(a/p\) with \(a\le p\le C\). The window and padding estimates give \(aL\le Tp\le a(L+D)\). Any candidate strictly above \(a/p\) exceeds it by at least \(1/(pq)\), which would imply \(L\le aqD\le C^2D\). At \(q=p\), the first estimate gives equality. The smallest minimizing width in the criterion can therefore be obtained by comparing finitely many rational numbers. [Finite-period bound and reconstruction](Erdos142FiniteCycles.lean) · [Rational width criterion](Erdos142PaddingEnvelope.lean)

The rational evaluation uses a dynamic program. Enumerate histories from left to right, discarding an occupied extension as soon as it ends a forbidden progression. Every surviving prefix of length at most \(M\) extends by zeros to a distinct length-\(M\) history among prefixes of the same length. Thus there are at most \(C\) states at each length. A table entry records how many further sites can be occupied over a specified number of steps, starting from its history. Its two candidate entries in the preceding row correspond to appending a zero or an admissible one. This gives \(L\) updates of \(C\) entries, with two lookups per entry, after construction of the histories. The implementation scans a finite table for each lookup. Its operation count is polynomial in \(C,D,k\). [Recurrence, prefix bound and verified evaluator](Erdos142WindowDP.lean)

The recurrence also admits shorter certificates. If every history gains exactly \(c\) occupied sites between rows \(a\) and \(a+h\), the same gain persists after any number of further steps, so \(\rho_k(D)=c/h\). One-sided row comparisons give the corresponding upper or lower bound. [Row certificates](Erdos142WindowDP.lean)

## Why the minimizing widths matter

The infimum of the affine bounds is concave. Supporting widths are nondecreasing with the argument. Writing \(D=D_k(n)\), \(E=D_k(2n)\), comparison of the same lines at the two arguments gives
\[
 \frac{D}{2(n+D)}
 \le 1-\frac{U_k(2n)}{2U_k(n)}
 \le \frac{E}{2(n+E)}.
\]
More generally, if \(D\) minimizes at any positive integer \(m\), then
\[
 n\rho_k(n)\le r_k(n)\le U_k(n)
 \le \left(1+\frac Dn\right)\left(1+\frac nm\right)n\rho_k(n).
\]
For the last bound compare \(U_k(n)\) with its width-\(D\) line and \(U_k(m)\) with its width-\(n\) line. When \(D_k(t)=o(t)\), use \(m=Cn\) for arbitrarily large fixed \(C\).

Conversely, the canonical equivalent forces normalized doubling of \(r_k\), hence \(\rho_k(2^j n)/\rho_k(n)\to1\) for every fixed \(j\). Use the trial width \(\lfloor n/2^j\rfloor\), then let \(j\) increase, to obtain \(U_k(n)\sim n\rho_k(n)\). Its normalized doubling tends to one. The left side of the supporting-width inequality and \(D\le9n\) now give \(D_k(n)=o(n)\). [Line comparisons and both implications](Erdos142PaddingEnvelope.lean)

Concavity gives a further necessary condition for \(U_k(n)\sim r_k(n)\), even if the canonical formula fails. For prime \(3\le p\le k\), the prime residue construction gives \(r_k(pn)\ge(p-1)r_k(n)\). The chord from \(n\) to \(pn\) therefore puts
\[
 (p-1)U_k(2n)\ge(2p-3)r_k(n).
\]
In particular, if \(U_3\) is asymptotically sharp then \(\liminf r_3(2n)/r_3(n)\ge3/2\). [Prime chord inequality](Erdos142PaddingEnvelope.lean)

The same criterion permits a different backward interval of cutoffs at each \(D\). It is enough, and necessary, that for every \(\epsilon>0\) and all sufficiently large \(D\), some \(0\le E<D\) satisfies
\[
 D\bigl(\rho_k(E)-\rho_k(D)\bigr)
 \le \epsilon(D-E)\rho_k(D).
\]
To see the force of this test, take \(D\) supporting at \(n\). Comparison with the line at \(E\) gives \((D-E)\rho_k(D)\le(n+E)(\rho_k(E)-\rho_k(D))\). Thus a successful test implies \(D\le\epsilon(n+E)\le10\epsilon n\). Conversely, if the canonical formula holds, the dyadic periodic density ratios tend to one and \(E=\lfloor D/2\rfloor\) works. [Backward cutoff criterion](Erdos142PaddingEnvelope.lean)

## A cutoff selected from length-\(n\) words alone

Write \(a_D(n)=a_{k,D}(n)\). Use zero and the powers of two up through \(2^{1+\lfloor\log_2(9n+1)\rfloor}\) as trial widths. Define
\[
 J_k(n)=\frac1n\min_D(n+D)a_D(n)
\]
and let \(b_k(n)\) be the first minimizing width. Only integer word counts at the single length \(n\) enter the comparison. For \(1\le m\le n\),
\[
 J_k(n)\ge r_k(n)+r_k(m)-\frac mn r_k(n).
\]
Indeed \((m+D)a_D(n)\ge nr_k(m)\) by padding the shorter cap and averaging windows. The remaining \((n-m)a_D(n)\) is at least \((n-m)r_k(n)\). At \(n=2m\) this detects half the additive loss \(2r_k(m)-r_k(2m)\). For example the evaluator gives \(J_3(9)=20/3\), with first minimizing width one.

Three conditions are equivalent at each fixed \(k\ge3\).

1. \(r_k(n)\sim n\rho_k(n)\).
2. \(J_k(n)\sim r_k(n)\).
3. \(b_k(n)/n\to0\).

For the forward comparisons let \(D\) support the periodic envelope at \(n\). A trial width between \(D\) and \(2D\) gives \(J_k(n)\le(1+2D/n)^2 U_k(n)\). Also \(J_k(n)\ge (1+b_k(n)/n)r_k(n)\). For the converse from sharpness, the two-length inequality forces normalized doubling to tend to one. For the converse from a sublinear minimizing width, minimality at \(m\) gives \(\rho_k(b_k(m))\le (1+2D/m)^2\rho_k(D)\) whenever \(D\le9m\). Take \(m=cD\) with \(c\) a large fixed integer. The width \(b_k(m)\) supplies the earlier cutoff in the backward criterion above.

In fact the same equivalence holds for the existence of **any** sublinear cutoff \(d(n)\) with \(a_{d(n)}(n)\sim r_k(n)\). Rounding \(d(n)\) up to a trial power of two can only decrease the word maximum. These statements leave the limit of \(b_k(n)/n\) unresolved. The direct minimum evaluates every candidate width, including large ones. [Finite estimates and equivalences](Erdos142FiniteWindowEnvelope.lean) · [Statements for the original interval maximum](upstream/Erdos142GeneralBridge.lean)

There is unconditional control averaged over multiplicative scales. For any \(M\ge1\), choose any \(N_j\in[2^{j+2t}M,2^{j+2t+1}M]\) for \(0\le j<q\). Then
\[
 \sum_{j<q}\log\frac{J_k(N_j)}{r_k(N_j)}
 \le \frac{4q}{2^{2t}}+\frac{2q}{2^t}
 +(3t+1)\bigl(\log 2+4\sqrt{(3t+1+q)\log 2}\bigr).
\]
The estimate applies even if each length is chosen to maximize the relative error in its band. Taking \(t=\lceil\log_2(q+1)\rceil\) makes the mean \(O(\log(2q)/\sqrt q)\), uniformly in \(M\). Consequently a positive error at isolated lengths remains compatible with this bound. [Uniform finite-window budget](Erdos142FiniteWindowEnvelope.lean)

## A periodic word beyond ordinary padding

For \(k=3,D=12\), the period of length 177 whose occupation mask in hexadecimal is

\[
 \mathtt{9940c6823440530b18063432808b1058c0a6410b1a1}
\]

has 56 occupied sites and avoids every step from 1 to 12, including across its seam. Bit zero is residue zero. Lean checked all starts and all twelve steps. [Word and kernel certificate](Erdos142Period177.lean)

The published small interval maxima give \(13r_3(m)\le4(m+12)\) for \(0\le m<62\) and \(13r_3(62)=247\le4\cdot62\). Splitting any longer interval into blocks of 62 and a remainder proves the same inequality for every \(m\). Equality at \(m=14\) yields
\[
 \sup_{m\ge1}\frac{r_3(m)}{m+12}=\frac4{13}
 \quad\text{whereas}\quad
 \rho_3(12)\ge\frac{56}{177}=\frac{182}{177}\frac4{13}.
\]
The periodic construction improves on every repetition of one unrestricted word with twelve zeros between copies. The table-based upper estimate uses the published finite maxima. [Gasarch, Glenn and Kruskal, Table 1](https://www.cs.umd.edu/~gasarch/papers/3apI.pdf#page=33)

This distinction can survive optimization over all cutoffs. Put \(\sigma(d)=\sup_{m\ge1}r_3(m)/(m+d)\). The same table gives \(27r_3(m)\le8(m+13)\) for \(0\le m<70\), and \(27r_3(70)=540\le8\cdot70\). Partitioning into blocks of 70 gives \(\sigma(13)=8/27\), with equality at \(m=14,41\). Those two values also give \((16+d)\sigma(d)\ge232/27\) for every \(d\ge0\), by using \(m=14\) for \(d\le13\) and \(m=41\) for \(d\ge13\). Hence
\[
 \inf_{d\ge0}(16+d)\sigma(d)=\frac{232}{27},
 \qquad U_3(16)\ge\frac{168}{19}.
\]
The latter bound uses six explicit cyclic words for \(D\le14\). For \(D\ge15\), the 16 ternary digit sums in \([0,41)\) give \(\rho_3(D)\ge16/(41+D)\). Thus replacing the periodic densities by the best padded unrestricted densities changes the optimized value by a factor of at least \(567/551\) at this length. [Cyclic words and envelope bound](Erdos142Period177.lean) · [Finite interval maxima](https://www.cs.umd.edu/~gasarch/papers/3apI.pdf#page=33)
