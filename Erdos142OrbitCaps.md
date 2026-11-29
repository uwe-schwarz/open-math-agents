# Progression-free sets invariant under doubling

For odd \(q\), let \(R_k^{(2)}(q)\) be the greatest size of a set \(A\subset\mathbb Z/q\) with \(2A=A\) and no \(k\)-term modular progression of nonzero step. There is a choice of odd modulus \(q=q(N)\), depending only on \(N\), for which **every** \(k\ge3\) satisfies

\[
 q\le N,\quad R_k^{(2)}(q)\le r_k(N),\qquad
 \max\left\{\log\frac Nq,\ \log\frac{r_k(N)}{R_k^{(2)}(q)}\right\}
 \ll \frac{(\log\log N)^2}{\log\log\log N}
\]

for all sufficiently large \(N\), with absolute constants. Consequently the logarithmic density loss for this exactly invariant cyclic model differs from that for the unrestricted interval problem by at most the same error. For three-term progressions the ratio of these two logarithmic density losses tends to one, since the verified upper bound gives \(\log(N/r_3(N))\gg(\log N)^{1/9}\). This retains the unknown logarithmic exponent and any leading coefficient. A relative equivalent for the cardinality remains open. [Unrestricted upper bound](Erdos142KMResultNine.lean)

Here is the construction. Logs without subscript are natural.

## An orbit recording its index

Let \(e_1,\ldots,e_h\ge2\) be pairwise coprime, \(m=\prod_i e_i\), and

\[
 U_i=2^{e_i}-1,\qquad U=\prod_iU_i,\qquad Z=2^m-1.
\]

The \(U_i\) are pairwise coprime since \(\gcd(2^a-1,2^b-1)=2^{\gcd(a,b)}-1\). Let \(W\) be the largest divisor of \(Z\) supported on primes dividing \(U\). Then \(U\mid W\le mU\). For each prime \(l\mid U\), there is a unique \(i\) with \(l\mid U_i\); the odd-prime valuation identity gives

\[
 v_l(Z)=v_l(U_i)+v_l(m/e_i)\le v_l(U)+v_l(m).
\]

For this identity one may factor \(x^s-1\) into \((x-1)\sum_{j<s}x^j\) for \(s\) coprime to \(l\), then apply the binomial theorem to \(x^l-1\) with \(x\equiv1\pmod l\). Each such prime power step adds exactly one to the valuation.

In \(\mathbb Z/U_i\), the powers of two form a cyclic three-term-progression-free set of size \(e_i\). Its elements are the \(e_i\) distinct one-bit words. The sum of two different ones has two set bits and cannot equal a single power of two modulo \(U_i\). When \(e_i=2\) the sum of the two different words equals \(U_i\) and has residue zero, which also differs from a power of two. For \(e_i\ge3\) the sum is smaller than \(U_i\). Thus in any three-term progression of powers in \(\mathbb Z/W\) all three exponents are congruent modulo every \(e_i\), hence modulo \(m\). The power of two has order exactly \(m\) modulo \(W\) by the same projections and \(W\mid 2^m-1\).

Take any \(p\mid Z\) coprime to \(W\), and any cyclic \(k\)-cap \(S\subseteq\mathbb Z/p\). In \(\mathbb Z/p\times\mathbb Z/W\) form

\[
 A=\bigcup_{j=0}^{m-1}\,\{(2^j s,2^j):s\in S\}.
\]

The second coordinates are distinct, giving \(|A|=m|S|\). Doubling permutes the slices cyclically, including the final slice since \(p,W\mid 2^m-1\). In a modular \(k\)-progression in \(A\) all second coordinates agree by the three-term property, so all first coordinates belong to one dilate of \(S\). That progression is constant. The Chinese remainder isomorphism now gives an exactly doubling-invariant cyclic cap modulo \(pW\).

A progression-free interval set in \([0,\lfloor p/2\rfloor)\) embeds into \(\mathbb Z/p\) as a cyclic \(k\)-cap. A modular consecutive second difference of its representatives is a multiple of \(p\) with absolute value smaller than \(p\). Thus all consecutive ordinary differences coincide. Reversing a strictly decreasing progression gives an ordinary positive-step progression. In particular the set \(S\) can have size \(r_k(\lfloor p/2\rfloor)\).

## Choosing the modulus independently of the extremizer

Put \(X=\lfloor\log_2 N\rfloor\) and take the first \(h\) primes \(p_1,\ldots,p_h\), where \(h\) is minimal with \(\prod_{i\le h}(p_i-1)\ge X\). Use \(e_i=p_i\) above and put \(s=\sum_{i\le h}p_i\). The prime number theorem, applied also to \(\sum_{p\le y}\log(p-1)\sim y\), gives \(p_h\asymp\log X\) and

\[
 s\ll (\log X)^2/\log\log X .
\]

Every integer \(t\in[0,\varphi(m)]\) is the sum of at most \(s\) distinct divisor contributions \(\varphi(d)\), \(d\mid m\). The divisors are distinct; equal totient values from different divisors may both occur. To prove this, first note the unrestricted support result for every partial primorial \(M\): its divisor totients realize every subsum target in \([0,M]\). For the next prime \(l\), the new targets have the form \(u+(l-1)v\) with \(u,v\in[0,M]\), by keeping the divisors used for \(u\) and multiplying those for \(v\) by \(l\). These ranges cover \([0,lM]\) since \(l-1\le M+1\), for example by Euclid's bound on the next prime. This is the primorial case of the theory of divisor degrees of \(x^m-1\). [Thompson, *Polynomials with divisors of every degree*](https://arxiv.org/abs/1111.5401)

For the bound on the number of divisors, when \(t\le\varphi(lM)\) choose \(v=\lfloor t/(l-1)\rfloor\le\varphi(M)\) and \(u=t\bmod(l-1)\le M\). Induct for \(v\). Any representation of the remainder \(u\) uses at most \(u<l\) divisors since every totient is positive. This proves the asserted count.

For every \(d\ge1\),

\[
 \left|\log_2\Phi_d(2)-\varphi(d)\right|<3.
\]

Indeed Möbius inversion bounds the left side by \(\sum_{j\ge1}-\log_2(1-2^{-j})\). Its first term is one, and the remaining sum is at most \(1/\log 2\) by \(-\log(1-u)\le2u\) for \(u\le1/2\).

For sufficiently large \(N\), take \(t=X-6s\ge0\), choose its divisor representation, and put \(P_0=\prod_d\Phi_d(2)\) over the selected divisors. This product divides \(Z\), even if some numerical cyclotomic factors share primes. Its base-two logarithm lies in \([X-9s,X-3s]\). Remove from \(P_0\) all its prime factors dividing \(W\), with multiplicity, to obtain \(p\). The removed factor divides \(W\), by the definition of \(W\). Since \(\log_2 W\le\log_2 m+\log_2 U\le2s\),

\[
 2^{X-9s}\le P_0\le q=pW\le P_0 W\le 2^{X-s}\le N,\qquad p\ge 2^{X-11s}.
\]

The modulus is determined by arithmetic alone: for a unique choice, select the first valid divisor representation in lexicographic order, or use the recursive representation above with lexicographic ties for the small remainders. Partitioning \([0,N)\) into intervals of length \(\lfloor p/2\rfloor\) gives

\[
 r_k(N)\le \left\lceil N/\lfloor p/2\rfloor\right\rceil
                 r_k(\lfloor p/2\rfloor)
          \le 2^{O(s)} R_k^{(2)}(q).
\]

The representatives of any cyclic cap modulo \(q\le N\) form an interval cap, yielding the inequality in the other direction. All constants in the construction are independent of \(k\).

## An alternative with a small one-step loss

If exact equality \(2A=A\) is relaxed to \(|\{x\in A:2x\notin A\}|\le |A|/B\), one can take any slowly growing \(B\ge3\). Use \(W=2^B-1\) and choose an odd \(p\) coprime to \(W\) with \(pW\le N\) and \(N-pW=O(W^2)\), by taking \(p\equiv1\pmod{2W}\). Use the same \(B\) slices over an interval extremizer in the lower half of \(p\). The first \(B-1\) slices map exactly onto their successors, so at most one slice's worth of sites escape. This gives cardinality at least \(r_k(N)\exp(-O(B))\) while \(W^2=o(N)\). The loss can thus diverge arbitrarily slowly, at a correspondingly slow rate of approach to invariance. For three-term progressions the one-step escape criterion for a cardinal near-maximizer gives nearly linear growth under interval dilation. [Verified criterion](Erdos142FoldRotation.lean)

## Two fixed multipliers with polynomial cardinal loss

For every integer \(B\ge 2\), write \(T=\{2^i11^j:0\le i,j<B\}\). Positive integers of this form contain no nonconstant three-term progression. To see this, divide a putative relation \(u+w=2v\) by its common greatest divisor. At most one of \(u,v,w\) is divisible by 11. If the endpoints are odd, either all terms are one or the endpoints are \(1,11^j\), with \(j>0\) and middle term a power of two. For odd \(j\), \(11^j+1\) is divisible by 3. For even \(j\) it exceeds 2 and is congruent to 2 modulo 8. Both exclude a power of two. If the endpoints are even, the middle term is odd and exceeds 1. It equals \(11^j\), and the halved endpoints are powers of two. Exactly one of those powers is odd, so \(11^j-1\) is a power of two, contradicting divisibility by 5.

There is a prime \(W\ll B^5\) such that reduction modulo \(W\) preserves all three-term relations and distinguishes the elements of \(T\). For \(u,v,w\in T\) with a nonconstant triple of labels, consider the nonzero integer

\[
 D=22^B(u/v+w/v-2).
\]

Each quotient contributes a pair of signed exponents of absolute value less than \(B\). Hence there are at most \((2B+1)^4\) distinct such integers and every \(|D|\le4\cdot22^{2B}\). Their product, multiplied by 22, has logarithm \(O(B^5)\) in absolute value. Since \(\sum_{p\le X}\log p\gg X\), some prime \(W\ll B^5\) avoids this product. Reduction modulo \(W\) then preserves exactly the trivial relations. Taking repeated endpoint labels shows that it distinguishes labels, so in particular \(W\ge B^2\).

Take \(p\equiv1\pmod{22W}\) maximal with \(pW\le N\). Then \(q=pW=N-O(B^{10})\). For \(N\) sufficiently large relative to \(B^{10}\), take an interval extremizer of length \(\lfloor p/2\rfloor\) as the cyclic cap \(S\subseteq\mathbb Z/p\). In the Chinese remainder coordinates use the slices \(\{(ts,t):s\in S\}\) for all \(t\in T\). The second coordinate forces all labels of a modular progression of length \(k\ge3\) to agree. Its first coordinates then all belong to one dilate of \(S\) by a unit. This constructs a cyclic cap \(A\) such that

\[
 |A|=B^2r_k(\lfloor p/2\rfloor)\gg B^{-3}r_k(N),\qquad
 |\{x\in A:gx\notin A\}|\le |A|/B\quad(g=2,11).
\]

The cardinality estimate uses the partition of the length-\(N\) interval into intervals of length \(\lfloor p/2\rfloor\). For multiplication by 2, only the slices with \(i=B-1\) can lose points. For multiplication by 11, the corresponding terminal slices have \(j=B-1\).

The dependence on the tag character in this construction can be computed exactly. Let \(m=B^2\), \(e_W(x)=\exp(2\pi i x/W)\), and use Fourier transforms of the uniform probability measures of \(A\) and \(S\). For every low-modulus frequency \(\xi\) and tag frequency \(\zeta\),

\[
 \widehat{\mu_A}(\xi,\zeta)=\frac1m\sum_{t\in T}e_W(-\zeta t)\widehat{\mu_S}(t\xi).
\]

Fourier inversion in \(\zeta\) gives \(\sup_\zeta|\widehat{\mu_A}(\xi,\zeta)|\ge m^{-1}\max_t|\widehat{\mu_S}(t\xi)|\). The contribution from \(\xi=0\) to the normalized three-progression Fourier sum is \(W/m^2\), since the tags themselves have only diagonal progressions. The full squared Fourier mass is \(W/(m\alpha_S)\) for \(\alpha_S=|S|/p\). Consequently a proof that bounds the entire remaining contribution by the largest coefficient times this squared mass requires a coefficient bound at scale \(\alpha_S/m\). Fourier inversion at the tag already recovers the original single-fiber obstruction at exactly this scale.

## Bounded rounding between coprime moduli

Suppose \(Q,q\) are coprime, \(g\ge2\) is a unit modulo \(Q\), and \(A\subseteq\mathbb Z/Q\). Let \(F:A\to\mathbb Z/q\) move normalized representatives on the circle by at most \(K/q\), where \((g+1)K<q\). Suppose that all but \(\varepsilon |A|\) sites satisfy both \(gx\in A\) and \(F(gx)=gF(x)\). For \(n\ge1\), at least \((1-n\varepsilon)|A|\) sites satisfy both conditions throughout their first \(n\) iterates, by injectivity and a union bound. Along such a run the signed errors satisfy \(e(gx)=g e(x)\) as real numbers: they agree modulo one and their difference has absolute value at most \((g+1)K/q<1\). Thus the first error has size at most \(K/(q g^n)\). For representatives \(x\), this forces \(qx\bmod Q\) into a centered interval of radius \(KQ/g^n\). Multiplication by \(q\) permutes the residues modulo \(Q\), giving

\[
 (1-n\varepsilon)|A|\le 1+2KQ/g^n.
\]

In particular a bounded rounding perturbation across coprime moduli cannot transfer orbits of a set of density \(\alpha\) with escape \(1/B\) for \(B\gg\log(K/\alpha)\), whenever \(\alpha Q\) is large. This constraint applies even to one expanding generator.

## Rectangles in the colored prime model

Let the cyclic exponent group have order \(h\), let \(K\) be a colored triple cover of that group, and write \(k_0=|K|\). In the prime-field model each tag \(a\) labels a block. At every shifted tag \(a+t\in K\), the character of frequency \(g^t\) evaluated on the entire block lies within distance \(1/4\) of a fixed unit complex number. The first \(h-1\) powers of \(g\) are dissociated under the cyclotomic size hypothesis. [Colored cover](Erdos142ColoredOrbitCover.lean) · [Phase cells](Erdos142ColoredPacking.lean) · [Signed independence](Erdos142OrbitIndependence.lean)

For every pair \(a,b\), there are at least \(h/k_0\) shifts \(t\) with \(a+t,b+t\in K\). Indeed, each possible third label must be covered with the first two. Each shift covers at most \(k_0\) choices of that label. Differences between points of the two blocks therefore obey at least \(\lfloor h/k_0\rfloor-1\) simultaneous phase restrictions of radius \(1/2\) on dissociated frequencies, after discarding the one omitted power. Each restriction makes the corresponding normalized Fourier coefficient of the difference set at least \(1/2\) in absolute value. Chang's inequality bounds its counting measure by \(\exp[-(\lfloor h/k_0\rfloor-1)/8]\). The union over all tag pairs gives

\[
 \frac{|A-A|}{p}\le h^2\exp\big[-(\lfloor h/k_0\rfloor-1)/8\big].
\]

In particular, the colored construction with \(k_0=O(h^{2/3})\) has an exponentially sparse difference set in \(h^{1/3}\). If \(B\subseteq A\), then the number of ordered pairs of points of \(B\) whose difference has at most \(T\) representations in \(A-A\) is at most \(T|B-B|\). Thus \(Y=Z=A\) gives a popular-difference rectangle of relative hit probability \(1-o(1)\) in this global model. On a single block, all \(k_0\) phase constraints are common and the loss of selecting that block is only a factor \(h\) in cardinality. [Kernel-checked support and rectangle counts](Erdos142OrbitDifferences.lean)

An ambient window of cardinality \(|C|\) replaces \(p\) with \(|C|\) in the normalized difference threshold. The support argument alone controls the failure fraction by \((1+\varepsilon)|A-A|/|C|\). Thus the global estimate pays for a logarithmic contraction of order \(h^{1/3}\), while repeating the phase construction costs order \(h^{2/3}\) in the logarithm of the cardinality guarantee. On one block the potential gain has order \(h^{2/3}\) as well, and the chosen block is precisely a restricted copy of the original source.

## The cost of embedding the adjacent Hamming layer

The adjacent-layer example for the analytic sifting problem has dimension \(m\) and layer weight \(w=m/2-O(m^{2/3})\). A Freiman embedding of its entire lower layer into an actual three-term-progression-free set pays at least \((\log 2/2-o(1))m\) in logarithmic density. [Adjacent-layer computation](Erdos142CapSpread.md)

First, a map on the weight-\(w\) layer preserving all equalities of ordinary pair sums is affine on the layer. For \(i\ne j\), the increment from replacing coordinate \(j\) by \(i\) is independent of the other \(w-1\) coordinates, by the parallelogram formed from two such choices. For three distinct coordinates there exists one common choice avoiding all of them when \(w\le m-2\). The three increments then satisfy the cocycle identity, giving increments \(s_i-s_j\). Every pair of words in the layer is connected by swaps, so the map is the restriction of \(x\mapsto c+\sum s_i x_i\).

Suppose this map is injective on the layer and its image in a finite abelian group \(G\) contains only trivial three-term progressions. Let \(t=\lfloor w/2\rfloor\) and form the ternary words with exactly \(t\) zeros, \(t\) twos and \(m-2t\) ones. Any two such words \(u,v\) have equal coordinate sums. Their difference \(d=u-v\) has at most \(2t\le w\) positive coordinates and at most \(w\) negative coordinates. A positive difference requires either a two in \(u\) or a zero in \(v\).

One can write \(d=x+z-2y\) with all three binary words in the weight-\(w\) layer. Set \(y=1\) on all negative coordinates and zero on all positive ones. At \(|d_i|=2\) the two endpoint bits are forced. At \(|d_i|=1\) exactly one endpoint bit is one. There are an even number of these coordinates since \(\sum_i d_i=0\), so split them equally between the endpoints. At \(d_i=0\) choose enough common ones in \(x,y,z\) to give \(y\) weight \(w\). This is possible since the negative count is at most \(w\) and \(w\le m-\#\{i:d_i>0\}\). The endpoint weights coincide and their sum equals twice the middle weight. Thus if \(\sum s_i u_i=\sum s_i v_i\), the layer images satisfy a midpoint equality, whence \(x=y=z\) by the cap property and injectivity. This forces \(u=v\). It follows that

\[
 |G|\ge\binom{m}{t}\binom{m-t}{t}
       =2^{(3/2-o(1))m}.
\]

The layer contains at most \(2^m\) points. Its ambient logarithmic density loss after any such embedding is therefore linear in \(m\). The Boolean analytic example has logarithmic loss of order \(m^{1/3}\) before imposing the actual midpoint exclusion.

## Correlated rotations of a popular-difference rectangle

Let \(H\) have order \(h\) in \(\mathbb F_p^*\). Suppose the prime guard construction uses a set \(K\subseteq H\) of \(d\) active sensors with arc radius \(\rho\). Write \(B\) for the selected progression-free source slice and \(A=\bigcup_{g\in H}gB\). Suppose \(|B|/p\ge e^{-D_0}(c\rho)^d\), and that every simultaneous box of radius \(2\rho\) on \(s\le 2d\) distinct sensors has at most \(p(C\rho)^s\) points, for absolute constants \(0<c\le1\le C\). Such an upper count follows by averaging translates of a sufficiently fine product grid when the orbit phases form a sufficiently fine simultaneous net. A difference of two points of \(B\) lies in the radius-\(2\rho\) box centered at zero on its \(d\) active sensors.

Let \(r_A(u)=|\{(x,y)\in A^2:x-y=u\}|\). For \(0<\varepsilon<1\), put

\[
 \tau=\frac{\varepsilon |B|^2}{p(C\rho)^d},
 \qquad L=\{u:r_A(u)\ge\tau\}.
\]

For independent uniform \(y,z\in B\), one has \(\Pr(y-z\in L)\ge1-\varepsilon\). Indeed the number of pairs failing the test is at most \(\tau|B-B|\). The same probability holds after rotating both endpoints by any common \(g\in H\). Summing \(r_A\) gives \(|L|/p\le h^2(C\rho)^d/\varepsilon\).

Now take endpoint rotations \(g,k\in H\) separately. Let \(s=|g^{-1}K\cap k^{-1}K|\). For fixed \(u\), the pair equation \(gy-kz=u\) requires \(gy\) to lie in the two translated active boxes belonging to \(gB\) and \(u+kB\). Their \(2d-s\) distinct sensors give at most \(p(C\rho)^{2d-s}\) choices. Thus

\[
 \Pr(gy-kz\in L)
 \le \varepsilon^{-1}h^2\exp(2D_0+O(d))\rho^{d-s}.
\]

For independent uniform rotations the mean of \(s\) is \(d^2/h\), so the probability of \(s>d/2\) is at most \(2d/h\). In particular, if \(d\asymp\sqrt h\), \(\rho\asymp1/h\), and \(D_0=o(d\log h)\), the aligned test can have success tending to one while independent rotations have success tending to zero. This uses a superlevel set of the actual difference multiplicity of the progression-free \(A\). The slice \(B\) can come from an unrestricted interval extremizer. The comparison concerns the ordinary pair distribution, prior to any extra normalization by the cell's own difference distribution. [Finite difference count](Erdos142OrbitDifferences.lean) · [Cyclic cell volumes](Erdos142SensorCells.lean)

There is an exact finite example with arbitrarily large rectangles. Take odd \(h\ge3\), an integer three-free set \(B_0\), and two independent formal registers \(v_1,v_2\) over the cyclotomic field of the complex \(h\)-th roots \(H\). The set \(A=\bigcup_{i=1,2;\,g\in H}g(v_i+B_0)\) is three-free. A mixed register leaves a nonzero coefficient of one register. Within one register, vanishing of its coefficient requires \(g_1+g_3=2g_2\), forcing all three roots to coincide by strict convexity of the unit disk. The remaining equality is an integer progression in \(B_0\).

Put \(Y=Z=v_1+B_0\) and \(L=\{u:r_A(u)\ge2\}\). Every aligned difference belongs to \(L\), since each register supplies a representation. For unequal rotations \(g,k\), the coefficient of \(v_1\) in \(g(v_1+y)-k(v_1+z)\) determines the ordered pair \((g,k)\). A nonzero oriented chord vector of the unit circle admits at most two ordered endpoint pairs, the second obtained by negating and exchanging the first pair's endpoints. Odd \(h\) excludes that second pair. The constant term then determines \(y,z\) because \(k/g\) is a nonrational root of unity. Hence all mismatched differences have exactly one representation. Reducing at sufficiently large primes \(p\equiv1\pmod h\) preserves the finitely many nonzero algebraic coefficients. Choosing \(v_1,v_2\in\mathbb F_p\) away from the remaining finitely many proper affine lines preserves the APs and difference equalities. The resulting prime-field cap has aligned success one and independent success exactly \(1/h\).

## Entropy cost of a common difference sensor

Suppose every difference in \(A-A\) has at least one of \(h\) cyclic sensor coordinates within \(L\) residues of zero. For the phase palette \(\{1,e^{2\pi i/3}\}\), multiplication of each sensor by 3 sends all three difference phases to 1. The \(h\) coordinates have equal one-coordinate distributions for uniform \(x\in A\) whenever their multiplications are injective and give the same image of \(A\).

Divide the cyclic coordinate into \(b=\lfloor p/L\rfloor+1\) consecutive bins, allowing an incomplete last bin. Two points within one bin width differ by one of six cyclic bin permutations, including the wrap. Thus the bin probabilities \(P_j\) obey \(6h\sum_jP_j^2\ge1\). Suppose \(d\) of these sensors admit a uniform joint integer net with error \(e\), meaning that one common input approximates any prescribed target vector within \(e\) residues on every sensor. Each full word cell then has size at most \(p((L+2e)/p)^d\).

If \(n\ge1\), \(6h\le n^4\), \(4\exp(2)n^4\le b\), and \(d b(L+2e)\le(d+1)p\), the finite result is

\[
 \frac{d\log n}{4n^2}\le\log(p/|A|)+1.
\]

The proof splits high-probability bins at \(1/(4n^4)\) and \(1/n^3\). Meeting the collision lower bound requires total mass at least \(1/(2n^2)\) in the top bins, or at least \(1/(4n)\) above the lower threshold. Testing each heavy set on all \(d\) coordinates against product-uniform bin vectors gives the inequality. Thus a single-sensor difference witness of width \(c/h\) costs \(\Omega(\sqrt h\log h)\) in logarithmic density when \(c\) is sufficiently small and \(d\asymp h\). The proof applies to the probability law of the actual finite set. [Cyclic theorem](Erdos142SensorCells.lean) · [Finite counting and entropy inequality](Erdos142SensorEntropy.lean)
