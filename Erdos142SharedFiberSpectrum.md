# A common spectrum for residue classes at a flat range of lengths

Write \(r(n)=r_3(n)\). Let \(M\ge3\) be odd, \(H\ge100\), and let
\(A\subset[0,MH)\) contain no nonconstant three-term progression. Give
each residue class its own set of high digits,
\[
 F_i=\{b\in[0,H):i+Mb\in A\},\qquad
 \alpha=|A|/(MH)>0,\qquad 0\le i<M.
\]
Fix positive integers \(Q,w\), a prime \(3H\le p\le6H\), and
\(0<\delta\le10^{-7}\). Assume
\[
 Qw\le\delta H,\qquad r(w)/w\le(1+\delta)\alpha.                 \tag{1}
\]
Regard \(f_i=1_{F_i}\) as a function on \(\mathbb Z/p\), with normalized
Fourier transform
\(\widehat f(\lambda)=p^{-1}\sum_x f(x)e^{-2\pi i\lambda x/p}\).
Call row \(i\) good when \(|F_i|\ge(1-10^{-5})\alpha H\). Let
\(\|x\|_{\mathbb T}\) be the distance to the nearest integer.

For **each** good anchor \(i\), the list
\[
 \Lambda_i=\{\lambda:\ |\widehat f_i(\lambda)|\ge10^{-6}\alpha^2,\
                  w\|Q\lambda/p\|_{\mathbb T}>10^{-7}\alpha\}
\]
has at most \(2\cdot10^{12}\alpha^{-3}\) frequencies. For every \(j\ne i\)
such that \(j\) and \(s=(i+j)/2\bmod M\) are good, some
\(\lambda\in\Lambda_i\) satisfies
\[
 |\widehat f_j(\lambda)|\ge10^{-6}\alpha^2,\qquad
 |\widehat f_s(-2\lambda)|\ge10^{-6}\alpha^2.                  \tag{2}
\]
Each anchor has at most \(1+6\cdot10^5\delta M\) exceptional partners.
The same list works for its other partners. The exclusion involving \(Q\)
prevents the low-frequency Fourier transform of the common row interval
from accounting for the conclusion.

## The signed estimate

Let \(K\) denote the probability measure on the residues \(Qv\) for
\(0\le v<w\), let \(K*f(x)=w^{-1}\sum_{v<w} f(x-Qv)\), and write
\(\kappa(\lambda)=w^{-1}\sum_{v<w}e^{-2\pi i Qv\lambda/p}\).
Set \(b=(i+j-2s)/M\in\{-1,0,1\}\), choosing row representatives in
\([0,M)\). Define
\[
 U_\lambda=e^{-2\pi i\lambda b/p}
       \widehat f_i(\lambda)\widehat f_j(\lambda)\widehat f_s(-2\lambda).
\]
If \(W\) is the set of frequencies in \(\Lambda_i\) satisfying (2), then
\[
 \Re\sum_{\lambda\in W}
       \bigl(\kappa(\lambda)^2\kappa(-2\lambda)-1\bigr)U_\lambda
       \ge10^{-4}\alpha^3.                                      \tag{3}
\]

For the proof, partition \([0,H)\) into consecutive pieces of length
\(w\), the last possibly shorter. Every \(F_i\) is progression-free, so
\(|F_i|\le\lceil H/w\rceil r(w)\le(1+3\delta)\alpha H\).
Comparison with the mean row size \(\alpha H\) shows that the number
of bad rows is at most \(3\cdot10^5\delta M\). For fixed \(i\), the map
\(j\mapsto(i+j)/2\bmod M\) permutes the rows. Parseval gives
\(\sum_\lambda|\widehat f_i(\lambda)|^2=|F_i|/p\le2\alpha\),
which proves the list-size estimate.

Put \(g_i=K*f_i\) and \(I=[0,H)\). For every \(x\), the progression
\(x-Q[0,w)\) meets \(I\) on at most one unwrapped segment, since its
ordinary span is less than \(H\) and the complementary arc has length
at least \(2H\). Its intersection with \(F_i\) has cardinality at most
\(r(w)\), by taking its indices. Thus \(0\le g_i\le(1+\delta)\alpha\).
Its support is contained in \([0,H+Qw)\), and its normalized mass is
\(|F_i|/p\). For a good row,
\[
 \|g_i-\alpha1_I\|_1\le(10^{-5}+5\delta)\alpha H/p.
\]
Indeed the positive excess has integral at most
\(\delta\alpha H/p+(1+\delta)\alpha Qw/p\). Twice this excess plus the
mass shortage in the row bounds the absolute error.

For each \(x,y\in[\lceil H/3\rceil,\lfloor H/2\rfloor]\), the integer
\(z=2y-x-b\) lies in \(I\). This supplies at least \(H^2/49\) model
triples. Replacing \(\alpha1_I\) by the three smoothed rows successively
changes the normalized count by at most
\(3(10^{-5}+5\delta)(1+\delta)^2\alpha^3H/p\). Every one-coordinate
marginal in the normalized two-variable average is uniform. The resulting
count therefore exceeds \(5\cdot10^{-4}\alpha^3\).

The unsmoothed count is zero. A congruence
\(x+z-2y=-b\bmod p\) with all three coordinates in \(I\) lifts to the
same integer equality. This makes the three sites in the original rows
an ordinary progression, and \(i\ne j\) distinguishes its endpoints.
Fourier inversion gives the difference of the two counts as the left
side of (3) summed over all frequencies.

By Cauchy–Schwarz and Parseval, \(\sum_\lambda |U_\lambda|\le
2\alpha^2\). For \(w\|Q\lambda/p\|_{\mathbb T}\le10^{-7}\alpha\),
\[
 |1-\kappa(\lambda)^2\kappa(-2\lambda)|
       \le 8\pi w\|Q\lambda/p\|_{\mathbb T}.
\]
These frequencies cost less than \(6\cdot10^{-6}\alpha^3\). On the
frequencies where any one of the three Fourier coefficients is below
\(10^{-6}\alpha^2\), use Parseval on the other two and bound the
multiplier difference by two. The three exceptional sets together cost
at most \(12\cdot10^{-6}\alpha^3\), proving (3).

## Range of rational approximations excluded

For any \(q\mid Q\) and any frequency in the list, centered integer
residue distance satisfies
\[
 |q\lambda|_p>10^{-7}q\alpha p/(Qw).
\]
This follows from \(|Q\lambda|_p\le(Q/q)|q\lambda|_p\). For example,
let \(R=H/w\) grow, and take \(Q=\operatorname{lcm}(1,\ldots,t)\)
with \(t=\lfloor(\log_2 R)/8\rfloor\). Then \(Q\le\sqrt R\). One
elementary bound is \(\operatorname{lcm}(1,\ldots,t)\le2^{4t}\):
on doubling an integer \(n\), each prime power first entering the least
common multiple contributes a factor dividing \(\binom{2n}{n}\), by
the valuation formula. Iterate over powers of two and round \(t\) up.
Thus every \(q\le t\) has
\[
 |q\lambda|_p>10^{-7}q\alpha (p/H)\sqrt R.
\]

If a sequence of near-maximal sets has a preceding dyadic window of
length \(W\gg\log(1/\alpha)\) with \(W/\log(1/\alpha)\to\infty\) and
cumulative relative density change tending to zero, one can take \(M\)
and \(H/w\) both exponential in a fixed small multiple of \(W\). Rounding
the row length changes \(MH\) from the original length by less than \(M\).
The interval partition inequality compares \(r(w)/w\) with the density
at the lower end of the flat window, with relative error tending to zero
when the lower endpoint is \(o(w)\). Condition (1) then holds with
\(\delta\to0\). In this regime (2) holds at all but \(o(M)\) partners of
every good anchor. The denominators excluded extend beyond any fixed
multiple of \(\log(1/\alpha)\), and the residue-distance bound exceeds
every fixed power of \(1/\alpha\).

This constraint follows from the earlier flat range itself. It also
holds if the next doubling is smooth. Deriving a contradiction at a
subsequent doubling loss would require controlling the phases or comparing
the compatible row systems at the two lengths.

## Pointwise containment in a common space of characters

There is also a pointwise description, with the same frequencies for all
partner rows of an anchor. Choose \(0<\tau\le1\). In the definition of
\(\Lambda_i\), lower the coefficient threshold from \(10^{-6}\alpha^2\)
to \(10^{-6}\sqrt\tau\,\alpha^2\), obtaining \(\Lambda_i^\tau\). This
list has at most \(2\cdot10^{12}\tau^{-1}\alpha^{-3}\) members. Fix a
good anchor \(i\). For each \(j\ne i\) with good midpoint row \(s\),
there is a real function \(P_j\) in the span of these characters such
that
\[
 \begin{split}
 &|P_j(z)|\le2\alpha\quad(z\in\mathbb Z/p),\\
 &|\{z\in F_j:P_j(z)<\alpha^2/100\}|\le \tau\alpha H,\\
 &\left|\frac1H\sum_{z\in I}P_j(z)\right|
       \le 10^7 Qw/H.
 \end{split}                                                     \tag{4}
\]
Here the pointwise containment allows row \(j\) itself to have any size.

For fixed \(z\) the pair count is
\[
 C(z)=p^{-1}\sum_y f_i(2y-z-b) f_s(y).
\]
It vanishes on \(F_j\), since otherwise the rows would give a three-term
progression in \(A\). Replacing the two factors by \(g_i,g_s\) gives
\(C_K(z)\). For \(z\in I\) the interval model for this count is at
least \(\alpha^2 H/(10p)\). Indeed at least \(H/10\) choices of
\(x\in[\lceil H/4\rceil,\lfloor H/2\rfloor]\) have the parity of
\(z+b\), and \(y=(x+z+b)/2\) belongs to \(I\). The pointwise error
on replacing the model by the smoothed rows is at most
\((2+\delta)(10^{-5}+5\delta)\alpha^2 H/p\), by the two normalized
\(L^1\) estimates and invertibility of 2. Thus \(C_K(z)>\alpha^2/65\)
on \(I\).

The Fourier expansion of \(C_K(z)-C(z)\) is
\[
 \sum_{\lambda}
   (\kappa(\lambda)\kappa(-2\lambda)-1)
   \widehat f_i(\lambda)\widehat f_s(-2\lambda)
   e^{-2\pi i\lambda(z+b)/p}.
\]
Define \(P_j\) by restricting this sum to \(\Lambda_i^\tau\). It is real
by conjugate symmetry. The sum of the absolute coefficients is at most
\(2\sqrt{|F_i||F_s|}/p\le2\alpha\). The slow modes omitted cost at
most \(6\pi\cdot10^{-7}\alpha^2\) pointwise. The other omitted modes
have squared \(L^2\) norm at most \(4\cdot10^{-12}\tau\alpha^5\),
by Parseval and the cutoff on \(\widehat f_i\). They therefore cost
more than \(0.005\alpha^2\) on at most
\(1.6\cdot10^{-7}\tau\alpha p\le\tau\alpha H\) sites. This proves
the first two bounds in (4).

On the retained frequencies \(|\lambda|_p>10^{-7}\alpha p/(Qw)\).
The mean of each character over \(I\) has absolute value at most
\(p/(2H|\lambda|_p)\) by the geometric sum. The coefficient bound
gives the last assertion of (4).

In particular, if \(Qw/H\le10^{-10}\alpha^2\), the halfspace
\(\{z:P_j(z)\ge\alpha^2/100\}\) omits at least \(\alpha H/300\)
ambient sites in \(I\). If its missing fraction is \(e\), its mean is
at least \((1-e)\alpha^2/100-2e\alpha\). Apply the last bound in (4).
The common real feature map consists of the real and imaginary parts of
the characters in the anchor's list.

The simultaneous family of these row masks has a small description in
the preceding-window regime above. In rows without the pointwise guarantee
use all of \(I\). Across the entire interval, the resulting mask excludes
\(\gg\alpha MH\) ambient sites when \(\delta\) is small, and loses at
most \(\tau\alpha MH\) sites of \(A\). If the list bound is \(d\), the
choice of its residues uses \(O(d\log p)\) bits. The number of possible
halfspace traces on \(H\) fixed points in real dimension \(2d\) is at
most \((H+1)^{2d+1}\), by the hyperplane arrangement bound, or by
Sauer's lemma for the class of halfspaces. Hence the entire collection
has log cardinality \(O((M+1)(d+1)\log(p+1))\). With
\(M=\exp(o(\log N))\), \(1/\alpha=\exp(o(\log N))\), and \(\tau\)
tending to zero sufficiently slowly, this is \(o(r(N))\) for near-maxima.
This proves one simultaneous exclusion. The argument supplies no lower
bound on how many *additional* sites are excluded by a second anchor.

## How many ambient sites the row masks can exclude

The same construction can locate sites with many representations. Set
\(\theta=10^{-4}\). For good \(i,s\) with \(i\ne s\), put
\(j=2s-i\bmod M\), with the carry \(b\) as above. A high digit \(z\in I\)
is *popular* for this ordered pair when
\[
 n_{s,i}(z)=|\{(x,y)\in F_i\times F_s:2y-x-b=z\}|
                 \ge\theta\alpha^2 H.
\]
The count is unchanged if taken modulo \(p\). Use the slightly larger
list \(\Lambda_i^{\tau/10000}\) and write
\[
 L_b(z)=\alpha^2p^{-1}|\{y\in I:2y-z-b\in I\bmod p\}|.
\]
Outside at most \(\tau\alpha H\) sites in \(I\), the sign test
\[
 P_j(z)\ge L_b(z)-\theta\alpha^2H/(2p)                         \tag{5}
\]
retains all members of \(F_j\) and excludes all popular sites for
\((s,i)\). Indeed the error between \(P_j(z)\) and \(L_b(z)-n_{s,i}(z)/p\)
is bounded by
\[
 (2+\delta)(10^{-5}+5\delta)\alpha^2H/p
          +6\pi\,10^{-7}\alpha^2+10^{-6}\alpha^2
          <\theta\alpha^2 H/(2p).
\]
The exceptional set arises from the last term by the squared-error
bound for the enlarged list. One can append the three fixed coordinates
\(L_b(z)\), \(b=-1,0,1\), to the common feature map.

In every ordered pair of good rows the number of popular sites in \(I\)
is \(\gg \alpha^{3/4}H\). For some single good anchor it is
\(\gg\alpha^{2/3}H\) in each of \(\gg M\) of its partner rows, when
\(M\) is sufficiently large and \(\delta=o(1)\). All constants here
are independent of \(\alpha,H,M\).

To see this, restrict each good row to the central interval
\([2H/5,3H/5]\). Its restriction has at least \(\alpha H/6\) sites
for large \(H\). The two complementary intervals are covered by
length-\(w\) intervals of total length at most \(4H/5+2w+2\), and
(1) bounds their occupancy. Write \(a=\alpha H\). For any two central
row subsets \(X,Y\), denote by \(T_{XY}\) the set of ordinary values
\(2x-y\) with at least \(\theta a^2/H\) representations in \(X\times Y\).
All these values lie inside \(I\) with room for either carry.
At most \(\theta a^2\le0.004|X||Y|\) pairs miss \(T_{XY}\).

At least \(0.96|X|\) members \(x\in X\) have at least \(0.9|Y|\)
neighbors passing this test. Let \(X'\) be these members. For any
\(x,z\in X'\), every common neighbor \(y\) gives a different
representation of \(2(x-z)\) in \(T_{XY}-T_{XY}\). It follows that
\(|X'-X'|\ll |T_{XY}|^2/a\). On the other hand
\(|X'+X'|\gg H\), since \(X'\) has size at least a fixed fraction of
\(r(H)\). This last implication follows from
\(|X'|\le2r(32|X'+X'|)\) and \(2^j r(m)\le r(3^jm)\).
Plünnecke's inequality with summand \(-X'\) gives
\(|X'+X'||X'|\le |X'-X'|^2\). Together these bounds give
\(|T_{XY}|\gg a^{3/4}H^{1/4}\).
[Sumset compression](Erdos142SumsetModel.lean)

For the improvement with three rows, take distinct row subsets \(X,Y,Z\).
Retain the members \(x,z\in X'\subseteq X\) each having at least
\(0.9|Y|\) neighbors in the \(XY\) test and at least \(0.9|Z|\)
neighbors in the \(XZ\) test. At least \(0.92|X|\) survive. For
each \(x,z\in X'\), at least \(0.8|Y||Z|\) choices of \(y\in Y,w\in Z\)
pass all three tests used in
\[
 2(2x-y)+(2y-w)-(2z-w)=2(2x-z).
\]
For fixed \(x,z\), the first two values determine \(y,w\). The number
of representations of each value on the right, with the three inputs
in \(T_{XY},T_{YZ},T_{XZ}\), is therefore \(\gg a^2\).
Endpoint compression gives \(|2\cdot X'-X'|\gg H\), by the same
triadic comparison applied to \(|X'|\le2r(32|2\cdot X'-X'|)\).
Consequently
\[
 |T_{XY}|\,|T_{YZ}|\,|T_{XZ}|\gg a^2H.
\]
In every such triple one directed pair thus has \(\gg\alpha^{2/3}H\)
popular values. Each directed pair belongs to at most \(3M\) ordered
triangles, so \(\gg M^2\) directed pairs are this large. One endpoint
label \(i\) occurs in \(\gg M\) of them, and their target labels
\(2s-i\bmod M\) are distinct. The carry just translates \(T_{XY}\).
Applying (5) at this anchor excludes \(\gg\alpha^{2/3}MH\) ambient
sites from one of the succinct masks while losing at most
\(\tau\alpha MH\) actual sites. [Endpoint compression](Erdos142EndpointModel.lean)

The opposite extreme admits an additional description. For any two good
rows \(X,Y\) use the full sets before the central restriction. Even after
deleting at most \(0.1r(H)\) sites from each, the combined support of
the two directed extrapolates in the interior interval
\([\lfloor H/729\rfloor,H-\lfloor H/729\rfloor)\) is \(\gg H\).
Indeed the two remaining sizes sum to at least \(1.7r(H)\) for the
parameters above. Apply the exterior estimate with \(h=\lfloor H/729\rfloor\),
using \(r(h)+4r(3h)\le9r(H)/64\). An output is labeled by its
orientation; the subsequent carry can move it by at most one.
[Interior support estimate](Erdos142IntervalCross.lean)

Either the two original popular-output lists together occupy at least
\(cH\) labeled sites for an absolute \(c>0\), or there exist
\(\gg H/r(H)\) matchings of size \(\gg r(H)\) between \(X\) and \(Y\)
whose labeled outputs are globally distinct and all have fewer than
\(\theta\alpha^2 H\) original representations in their respective
orientation. Take \(c\) smaller than one quarter of the combined-support
constant. Avoid all popular labels. Choose a pair giving a fresh label
and erase its two source sites until a matching of size
\(\lfloor0.1r(H)\rfloor\) has been obtained. Restore the source sites
for the next matching and keep every used output forbidden. The support
estimate permits this for as long as fewer than \(cH\) outputs have been
used. Choosing uniformly among the resulting pairs gives probability
\(O(1/r(H))\) at each site in either source marginal and \(O(1/H)\)
at each output label. This alternative distinguishes a large popular
support from a diffuse set of genuinely low-multiplicity outputs.
