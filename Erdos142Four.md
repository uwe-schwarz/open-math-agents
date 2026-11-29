# A two-interval mask for four-term progressions

For every $c>2\sqrt{\log(81/25)}=2.1684771890\ldots$ and every sufficiently large
$N$, there is a set of at least $N\exp(-c\sqrt{\log N})$ integers in $[0,N)$
containing no nonconstant four-term arithmetic progression. The same set avoids
every longer progression. The coefficient is smaller than
$2\sqrt{\log(2592/757)}=2.2188481733\ldots$ obtained for four terms by using the
three-term construction. A relative asymptotic for $r_4(N)$ remains open.
[Lean proof](Erdos142FourResult.lean) · [Three-term coefficient](Erdos142TorusPatch.md)

## The one-dimensional inequality

In the unit circle use the mask
\[
 T=L\cup H,\qquad L=[0,1/3),\qquad H=[5/9,7/9).
\]
Its length is $5/9$. Write $h(x)=1_H(x)$, $y(x)=x-h(x)/2$, and
$f(x)=y(x)^2+2h(x)$ for the canonical representative $x\in T$. Then $0\le f(x)\le3$.
For every four-term progression $x_0,x_1,x_2,x_3$ modulo one lying in $T$,
\[
 (x_2-x_0)^2\ \le\
 f(x_0)+f(x_3)-f(x_1)-f(x_2).
\]

To see this, put $u=x_0+x_2-2x_1$ and $v=x_1+x_3-2x_2$. These integers
lie in $\{-1,0,1\}$. The feasible band patterns and carries are as follows.

| Upper-band indicators | $(u,v)$ |
|---|---|
| 0000, 1111 | $(0,0)$ |
| 0101 | $(-1,1)$ |
| 1010 | $(1,-1)$ |
| 1001 | $(0,1)$ or $(1,0)$ |

The table can be checked using two variables. Write $x_j=x+jt+s_j$ with
$(s_0,s_1,s_2,s_3)=(0,0,u,2u+v)$. Given four assigned bands
$[\ell_j,r_j)$ and a candidate carry pair, eliminate $x$ by requiring
$\ell_i-it-s_i<r_j-jt-s_j$ for all $i,j$. These are linear inequalities in $t$.
The Lean classification checks the alternatives by exact linear arithmetic.
[Classification and potential](Erdos142FourMask.lean)

In the first three rows of the table the folded values $y(x_j)$ form an ordinary
affine progression, with $h(x_0)=h(x_2)$ and $h(x_1)=h(x_3)$. The quadratic
identity for an affine progression makes the displayed inequality an equality.
In the last row the endpoint bonus contributes $4$ and both middle terms are
in $L$, giving more than the required gap since $(x_2-x_0)^2\le1$.

## Transfer to the integers

Choose a radix $m\ge2$ and $2d$ coordinates with $N\le m^{2d}$. Map each
$n\in[0,N)$ to the fractional parts of $\beta_i+n/m^{i+1}$,
$0\le i<2d$. Independent translations make each point land in $T^{2d}$ with
probability $(5/9)^{2d}$. Some translations retain at least this fraction of
the interval.

Partition the retained integers into bins by the integer part of
$4m^2\sum_i f(x_i(n))$. There are at most $24m^2d+1$ bins. For distinct terms
$n_0,n_2\in[0,N)$, take the largest $t$ such that $m^t$ divides
$|n_2-n_0|$. Then $t<2d$, and in coordinate $t$ the circular distance is at
least $1/m$. A four-term progression thus has scaled endpoint score minus
scaled middle score at least $4$. Four scores in the same unit-width bin have
this difference less than $2$. This gives
\[
 (25/81)^d N\ \le\ (24m^2d+1)\,r_4(N).
\]
Taking $d$ near $\sqrt{\log N/\log(81/25)}$ and $m$ near
$\exp(\sqrt{\log(81/25)\log N}/2)$ yields the claimed coefficient, with the
polynomial loss absorbed by strict inequality in $c$.
[Finite count and asymptotic](Erdos142FourResult.lean) · [Radix optimization](Erdos142TorusAsymptotic.lean)

The proof uses the fourth position in the progression to control the displacement
between the first and third positions. For comparison, the leading coefficient
in the published three-term torus construction is $2\sqrt{\log(24/7)}$.
[Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Sharper prefactor from random deletion

The same inequality gives the following paper bound at the exact threshold,
for an absolute $c_0>0$ and all sufficiently large $N$.

$$
 r_4(N)\ \ge\ c_0N(\log N)^{1/4}
 \exp\!\left(-2\sqrt{\log(81/25)\log N}\right).
$$

Take $n$ independent circle coordinates and put $F=\sum_{i=1}^n f(x_i)$ on
$T^n$. Given independent points uniform in $T$, the variance of $F$ is at most
$9n$. By Chebyshev, an interval of length $12\sqrt n$ contains at least
$3/4$ of its mass. For $0<w<\sqrt n$, partition this interval into at most
$13\sqrt n/w$ intervals of width at most $w$. Some shell $S$ has Haar measure
$\mu(S)\gg (5/9)^n w/\sqrt n$.

Choose independent uniform $\alpha,\beta\in(\mathbb R/\mathbb Z)^n$ and keep the
integers $j\in[0,N)$ with $\alpha+j\beta\in S$. For each fixed progression
$j,j+d,j+2d,j+3d$ with $d>0$, its first point and the torus difference
$2d\beta$ are independent uniform. If all four points survive, summing the
one-dimensional gap shows that the real representative difference between the
first and third points has norm at most $\sqrt{2w}$. The probability of this
event is at most $\mu(S)V_n(2w)^{n/2}$, where
$V_n=\pi^{n/2}/\Gamma(n/2+1)$ is the volume of the unit ball. Projection to
the torus can only reduce this volume. There are at most $N^2$ ordered
progressions with positive difference, so deleting one point per surviving
progression gives a set of expected size at least
$N\mu(S)(1-NV_n(2w)^{n/2})$.

Choose $w=\frac12(1/(2NV_n))^{2/n}$. Stirling's formula gives
$w\asymp nN^{-2/n}$. Take $n$ nearest to $\sqrt{2\log N/\log(9/5)}$, so
$w=o(1)$ and the shell estimate applies. The lower bound becomes
$N\sqrt n(5/9)^nN^{-2/n}$ up to an absolute constant. Rounding increases
$n\log(9/5)+2\log N/n$ by $O(1/n)$ at its minimum. This proves the display.
The Lean theorem above proves the strict-coefficient statement from the
finite radix count. [Green and Wolf's random-shell method](https://arxiv.org/abs/0810.0732)

The prime-grid construction also proves the logarithmic factor in Lean. For $t=\sqrt{\log N}$ it gives $r_4(N)\ge cN\sqrt t\,\exp(-2\sqrt{\log(81/25)}\,t)$ eventually, using the same area. [Verified bound](Erdos142PlanarResult.lean) · [Euclidean separation and finite counting](Erdos142PlanarPacking.lean)
