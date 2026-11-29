# An eight-term progression-free construction

Write $r_8(N)$ for the largest size of a subset of $\{1,\ldots,N\}$ avoiding a nonconstant eight-term arithmetic progression. With natural logarithms, for every
$$
c>3(4\log 2\log 3)^{1/3}=4.348751\ldots
$$
and all sufficiently large $N$, there is such a subset of size at least $N\exp(-c(\log N)^{1/3})$. The proof below accounts for the leading coefficient. O’Bryant’s Theorem 1 gives the coefficient $6(\log 2)^{2/3}=4.699319\ldots$ and tracks a polynomial prefactor. Hunter separately reported improved constants for longer progressions. The comparison here is with O’Bryant’s published coefficient. [Lean theorem](Erdos142EightResult.lean) · [O’Bryant, Theorem 1](https://arxiv.org/abs/0811.3057) · [Hunter’s account](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/)

## Why three digit values’ worth of radix space suffice

Consider $s$-digit integers in base $3w$, all of whose digits are in $\{0,\ldots,w-1\}$. Partition them by the squared norm of their digit vector. One shell has size at least $w^s/(s(w-1)^2+1)$. It avoids every nonconstant sequence of eight integers with vanishing third finite differences, including integer-valued quadratics with repeated terms.

To prove this, let $y_j$ denote the packed integer at position $j=0,\ldots,7$ and let $E$ advance the sequence by one place. The identity $(E-1)^3y=0$ implies $(E-1)^3(E+1)y=0$. In each of the four resulting equalities,
$$
y_{j+4}+2y_{j+1}=y_j+2y_{j+3},
$$
both sides add three digits at each position, so neither side carries. The same recurrence therefore holds for the digit vectors $x_j$. Write $H_j=\lVert x_j\rVert^2$. Expanding with this recurrence gives
$$
H_0-H_1-3H_2+3H_3+3H_4-3H_5-H_6+H_7
   =12\lVert x_0-x_1-x_2+x_3\rVert^2.
$$
The shell condition makes the left side zero. Substituting $x_3=x_1+x_2-x_0$ in the recurrence gives $x_4=2x_2-x_0$. Then $H_0-2H_2+H_4=2\lVert x_2-x_0\rVert^2=0$. The recurrence now gives $x_{j+2}=x_j$ for $j<6$. The packed sequence is both two-periodic and quadratic, which forces its first two terms equal and hence all eight equal. [Shell identity](Erdos142EightShell.lean) · [Digit lifting and count](Erdos142EightRadix.lean)

## Stacking the radii

Use the preceding shell as a set $S\subset[0,K)$ of admissible radii, where $K=(3w)^s$. In a separate box of $n$ digits less than $b$, partition the pairs $(x,r)$, $r\in S$, by $\lVert x\rVert^2+K-r$. There are at most $n(b-1)^2+K+1$ possible values. On the largest part, each digit vector determines its corresponding radius. Pack the vectors in base $2b$. In any ordinary progression of eight packed integers, all midpoint equalities now hold on the actual digit vectors. Their squared norms follow a quadratic sequence. The corresponding translated radii must all coincide by the defining property of $S$. Three successive digit vectors on one sphere can form an arithmetic progression only if they coincide.

For any $N\le(2b)^n$, partition the outer interval into intervals of length $N$ and translate the largest intersection. When $n(b-1)^2+1\le(3w)^s$, the two counts yield
$$
N\le4\,2^n3^s(sw^2+1)\,r_8(N).
$$
For $t=(\log N)^{1/3}$, choose $n\simeq t/p$, $s\simeq t/q$, $b\simeq\exp(pt^2)$ and $w$ equal to $\exp(2pqt)$ times a polynomial in $t$. The loss in the exponent divided by $t$ is at most $(\log 2)/p+(\log 3)/q+4pq+o(1)$. Making the three terms equal gives the coefficient above. The Lean proof checks the rounding for every sufficiently large integer $N$. [Optimization](Erdos142EightAsymptotic.lean)

## Why the seven-term substitution fails

In base 24, the following seven integers have the same multiset after padding each expansion to fourteen digits, each digit between zero and seven. Their third differences vanish, and their first two values differ.
$$
\begin{gathered}
265235396118530209,\quad 3550161393546231799,\quad 5521116992002855513,\\
6178102191488401351,\quad 5521116992002869313,\quad 3550161393546259399,\quad
265235396118571609.
\end{gathered}
$$
Consequently they share the same squared norm even after applying any fixed real-valued function to the individual digit values and summing. The example was found on phi by tracking integer carries and was checked by exact integer arithmetic. It rules out using the same inner-shell lemma verbatim at length seven.
