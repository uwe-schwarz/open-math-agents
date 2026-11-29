# Lower bounds for progression lengths at least eight

Let $m\ge3$ and $k\ge2^m$. Write $r_k(N)$ for the largest size of a subset of $[1,N]$ avoiding every nonconstant $k$-term arithmetic progression. With natural logarithms, for every $c>C_m$ and all sufficiently large $N$,

$$
r_k(N)\ge N\exp\!\left[-c(\log N)^{1/m}\right],
\qquad
C_m=m\left(2^{m-1}\prod_{i=0}^{m-2}\log B_{2^i}\right)^{1/m}.
$$

Here $B_1=2$. For $D\ge2$, $B_D$ is the sum of the positive coefficients of $(X-1)^{D+1}(X+1)^{D-1}$. Its coefficients also give the digit constraints in the construction. [Lean theorem](Erdos142PowerResult.lean) · [Definition of the factors](Erdos142StencilRadix.lean)

The endpoint $c=C_m$ also has a finite loss that is a power of the logarithm. More precisely, some $a_{m,k}>0$ satisfies

$$
r_k(N)\ge a_{m,k}\,N(\log N)^{-1/m}\exp\!\left[-C_m(\log N)^{1/m}\right]
$$

for all sufficiently large $N$. At each layer the dimension rounds up and the radix factor contributes enough room to pack the extra factor from the preceding radius count. Only the last radius count leaves a factor of $(\log N)^{1/m}$. [Exact-coefficient theorem](Erdos142PowerResult.lean) · [Rounding and iteration](Erdos142MultiAsymptotic.lean)

| Smallest length $k$ | Radix factors | $C_m$, rounded to six decimals |
| --- | --- | --- |
| 8 | 2, 3 | 4.348751 |
| 16 | 2, 3, 11 | 7.820014 |
| 32 | 2, 3, 11, 163 | 13.598830 |

The factor at $D=2^i$ can also be evaluated as $B_D=2^{D-1}+\binom{D-1}{\lfloor(D-1)/2\rfloor}$ for $D\ge2$. Indeed, write the polynomial as $(X^2-1)^{D-1}(X-1)^2$. The absolute odd coefficients sum to $2^D$. The absolute even coefficients sum to twice the largest binomial coefficient in row $D-1$, by telescoping the consecutive differences on either side of the maximum. The signed coefficients sum to zero. The Lean definition uses the coefficient sums directly and checks the values at $D=2,4$.

## Why the digit constraints survive iteration

Inside one layer, the sequences to exclude have the form $P(j)+(-1)^jQ(j)$, with $\deg P\le D$ and $\deg Q\le D-2$. They satisfy the linear recurrence whose shift polynomial is $(X-1)^{D+1}(X+1)^{D-1}$. Conversely, any finite sequence satisfying that recurrence has such a representation. When each digit is below $b$, packing in base $B_Db$ preserves the recurrence coordinate by coordinate. Each side of the signed recurrence adds at most $B_D$ digits counted with multiplicity. [Interpolation and recurrence](Erdos142PolynomialRecurrence.lean) · [Digit lifting](Erdos142StencilRadix.lean)

Take the squared Euclidean norm of the resulting vector sequence. Its ordinary part has degree at most $2D$ and its alternating part has degree at most $2D-2$. The next layer restricts the allowed squared radii so that a sequence of this kind has period two. Subtracting those two alternating radius values leaves a sequence of the same form with $4D$ consecutive zeros. Interpolation makes the two polynomial components zero. In particular, the sum of squares of the original ordinary and alternating polynomial components is constant. Each component is therefore bounded on all natural numbers and is constant. This proves period two in the original layer. At the outermost layer, an ordinary arithmetic progression of period two is constant. [Squared radii](Erdos142PolarizedRadii.lean) · [Inner layer](Erdos142InnerPolynomial.lean) · [Outer layer](Erdos142OuterPolynomial.lean)

Each layer uses a translate of the allowed radii that captures at least their average share of the digit box. Counting the successive losses and optimizing the integer dimension and width of each box gives $C_m$. At length 16 the proof also formally compares $C_4$ with $4(64(\log 2)^3)^{1/4}=8.594569\ldots$ from O’Bryant’s Theorem 1. His bound uses a factor $(\log N)^{1/(2m)}$ with that exponential coefficient. [Counting](Erdos142StackCounting.lean) · [Optimization](Erdos142MultiAsymptotic.lean) · [O’Bryant’s theorem](https://arxiv.org/abs/0811.3057)
