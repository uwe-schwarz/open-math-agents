# A sharp product bound for four-term circle masks

The one-dimensional optimum for a bounded scalar potential controlling the squared circular displacement between the first and third terms is $5/9$. In dimension $d$, its Cartesian power has Haar volume $(5/9)^d$. The following argument proves the same upper bound for a class that permits the shape and size of every sheet to depend on all $d$ sheet labels. [One-dimensional Lean theorem](Erdos142FourCeiling.lean)

## A packing theorem for unconditional sets

Let $h\in\{0,1\}^d$, let $c\in\mathbb R^d$ be fixed, and represent the sheet with label $h$ by the points
$$
    x=(h+c+z)/2\pmod{\mathbb Z^d},\qquad z\in K_h\subset(-1/2,1/2)^d.
$$
Assume every $K_h$ is nonempty and measurable. Require that $z\in K_h$ and $|w_i|\le |z_i|$ for all $i$ imply $w\in K_h$. This allows the admissible range of one coordinate to depend on the magnitudes of all the others. Assign each sheet a priority $t_h$ in a totally ordered abelian group. A finite list of real priorities with lexicographic order is one example.

Suppose every four-term progression in the resulting torus mask has nonnegative priority defect $t_{h_0}+t_{h_3}-t_{h_1}-t_{h_2}$, and equality forces its folded coordinates $z_0,z_1,z_2,z_3$ to form an ordinary affine progression. Then its Haar volume is at most $(5/9)^d$.

To check that four proposed points form a torus progression, it suffices that the two folded midpoint defects $z_0+z_2-2z_1$ and $z_1+z_3-2z_2$ are integer vectors congruent modulo two to $h_0+h_2$ and $h_1+h_3$, respectively.

First, every coordinate magnitude in every sheet is at most $1/3$. Fix two sheets $A,B$ differing only in coordinate $i$, ordered so $t_A\le t_B$. Both bodies contain the origin. If the extent of $K_A$ in coordinate $i$ exceeds $1/3$, then the folded coordinates
$$
    e_i/3,\quad -e_i/3,\quad 0,\quad e_i/3
$$
fit the sheets $A,A,B,A$. Their midpoint defects are $e_i,0$. If the extent of $K_B$ exceeds $1/3$, then
$$
    0,\quad -e_i/3,\quad e_i/3,\quad 0
$$
fit the sheets $A,B,B,A$, with defects $e_i,-e_i$. In either case the physical points give a torus progression with nonpositive priority defect and nonaffine folded coordinates. The same proof applies in each coordinate.

Let $s=5/9$, and place the positive-orthant part $K_h^+=K_h\cap\mathbb R_{\ge0}^d$ at corner $h$ of the cube $[0,s]^d$. Coordinate $u_i$ is sent to $u_i$ if $h_i=0$ and to $s-u_i$ if $h_i=1$. The coordinate bound places every copy inside the cube. By sign symmetry its volume equals $2^{-d}\operatorname{vol}(K_h)$, which is exactly the Haar volume of the original sheet.

Suppose the copies for $A\ne B$ intersect, and order them so $t_A\le t_B$. Take $u\in K_A^+$ and $v\in K_B^+$ that map to their intersection point. In each differing coordinate, $u_i+v_i=s$, so
$$
   u_i+3v_i = 3s-2u_i\ge 1.
$$
Reduce $u_i,v_i$ proportionally until their weighted sum is $1$, and set both to zero in the equal-label coordinates. This gives $a\in K_A^+$ and $b\in K_B^+$ with $a+3b=\mathbf 1_{A\ne B}$, where the indicator is taken coordinatewise. The folded points $a,-b,b,-a$ now fit the sheets $A,B,B,A$, with midpoint defects $a+3b,-(a+3b)$. Their physical points form a torus progression, their priority defect is nonpositive, and their folded points fail to be affine. This contradiction proves disjointness. Adding the volumes inside the packing cube proves the bound.

The same packing applies with empty sheets if the coordinate bound $|z_i|\le1/3$ is assumed directly for every occupied sheet. In the one-dimensional extremizer the low and high sheets have a common folded center $1/3$ and radii $1/3$ and $2/9$. The Cartesian powers attain the bound, using the sum of the high-sheet indicators as priority. Endpoints may be removed to give open symmetric intervals of the same measure. [Four-term mask and priority](Erdos142FourMask.lean)

## A packing theorem for centrally symmetric convex sheets

A second bound allows tilted shapes and empty sheets. Keep a common folded center. Suppose the occupied $K_h$ are centrally symmetric convex sets and there is a constant $C\ge1$ such that $K_A\subseteq C K_B$ whenever $A,B$ are occupied and $t_A\le t_B$. Then the mask has Haar volume at most $((1+C)/(3+C))^d$. In particular the exact product bound holds at $C=3/2$, the ordered inclusion ratio of the product example.

Set $\lambda=(3+C)/(1+C)$. In the torus $\mathbb R^d/2\mathbb Z^d$ place $h+\lambda K_h$ at each occupied label $h$. Each expanded body projects injectively because $\lambda\le2$ and $K_h\subset(-1/2,1/2)^d$. If the two projected copies for $t_A\le t_B$ intersect, central symmetry gives an integer vector $\ell\equiv A-B\pmod{2\mathbb Z^d}$ in $\lambda K_A+\lambda K_B$. Convexity, the inclusion hypothesis, and $\lambda+(\lambda-1)C=3$ give
$$
   \lambda K_A+\lambda K_B
   \subseteq K_A+(\lambda-1)C K_B+\lambda K_B
   = K_A+3K_B.
$$
Choose $a\in K_A$ and $b\in K_B$ with $\ell=a+3b$. The folded points $a,-b,b,-a$ fit the sheets $A,B,B,A$ and have midpoint defects $\ell,-\ell$. As $A\ne B$, the vector $\ell$ is nonzero. The priority rule again excludes this progression. The expanded bodies are pairwise disjoint, so dividing their total volume by $2^d\lambda^d$ gives the stated normalized Haar bound.

## A finite model allowing more than the product

An exact product upper bound fails for arbitrary scalar scores on the nine-point grids. Let $D=\{0,1,2,5,6\}\subset\mathbb Z/9$, and take
$$
     S=(D\times D)\cup\{(3,4)\}\subset(\mathbb Z/9)^2.
$$
The separable score $F(x,y)=g(x)+h(y)$ can be chosen with values indexed by $0,\ldots,8$ as follows.

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $g$ | 2 | 0 | 0 | 0 | 0 | 3 | 2 | 0 | 0 |
| $h$ | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |

The following finite calculation checks every ordered progression in $S$.

```python
from itertools import product

D = {0, 1, 2, 5, 6}
S = set(product(D, D)) | {(3, 4)}
g = [2, 0, 0, 0, 0, 3, 2, 0, 0]
h = [1, 0, 1, 0, 0, 0, 0, 0, 0]
gaps = []
for x, y in S:
    for a, b in product(range(9), repeat=2):
        if a == b == 0:
            continue
        points = [((x + j*a) % 9, (y + j*b) % 9) for j in range(4)]
        if all(point in S for point in points):
            w, q, r, z = [g[i] + h[j] for i, j in points]
            gaps.append(w + z - q - r)
assert (len(S), len(gaps), min(gaps)) == (26, 62, 1)
```

Summing independent copies of the score gives a strictly positive defect on every nonconstant four-term progression in $S^m$, which has $26^m$ sites. The integer interval construction would require control of progressions between continuously varying grid offsets. That extension is open for this example.
