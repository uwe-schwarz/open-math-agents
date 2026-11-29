# A three-triangle extension of the EHPS progression-free construction

Let \(\rho=7/24+2628/1000000\). For all sufficiently large \(N\),
\[
 r_3(N)\ge cN(\log N)^{1/4}\exp[-2\sqrt{\log(1/\rho)\log N}]
\]
with an absolute \(c>0\). The coefficient of \(\sqrt{\log N}\) in the exponent is \(2.211943711\ldots\). Elsholtz, Hunter, Proske and Sauermann use a planar block of area \(7/24\). The construction moves the three primary-sum thresholds down by \(1/60\), then enlarges the resulting polygon near three corners. A grid of 10,000 breakpoints determines how much can be added at the third corner. [Verified interval bound](Erdos142PlanarResult.lean) · [EHPS, Theorem 1.1 and Proposition 2.2](https://arxiv.org/pdf/2406.12290)

## The polygon and its three new patches

Fix $0<a\le 1/36$, $0<g\le a/10$, and $0<\varepsilon<1/100$. Write $s(p)=p_1+p_2$ and $U=17/12$. Let $T\subset[0,1)^2$ be the EHPS polygon from Definition 4.1, with its bounded nonnegative function $f_0$ from equation (4.2). We use the following properties of that construction.

- Its area is at least $7/24-\varepsilon$, and $f_0\le H_0=100/\varepsilon^2$.
- For $x,y,z\in T$ with $x+z\equiv 2y\bmod\mathbb Z^2$, one has $f_0(x)+f_0(z)-2f_0(y)\ge\|x-z\|_2^2$, using square representatives on the right.
- Every $p\in T$ satisfies $2/3<s(p)\le U$ and $p_1>1/4$. If $x,z\in T$ have $x_1+z_1<1$, then $s(x)+s(z)>11/6$.
- A point of $T$ with $s(p)>7/6$ belongs either to $T_2$, where $p_1\ge1/2$ and $p_2<1/2$, or to $T_3$, where $p_1<1/2$ and $p_2\ge1/2$.

These facts follow from the cited definition, Fact 4.3 and Proposition 2.2. [EHPS, §§2 and 4](https://arxiv.org/pdf/2406.12290)

Use centers
$$
A=(1,5/12),\qquad D=(1/2,11/12),\qquad C=(1,11/12).
$$
For a center $P$ and local coordinates $(u,v)$, write
$$
p_P(u,v)=P+(-u,u-v),\qquad w=u+v,\qquad d(u,v)=(-u,u-v).
$$
Thus $u=P_1-p_1$ and $v=s(P)-s(p)$. The change of variables has absolute determinant one.

At $A,D$ remove from $T$ the points in their respective inward collars $u,v\ge0,\ w<a+g$. Denote the rest by $O$. For each $P=A,D,C$ insert
$$
J_P=\{p_P(u,v):u>0,\ v>0,\ u+v<a\}.
$$
The square representatives of these triangles lie in $[0,1)^2$ since $a\le1/36$. They are pairwise disjoint. At $C$, their sums exceed $U$; at $A,D$ they lie in the removed collars. The resulting set $T'=O\cup J_A\cup J_D\cup J_C$ has area at least
$$
7/24-\varepsilon-(a+g)^2+\tfrac32a^2. \tag{1}
$$
For example $a=1/1000$, $g=1/10000$, $\varepsilon=10^{-8}$ give area at least $7/24+2.8\cdot10^{-7}$.

Take $K=4/g$ and $M=e^{Ka}(4H_0+16)$. On $O$ set $f=f_0$. On all three triangles use the same function
$$
f(p_P(u,v))=M e^{-Kw}+2\|d(u,v)\|_2^2. \tag{2}
$$
This is measurable and bounded, for instance by $H=M+4$. We prove that for all $x,y,z\in T'$ with $x+z\equiv2y\bmod\mathbb Z^2$,
$$
f(x)+f(z)-2f(y)\ge\|x-z\|_2^2. \tag{3}
$$

## Two old endpoints cannot have a new midpoint

Suppose $x,z\in O$ and $y=p_P(u,v)$ is new. All three doubled centers are congruent to $(0,5/6)$ modulo $\mathbb Z^2$. Since $0<u,v<a\le1/36$, the coordinate sums satisfy
$$
x_1+z_1\in\{1-2u,2-2u\},\qquad
x_2+z_2\in\{5/6+2(u-v),11/6+2(u-v)\}.
$$

If $x_1+z_1=2-2u$, the larger second-coordinate sum would give $s(x)+s(z)=23/6-2v>2U$, which is impossible. The smaller sum gives $s(x)+s(z)=2U-2v$. Both points are in the inward cone at $A$, since every old point has first coordinate at most $1$ and sum at most $U$. Their local first coordinates at $A$ sum to $2u$ and their local second coordinates sum to $2v$. Old points in this cone have $w\ge a+g$, contradicting their average $w=u+v<a$.

Suppose $x_1+z_1=1-2u<1$. The smaller second-coordinate sum would give $s(x)+s(z)=11/6-2v<11/6$, contrary to the EHPS reflection bound. The larger sum gives $s(x)+s(z)=2U-2v$, so each point has sum at least $U-2v>U-2a>7/6$. They must belong to $T_2$ or $T_3$. Both cannot belong to $T_2$ as their first coordinates sum to less than one. In a mixed pair, the $T_2$ point has first coordinate greater than $U-2a-1/2$, and the $T_3$ point has first coordinate greater than $U-2a-1$. Their sum would exceed $2U-4a-3/2>1$. Thus both belong to $T_3$. Both lie in the inward cone at $D$. Their local coordinates again average to $(u,v)$, contradicting the removed collar.

## A new midpoint with one old endpoint

Write the new endpoint as $x=P+d(u_x,v_x)$ and the new midpoint as $y=Q+d(u_y,v_y)$. The old endpoint $z$ must be congruent to
$$
P+d(u',v'),\quad u'=2u_y-u_x,\quad v'=2v_y-v_x,
$$
because $2Q\equiv 2P$. Here $-a<u',v'<2a$ and $|u'-v'|<3a$. The second coordinate of this lift lies strictly in $(0,1)$ for all three centers, using $3a\le1/12$ and the strict bounds on the displacements. If $P_1=1$, a first coordinate that wraps would give the old point first coordinate in $[0,a)$, excluded by $z_1>1/4$. At $P_1=1/2$ the first coordinate is already in the unit interval. Thus the lift is the actual representative of $z$ in every possible case.

At $P=C$ its sum would exceed $23/12-2a>U$, so this case cannot occur. At $P=A$ we have $u',v'\ge0$ by the old bounds $z_1\le1$ and $s(z)\le U$. At $P=D$ we have $s(z)>U-2a>7/6$ and $z_2>11/12-3a>1/2$. Hence $z\in T_3$, giving $u'\ge0$; the inequality $v'\ge0$ follows from $s(z)\le U$. The old point at either remaining center satisfies $u'+v'\ge a+g$. Consequently
$$
w_y-w_x=\tfrac12((u'+v')-w_x)>g/2.
$$
It follows that $e^{-Kw_y}<e^{-2}e^{-Kw_x}$. Since $\|d(u_y,v_y)\|^2\le 2a^2$ and $f(z)\ge0$, the left side of (3) is at least
$$
M e^{-Ka}(1-2e^{-2})-8a^2>2.
$$
All squared distances between two points of the unit square are at most $2$.

## Other triples

If the midpoint is old and an endpoint is new, its new endpoint has weight at least $Me^{-Ka}=4H_0+16$. This proves (3) because the other endpoint has nonnegative weight and $f(y)\le H_0$. Three old points satisfy (3) by EHPS.

Finally, suppose all three points are new. Distinct endpoint centers differ by a half-integer in at least one coordinate. As $2P\equiv2Q$ for all the centers, the endpoint center sum minus twice the midpoint center would then also have such a half-integer coordinate. Each coordinate of $d_x+d_z-2d_y$ has absolute value $<4a<1/2$, making congruence impossible. The endpoint centers must coincide. Now $d_x+d_z-2d_y$ is an integer vector with every coordinate strictly between $-1/2$ and $1/2$. It is zero. The local coordinates and $w$ at the midpoint are therefore the averages of their endpoint values, even if its center differs. Convexity of $e^{-Kw}$ and the identity
$$
2\|d_x\|^2+2\|d_z\|^2-4\|(d_x+d_z)/2\|^2=\|d_x-d_z\|^2
$$
prove (3), since the common endpoint center gives $x-z=d_x-d_z$.

## The shifted polygon and a single weighted cut

Put \(L=79/120\), \(U=L+1/2=139/120\) and \(V=L+3/4=169/120\). Use these primary-sum thresholds in the three original polygons, with the same supporting inequality \(2x+y\ge3/2+\varepsilon\) in the third polygon and the same separation \(\varepsilon=10^{-8}\). To see the area cost, set \(h=L-2/3\). At zero separation the three areas are \(7/36+h/3-h^2/2\), \(5/96-h/4\) and \(13/288-h/12-h^2\). The linear terms cancel. Thus the area loses only \(3h^2/2=1/9600\) at this shift. Integrating the seven vertical trapezoids at positive separation gives area at least \(7/24-1/9600-\varepsilon\). The old potential satisfies the same midpoint bound. Indeed \(2V-1=2L+1/2\) and \(2U-1=2L\) still exclude a negative primary-sum carry, and the supporting inequality still controls the horizontal fold. [Old potential](Erdos142TorusOld.lean) · [Seven trapezoids](Erdos142TorusArea.lean)

The centers are now \(A=(1,49/120)\), \(D=(1/2,109/120)\) and \(C=(1,109/120)\). In the same local coordinates put \(w=(15/11)u+v\), \(a=1/8\), \(g=a/10000\) and \(R=11/8-11g\). At \(A,D\) insert the triangles \(u,v>0,\ w<a\) and excise the collars \(u,v\ge0,\ w<a+g\). At \(C\) insert the triangle \(u,v>0,\ 15u+37v<R\), whose points also satisfy \(w<a\). Each full triangle has area \(11a^2/30\) and the triangle at \(C\) has area \(R^2/1110\). The resulting area is at least

\[
 7/24-1/9600-\varepsilon-11(a+g)^2/15+11a^2/15+R^2/1110
 >7/24+1596/1000000.
\]

For two old endpoints the horizontal and primary-sum coordinates determine the possible carries. In the high-sum case each endpoint has primary sum greater than \(V-2a=U\). If their horizontal sum is below one and either old endpoint has second coordinate below \(1/2\), their combined primary sum is below \(5/2\). The midpoint requires a sum greater than \(2V-2a>5/2\). Thus both endpoints lie in the same inward quadrant, where averaging \(w\) rules out the midpoint. [Old endpoint calculation](Erdos142TorusContact.lean)

For a new endpoint \(x\) and new midpoint \(y\), put \(u'=2u_y-u_x\) and \(v'=2v_y-v_x\). The proposed old endpoint has second coordinate \(P_2+u'-v'\). At \(A\) this lies in the unit interval. At \(D\), crossing the upper boundary would give the actual primary sum \(49/120-v'<49/120+1/8<L\), below the minimum for the old polygon. Without a crossing, an old endpoint can occur only at \(A\) or \(D\), where its position outside the collar gives \(w_y-w_x\ge g/2\).

At \(C\), crossing the upper boundary requires \(2(u_y-v_y)\ge 11/120+u_x-v_x\). Using \(w_y\ge(15/11)(u_y-v_y)\) gives

\[
 w_y-w_x\ge 1/16-(15u_x+37v_x)/22>g/2.
\]

This uses the defining cut at \(C\). The exponential part of the potential is \((2H_0+16)\exp(400000(a-w))\). Each coordinate displacement is strictly smaller than \(1/8\), as required in the argument for three new points. [Mixed-triple geometry](Erdos142TorusMixed.lean) · [New-triple geometry](Erdos142TorusNew.lean)

## Six breakpoints at the third corner

Use the same shifted polygon, collars and full triangles at \(A,D\). Let \(U_0=11/120\) denote the distance from \(C\) to the upper edge of the square, and let \(s_i=7a/((i+1)U_0)\) for \(0\le i\le6\). The outer triangle is \(s_6u+v<a\). Put \(\eta=10^{-5}\). At \(C\) keep the points in the outer triangle for which at least one index satisfies

\[
  s_i u+v<a-\eta,\qquad 2a<s_i(U_0+u-v).
\]

Use \(m_i=10^{6(7-i)}\) and the convex function

\[
 H(u,v)=\max\bigl(0,\max_i m_i(a-s_i u-v)\bigr).
\]

On each new chart the potential is \((2H_0+16)(1+H(u,v))+2\lVert(-u,u-v)\rVert^2\). If the retained endpoint has inward coordinates \((u',v')\) beyond the collar, every affine score there is at most \(-m_i g\le-3\). The score achieving \(H\) at the midpoint is positive by the outer triangle condition. Its value at the new endpoint is therefore at least twice its value at the midpoint plus three.

In the remaining case the new endpoint \(x\) is at \(C\), and the vertical coordinate wraps. Fix a witness \(i\) for the two displayed inequalities there. The wrap forces \(2(u_y-v_y)\ge U_0+u_x-v_x\) at the midpoint \(y\), so \(s_i u_y\ge a\). Every score indexed by \(j\le i\) is nonpositive at \(y\). For \(j>i\) its value there is at most \(m_j a\), and \(2m_j a+3\le m_i\eta\). The latter is below the score at \(x\). This proves the required gap for a retained endpoint. For three new points convexity gives a nonnegative midpoint difference for \(H\), and the quadratic term gives the required squared endpoint distance. [Finite convex envelope](Erdos142TorusLayers.lean) · [Seven weights and their gaps](Erdos142TorusWeights.lean) · [Global midpoint inequality](Erdos142TorusBlock.lean)

For each index the two window bounds in \((u,v)\) coordinates read \(v<a-\eta-s_i u\) and \(v<U_0+u-2a/s_i\). Twelve trapezoids with disjoint horizontal intervals under those lines have total area \(513314199/246400000000>2083/10^6\). Adding the two full triangles and subtracting the collars gives

\[
 \mu(T')\ge 7/24-1/9600-\varepsilon+2083/10^6-11((a+g)^2-a^2)/15
 >7/24+1976/10^6.
\]

This fixed list illustrates the calculation. The positive-part envelope inequalities hold for every ordered family of scores. [General envelope estimates](Erdos142TorusLayers.lean)

For comparison, let the interior breakpoints become dense in \((0,U_0)\), and then let \(\eta,g,\varepsilon\) decrease to zero. The union approaches the region \(p(1+t)<(1-t)(1-Rt)\) in \(p=u/U_0\), \(t=v/a\), \(R=a/U_0\). Indeed a split \(U_i=a/s_i\) is possible exactly when \(u/(1-v/a)<U_i<(U_0+u-v)/2\). Up to its zero-area boundary the limiting region is the increasing union obtained from rational splits. Its area is

\[
 aU_0\int_0^{1/R}\frac{(1-t)(1-Rt)}{1+t}\,dt=0.00267612\ldots.
\]

This limiting calculation is an ordinary proof. Every fixed area below the limit can be realized by a finite family and sufficiently small positive margins. For example use scales decreasing geometrically in the index with ratio larger than \(4(a+1)/\eta\), then multiply all scales by a common factor so that their smallest member times \(g\) exceeds three. The same two gap arguments apply. The contribution above \(7/24\) tends to this integral minus the base loss \(1/9600\).

## The certified high-resolution block

Use the primary thresholds \(13/20,23/20,7/5\), the centers \(A=(1,2/5)\), \(D=(1/2,9/10)\), \(C=(1,9/10)\), and the horizontal distance \(W=1/10\) to the seam at \(C\). Keep \(a=1/8\), \(g=a/10000\), \(\eta=10^{-5}\) and \(\varepsilon=10^{-8}\). The primary shift is now \(h=-1/60\), so the base area is at least \(7/24-1/2400-\varepsilon\). At \(A,D\) the outer triangle has equation \((5/4)u+v<a\) and area \(2a^2/5\). All the carry arguments use the new thresholds. [Verified old potential](Erdos142TorusOld.lean) · [Contact geometry](Erdos142TorusMixed.lean)

For \(n=10000\) use breakpoints \(b_i=W(i+1)/n\), slopes \(s_i=a/b_i\) and scales \(m_i=(10^6)^{n-i}\), for \(0\le i<n\). If \(0\le u\), \(u-v\le W\), \(v<a-\eta\), then a sufficient condition for an admissible breakpoint at \(C\) is

\[
  u(a+v+\eta)<(a-v-\eta)(W-v-2W/n).
\]

Indeed, this gives an interval of length greater than \(W/n\) between \(a u/(a-v-\eta)\) and \((W+u-v)/2\). Choosing the first grid point strictly above the lower endpoint gives \(s_i u+v<a-\eta\) and \(2a<s_i(W+u-v)\). The geometric weight inequalities from the preceding construction follow from \(10^6 m_j\le m_i\) whenever \(i<j\). [Rounding and ordered weights](Erdos142TorusGrid.lean) · [Midpoint gap](Erdos142TorusBlock.lean)

Write \(A_0=a-\eta\), \(B_0=W-2W/n\) and \(C_0=a+\eta\). The permitted upper value of \(u\) above is \(P(v)=(A_0-v)(B_0-v)/(C_0+v)\). Its tangent \(L_z(v)\) at \(z\ge0\) lies below the graph, by the identity

\[
 (A_0-v)(B_0-v)-L_z(v)(C_0+v)
 =\frac{(A_0+C_0)(B_0+C_0)}{(C_0+z)^2}(v-z)^2.
\]

Sixteen disjoint horizontal intervals of the \(u\) coordinate give sixteen trapezoids under the corresponding inverse tangent lines. Their right endpoints are clipped at \(999/10000\). Direct integration gives mass greater than \(3048/10^6\) at \(C\). Including the two restored triangles and the collar losses proves

\[
 \mu(T')\ge 7/24-1/2400-\varepsilon+3048/10^6-4((a+g)^2-a^2)/5
 >7/24+2628/10^6.
\]

The checker proves inclusion of every trapezoid in the admissible window and verifies its area with rational arithmetic. For these outer dimensions the continuum integral in the preceding section gives a limiting excess of approximately \(0.00264633\) over \(7/24\) as the three margins vanish. [Full area certificate](Erdos142TorusArea.lean) · [Unrestricted interval estimate](Erdos142PlanarResult.lean)

## Transfer to unrestricted subsets of the integers

Given $B<757/2592$, take $a=1/36$. The right side of (1) tends to $7/24+a^2/2=757/2592$ as $\varepsilon,g$ decrease to zero. Choose both positive and fixed so that $\mu(T')\ge B$; in particular the weight bound $H$ is fixed independently of $N$.

Take even $n$ and use the product of $n/2$ independent uniform blocks from $T'$. The sum $F$ of their weights has variance at most $nH^2$. Chebyshev puts at least three quarters of the mass in an interval of length $4H\sqrt n$. Partition it into bins of width at most $w\in(0,1)$. Some shell $S\subset (T')^{n/2}$ in one bin has measure at least $c_H B^{n/2} w/\sqrt n$. For a modular midpoint triple in this shell, summing (3) gives $\|x-z\|^2\le2w$.

Select integers $1\le j\le N$ for which $\alpha+j\theta$ belongs to $S$ modulo $\mathbb Z^n$, with $\alpha,\theta$ independent uniform torus points. The expected count is $N\mu(S)$. For each nonconstant integer progression $i<j<k$, $\alpha+i\theta$ and $(k-i)\theta$ are independent uniform torus points. Selection of the whole progression requires its endpoint to lie in $S$ and its endpoint difference to lie in the projection of the radius-$\sqrt{2w}$ ball. The latter probability is at most $V_n(2w)^{n/2}$, where $V_n=\pi^{n/2}/\Gamma(n/2+1)$. There are at most $N^2/4$ progressions. Removing one selected point per surviving progression leaves at least
$$
N\mu(S)\bigl(1-\tfrac14 N V_n(2w)^{n/2}\bigr)
$$
points in some realization. Take $w=\tfrac12 (1/(NV_n))^{2/n}\asymp n N^{-2/n}$, using Stirling's formula. For even $n$ nearest to $2\sqrt{\log N/\log(1/B)}$, this width tends to zero. The survival factor is $3/4$, yielding
$$
r_3(N)\gg_B N\sqrt n\, B^{n/2}N^{-2/n}.
$$
The loss exponent $\tfrac12 n\log(1/B)+2\log N/n$ equals $2\sqrt{\log(1/B)\log N}+O_B(1/n)$ for this rounded choice. This proves the stated lower bound. [Green and Wolf, thin shells and random deletion](https://arxiv.org/pdf/0810.0732)

Letting fixed $B$ approach $757/2592$ gives
$$
\limsup_{N\to\infty}\frac{\log(N/r_3(N))}{\sqrt{\log N}}
   \le 2\sqrt{\log(2592/757)}.
$$
The prefactor in the first bound depends on the fixed $B$.

## The same construction over finite fields

Let $p$ be an odd prime and $R_p(d)$ the largest size of a set in $\mathbb F_p^d$ avoiding a nonconstant three-term progression. Write $\rho=7/24+2628/1000000$. There exists an integer $m\ge\rho p^2$ such that, for every $n$,

$$
R_p(2n)\ge\frac{m^n}{(n+1)^m}.
$$

Indeed, some translated $p$-torsion grid intersects the planar block in $m$ points, by averaging. The block potential is strictly convex on every nonconstant midpoint triple of those points. This uses oddness of $p$ to ensure the two endpoints differ. Group the words of length $n$ on those $m$ points by their digit counts. All words in a group have the same total potential. A nonconstant progression in that group would have a strictly positive sum of midpoint gaps, a contradiction. There are at most $(n+1)^m$ groups. For fixed $p$, this gives $\liminf_{d\to\infty}R_p(d)^{1/d}\ge p\sqrt{\rho}$, since sets in even dimension embed in the next dimension. Here $\sqrt{\rho}=0.5424893240\ldots$. [Finite-field Lean theorem](Erdos142TorusCap.lean) · [Histogram proof](Erdos142CapTransfer.lean)

This argument also constrains the volume of any measurable torus domain with strictly positive midpoint gap on nonconstant odd-torsion triples. For a domain $T\subset\mathbb T^d$, averaging over translated $p$-torsion grids and repeating the histogram proof gives $R_p(dn)\ge m^n/(n+1)^m$ for some $m\ge p^d\mu(T)$. The Ellenberg–Gijswijt estimate gives $m\le\kappa_p^d$, where $\kappa_p=\inf_{0<x<1}(1+x+\cdots+x^{p-1})x^{-(p-1)/3}$. Substituting $x=e^{-t/p}$ and sending $p$ to infinity therefore gives

$$
\mu(T)^{1/d}\le\inf_{t>0}e^{t/3}\frac{1-e^{-t}}t=0.84143437\ldots.
$$

This bounds the volume term in this torus construction. The finite-field lower bound above is kernel-checked. The volume estimate here uses the published finite-field upper bound. [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

## Literature and verification

Lean verifies the high-resolution area and the lower bound at \(\rho=7/24+2628/1000000\). The proof chooses a prime-grid orbit with Euclidean separation, then uses a second-moment estimate to select a narrow energy interval. [Exact lower bound](Erdos142PlanarResult.lean) · [Slope separation](Erdos142SlopeSeparation.lean) · [Energy concentration](Erdos142EnergyConcentration.lean)

The project pins Lean 4.36.0 and Mathlib. Run `lake exe cache get` followed by `lake build` to replay the lower bound. Both the bound and its strict comparison with the EHPS threshold depend only on `propext`, `Classical.choice` and `Quot.sound`. The separate bridge imports the upstream progression definitions at commit `9097e2f` and was checked on the local toolchain.

EHPS explicitly suggest enlarging their polygon as a way to improve the constant. A search on 2026-11-28 identified the $7/24$ construction and its precursors. The comparison here is with the EHPS theorem. [EHPS](https://arxiv.org/abs/2406.12290) · [Hunter](https://arxiv.org/abs/2401.16106) · [Oberwolfach report](https://publications.mfo.de/bitstream/handle/mfo/4266/OWR_2024_50.pdf)
