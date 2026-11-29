# An anisotropic shell estimate for the three-term progression problem

Let $r_3(N)$ be the maximum size of a subset of the first $N$ positive integers containing no three distinct terms in arithmetic progression. All logarithms below are natural. For an absolute constant $c>0$ and all sufficiently large $N$, the polygon of Elsholtz, Hunter, Proske and Sauermann yields

$$
r_3(N)\ \ge\ c N (\log N)^{-1/4}
\exp\!\left(-2\sqrt{\log(24/7)\log N}\right).
$$

The explicit lower bound on page 8 of their preprint has the factor $(\log N)^{-3/2}$ at the same exponential constant. The derivation below uses their polygon and measures distances in two directions at different scales. It also uses Green and Wolf's concentration and random deletion arguments. The result is a one-sided inequality. The asymptotic equivalent in Erdős #142 remains open. [Elsholtz–Hunter–Proske–Sauermann, §§2–4](https://arxiv.org/pdf/2406.12290) · [Green–Wolf, §2](https://arxiv.org/pdf/0810.0732)

## The two-dimensional estimate

Write $A=7/24$, $0<\varepsilon<A/2$, and $s(u)=u_1+u_2$. Use $T=T_\varepsilon\subset [0,1)^2$ from Definition 4.1 of Elsholtz–Hunter–Proske–Sauermann (EHPS). Its area is at least $A-\varepsilon$. Define

$$
g(t)=(t\bmod \tfrac12)^2,\qquad
f(u)=24\varepsilon^{-2}s(u)^2+6g(u_1).
$$

The remainder in $g$ lies in $[0,1/2)$, so $0\le g\le 1/4$. EHPS give $0\le f\le100\varepsilon^{-2}$. For $x,y,z\in T$ with $x+z\equiv2y\pmod{\mathbb Z^2}$, put $h=s(x)-s(z)$. Their Lemma 4.4 gives $s(y)=(s(x)+s(z))/2$ or $s(y)=(s(x)+s(z))/2-1/2$. Therefore

$$
s(x)^2+s(z)^2-2s(y)^2\ge h^2/2.
$$

When $|h|<\varepsilon$, their Corollary 4.7 gives
$g(x_1)+g(z_1)-2g(y_1)\ge(x_1-z_1)^2/2$.
When $|h|\ge\varepsilon$, the $6g$ contribution is at least $-3$, while $6\varepsilon^{-2}h^2\ge6$ and $(x_1-z_1)^2\le1$. In both cases,

$$
f(x)+f(z)-2f(y)\ \ge\ 6\varepsilon^{-2} h^2+(x_1-z_1)^2. \tag{1}
$$

## A shell and the volume of possible endpoint differences

Let $n=2d$ and $F=\sum_{i=1}^{d} f(u^{(i)})$ on $T^d$, where $u^{(i)}\in T$ is block $i$. For independent uniform blocks in $T$, the variance of $F$ is $O(n\varepsilon^{-4})$. By Chebyshev, an interval of length $O(\sqrt n\,\varepsilon^{-2})$ contains at least $3/4$ of the probability mass. Given $0<w\le\sqrt n\,\varepsilon^{-2}$, partition that interval into at most $O(\sqrt n\,\varepsilon^{-2}/w)$ intervals of width at most $w$. Some shell $S=\{u\in T^d:F(u)\in I\}$ thus satisfies

$$
\mu(S)\gg (A-\varepsilon)^{n/2}\,w\varepsilon^2/\sqrt n.
\tag{2}
$$

For $x,y,z\in S$ with $x+z\equiv 2y\pmod{\mathbb Z^n}$, sum (1) over the blocks. Their difference $v=x-z$ belongs to the closed ellipsoid

$$
E_w=\left\{v:\sum_{i=1}^{d}\left[v_{2i-1}^2+
6\varepsilon^{-2}(v_{2i-1}+v_{2i})^2\right]\le 2w\right\}.
$$

Its volume, writing $V_n=\pi^{n/2}/\Gamma(n/2+1)$, is

$$
|E_w|=V_n (2w)^{n/2}(\varepsilon/\sqrt6)^{n/2}
     =V_n(2w\varepsilon/\sqrt6)^{n/2}. \tag{3}
$$

Indeed the change of variables on each block is $(u,v)\mapsto (u,\sqrt6(u+v)/\varepsilon)$. Projection modulo the integer lattice has Haar measure at most $|E_w|$, including when the projection overlaps itself.

## Random deletion and choice of parameters

Take independent uniform $a,b\in\mathbb T^n$ and select integers $j\in[1,N]$ such that $a+jb\in S$, using the canonical representatives in the unit cube. The expected number selected is $N\mu(S)$. For each integer progression $i<j<k$, the endpoint $a+ib$ and difference $(k-i)b$ are independent uniform torus points. In fact, conditioning on $b$ leaves the endpoint uniform, and multiplication by the nonzero integer $k-i$ preserves Haar measure. If the full progression is selected, its endpoint belongs to $S$ and its difference belongs to the projection of $E_w$. The probability is consequently at most $\mu(S)|E_w|$. There are at most $N^2/4$ such triples. Deleting one point from each surviving triple yields

$$
r_3(N)\ge N\mu(S)(1-N|E_w|/4).
$$

The width maximizing $w(1-(N/4)V_n(2w\varepsilon/\sqrt6)^{n/2})$ is

$$
w_* =\frac{\sqrt6}{2\varepsilon}\left(\frac{8}{N(n+2)V_n}\right)^{2/n}.
$$

At this choice the surviving factor is $n/(n+2)$. Stirling's formula gives $V_n^{-2/n}\asymp n$, so $w_*\asymp n\varepsilon^{-1}N^{-2/n}$. Take $n$ to be an even integer nearest $2\sqrt{\log N/\log(24/7)}$ and $\varepsilon=A/(n/2+1)$. Then $w_*\to0$, making (2) applicable. This choice of $\varepsilon$ maximizes $\varepsilon(A-\varepsilon)^{n/2}$, which is comparable to $A^{n/2}/n$. Equations (2)–(3) now give

$$
r_3(N)\gg N n^{-1/2} A^{n/2} N^{-2/n}.
$$

The exponent $\tfrac12n\log(24/7)+2\log N/n$ is minimized at the real value used to choose $n$. Rounding to the nearest even integer increases it by $O(1/n)$. Since $n^{-1/2}\asymp(\log N)^{-1/4}$, this proves the displayed estimate.
