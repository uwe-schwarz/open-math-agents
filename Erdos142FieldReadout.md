# Affine averaging of ternary digit embeddings

Let $q\ge5$ be prime, $A\subset\mathbb F_q$ with $a=|A|>0$ and $\alpha=a/q$. For fixed generators $g_1,\dots,g_d\in\mathbb F_q$ put $F(v)=\sum_i[v_i]g_i$ on $\mathbb F_3^d$, using integer lifts $[v_i]\in\{0,1,2\}$. Let $t$ be the largest number of generators in a sublist with distinct subset sums. Write $\Lambda(B)=\mathbb E_{v,h}\mathbf1_B(v-h)\mathbf1_B(v)\mathbf1_B(v+h)$, including $h=0$.

For independent uniform $u\in\mathbb F_q^\times$ and $s\in\mathbb F_q$ one has

$$\frac{\mathbb E_{u,s}\Lambda(F^{-1}(uA+s))}{\alpha^3}
=1+O\!\left(\alpha^{-2}(5/9)^{t/2}+a^{-1}\right).$$

The estimate is uniform in the generator list and in $A$. For instance, if $\alpha\to0$ and $t\ge(4+\epsilon)\log(1/\alpha)/\log(9/5)$ for fixed $\epsilon>0$, the expected count is $(1+o(1))\alpha^3$. If instead $t$ is small, maximality of a dissociated sublist places every $g_i$ in the span of its $t$ generators with coefficients in $\{-1,0,1\}$. Hence $F$ has image of size at most $(4d+1)^t$.

## The distribution of projected shapes

For independent uniform $v,h\in\mathbb F_3^d$, write $U=F(v-h)-F(v)$ and $V=F(v+h)-F(v)$. For every $\lambda,z\in\mathbb F_q$,

$$\mathbb P(V-\lambda U=z)\le (5/9)^t,\qquad \mathbb P(U=z)\le(5/9)^t.$$

Indeed each coordinate's coefficient in $V-\lambda U$ has the multiset of nine equally likely outcomes $0,0,0,\pm b,\pm c,\pm(b-c)$, where $b=1+\lambda$, $c=2-\lambda$. At least one of the roots is nonzero since $q\ne3$. If $\kappa=b-c\ne0$, group the outcomes into the pairs $(-\kappa,0),(0,\kappa),(-b,-c),(c,b)$ and a leftover zero. Each pair has separation $\kappa$. If $b=c\ne0$, take separation $b$ and use the pairs $(-b,0),(0,b),(-c,b-c),(c-b,c)$ with a leftover zero. Repetitions denote distinct outcomes. Conditional on this grouping, a coordinate has probability $8/9$ to supply an independent fair bit of fixed increment $\kappa$. On a dissociated $t$-sublist any realized subset of these bits has distinct weighted sums. Conditioning on all other coordinates and pair choices, the probability of any target is at most $2^{-m}$ for $m$ active bits. Averaging over $m$ gives $(5/9)^t$. For $U$, its one-coordinate multiset consists of $0$ three times, $\pm1$ twice each and $\pm2$ once each. Use the pairs $(-2,-1),(-1,0),(0,1),(1,2)$ with one remaining zero.

For each $\lambda$, let $n_\lambda$ count ordered triples $(x,y,z)\in A^3$ for which $x\ne y$ and $z-y=\lambda(x-y)$. Their sum is $a^2(a-1)$ and their average over $\lambda\in\mathbb F_q$ is $m=a^2(a-1)/q$. Then

$$\sum_\lambda (n_\lambda-m)^2\ll q^2 a^2.$$

To see this, put $P=A\times A\subset\mathbb F_q^2$ and $h_\ell=|\ell\cap P|$ for each affine line. The $q(q+1)$ counts have mean $b=a^2/q$ and $\sum_\ell(h_\ell-b)^2=qa^2-a^4/q$. This follows by counting incidences of single points and ordered pairs of distinct points. Two triples with the same shape give an ordered collinear triple of points of $P$ with its first two points distinct, so $\sum n_\lambda^2\le\sum_\ell h_\ell^3$. Expanding at $b$ and using $|h_\ell-b|\le q$ gives $\sum_\ell h_\ell^3\le a^6/q+O(q^2a^2)$ since $a\le q$. Subtract $qm^2$ to obtain the estimate.

Write $\pi_\lambda=\mathbb P(U\ne0,V/U=\lambda)$ and $p_0=\mathbb P(U=0)$. Conditional on $U\ne0$ and shape $\lambda$, the inverse affine transformation maps the first two distinct points to a uniform ordered pair of distinct field elements. The chance that all three images belong to $A$ is $n_\lambda/(q(q-1))$. The contribution of $U=0$ lies between zero and $\alpha p_0$. Since $\max_\lambda\pi_\lambda,p_0\le(5/9)^t$, Cauchy–Schwarz gives $|\sum_\lambda\pi_\lambda(n_\lambda-m)|\ll qa(5/9)^{t/2}$. Substitution proves the result.

Thus uniform final affine averaging gives random-sized progression counts even when $A$ is an exact cyclic maximizer with no nonconstant three-term progression. The result allows the preceding choice of generators to depend on $A$. It leaves open generator and translation weights that avoid this final uniform averaging.

## Average counts at prescribed small integer defects

For $B\subset[0,q)\cap\mathbb Z$ let $T_h(B)=q^{-2}\#\{x,y,z\in B:x+z-2y=h\}$ with ordinary integer equality. If $a/q^{3/4}\to\infty$, then uniformly for nonzero integers $|h|=o(q)$,

$$\mathbb E_{u,s} T_h([uA+s])=(1/2+o(1))\alpha^3.$$

Here $[uA+s]$ denotes the ordinary representatives. For any $x\ne y$ with shape $\lambda\ne-1$, exactly one dilation sends the modular defect to $h$, and the offset from the center to the first endpoint then equals $h/(1+\lambda)$ modulo $q$. The mean probability over translation that the three representatives have ordinary defect $h$ is some $w_h(h/(1+\lambda))\in[0,1]$. On averaging over a uniform offset $v$ this probability is $1/2+O((|h|+1)/q)$: at $h=0$ it counts pairs of ordinary endpoints with the same parity, and changing $h$ by one changes $O(q)$ boundary pairs among the $q^2$ possible centers and offsets. As $\lambda$ ranges away from $-1$, its offset ranges through the nonzero residues. Replacing $n_\lambda$ by $m$ changes the sum by at most $\sum|n_\lambda-m|\ll q^{3/2}a=o(a^3)$. The triples $x=y$ contribute at most $a^2/(q^2(q-1))$. This proves the formula.

Consequently for any prespecified probability distribution on such nonzero defects there is an affine image of $A$ with its average ordinary defect count at least $(1/2-o(1))\alpha^3$. One may take $A$ to be an exact maximum progression-free subset of the prime cyclic group. Such a set is at least as large as a maximizing integer set in $[0,\lfloor q/2\rfloor)$, hence has size $q^{1-o(1)}$ by Behrend's lower bound and at least one third of the integer extremum for $[0,q)$ by subadditivity. All its affine images are progression-free in the integers.

## Simultaneous obstruction for all small defects

Write $L=\log(N/r_3(N))$. For every sufficiently large $N$, there is an integer progression-free $X\subset[0,N)$ with

$$|X|\ge r_3(N)\exp[-O(\sqrt L)]$$

such that every integer $1\le|h|\le N\exp[-L-o(L)]$ in the range specified below satisfies

$$N^{-2}\#\{x,y,z\in X:x+z-2y=h\}\ge\exp[-4L-o(L)].$$

The estimate holds for all these defects for a single $X$. At $h=0$ the count is exactly $|X|/N^2$.

Set $H=\lceil\exp(L+L^{3/4})\rceil$, take a prime $q$ between $N/(5H)$ and $N/(2H)$, and choose a maximum integer progression-free $P\subset[0,H)$. Behrend's lower bound gives $|P|\ge H\exp[-O(\sqrt L)]$ and $L=O(\sqrt{\log N})$, so such a prime exists for large $N$ by Bertrand's postulate. At each $j\in P$ independently choose a random affine image $B_j$ of the same maximum cyclic progression-free set in $\mathbb F_q$, of density $\beta$. By partitioning the original interval into subintervals of length $\lfloor q/2\rfloor$ we have $\beta\gg e^{-L}$. In particular $\beta q\gg q^{3/4}$.

Put $X=\bigcup_{j\in P}(2qj+[B_j])$. Any ordinary midpoint equation forces its high-digit defect to vanish, since its low-digit defect has absolute value at most $2q-2$. The three high digits then coincide, and the progression-freeness of $B_j$ gives a constant triple. The cardinality is $|P|\beta q\gg r_3(N)\exp[-O(\sqrt L)]$.

For each $1\le |h|\le q/2$, the expected unnormalized integer defect count within each block is at least $c\beta^3 q^2$ by the preceding incidence proof, uniformly in $h$. In that proof one only needs a constant lower bound for the unwrapping probability here. For uniform center $y$ and first endpoint $x$, the condition is $0\le 2y-x+h<q$. For example one can restrict $y$ to an interval of width $q/8$ centered at $(q-h)/2$ and $x$ to an interval of width $q/4$ centered at $q/2$. The range $|h|\le q/2$ keeps these intervals inside the chart. The error term from replacing $n_\lambda$ by its mean remains uniform. Each block count is at most $\beta^2q^2$, by specifying the center and one endpoint. A multiplicative Chernoff bound for the independent counts divided by $\beta^2q^2$ shows that, for any chosen $h$, the chance the sum falls below $c|P|\beta^3q^2/2$ is at most $\exp(-c'|P|\beta)$.

The quasipolynomial Roth upper bound gives $\log\log N=o(L^{3/4})$, while $|P|\beta\gg\exp(L^{3/4}-O(\sqrt L))$. Thus a union bound over the $q$ possible nonzero defects leaves a realization for which all counts are at least $c|P|\beta^3q^2/2$. Dividing by $N^2$, using $q\gg N/H$, proves the lower bound $\exp[-4L-L^{3/4}-O(\sqrt L)]$. Its range extends to $q/2\gg N\exp[-L-L^{3/4}]$. The growth estimate for $L$ follows, for example, from [Bloom and Sisask](https://arxiv.org/abs/2309.02353).

This result applies to the complete shifted progression count. It leaves open an argument restricting the common differences as well as the defects, or a theorem using the exact cardinality of an integer maximizer.
