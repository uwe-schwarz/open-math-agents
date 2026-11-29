# Couplings with uniform endpoints on an interval extremizer

Fix $k\ge3$, a positive integer $N$, and a nonempty $k$-progression-free set $A\subset[0,N)$. Write $a=|A|$ and $R=r_k(N)$. There is a joint distribution on $X,Y\in A$ with both endpoints uniform on $A$ and
\[
    \sum_s \Pr(X+Y=s)^2 \le \frac{131072}{N}\left(\frac Ra\right)^2.
\]
Thus if $a\ge cR$, two independent draws of the pair have the same sum with probability at most $131072/(c^2N)$. An equal-weight mixture of $N$ involutions realizes the distribution. [Verified construction, theorem `diffuse`](Erdos142SumCoupling.lean)

## Construction

Given a nonnegative cost $f$ on $A+A$, choose a pair with the lowest cost among the remaining sites, allowing a site to pair with itself. Match its endpoints, discard them from the pool, and repeat. The resulting involution $\sigma$ satisfies
\[
    \min\{f(x+\sigma x),f(y+\sigma y)\}\le f(x+y).
\]
Indeed one endpoint was still available when the other was matched. For $B_t=\{x:f(x+\sigma x)\ge t\}$, it follows that $B_t+B_t\subset\{s:f(s)\ge t\}$. The midpoint-preserving compression of progression-free sets therefore gives
\[
   |B_t|\le 2r_k(32|\{s\in A+A:f(s)\ge t\}|).
\]
At the thresholds $t_j=\tau(7/4)^j$, the bound $32\sum_s f(s)^2\le N\tau^2$ and the digit inequality $2^j r_k(m)\le r_k(3^jm)$ imply $|B_{t_j}|\le 2^{1-j}R$. Summing the contributions from all levels gives $\sum_x f(x+\sigma x)\le\tau(a+28R)$. [Midpoint compression](Erdos142SumsetModel.lean) · [Greedy matching and cost estimate](Erdos142SumCoupling.lean)

Use the cumulative histogram of earlier matched sums as the next cost. Let $E_j$ be the squared norm of the histogram after $j$ involutions. Its inner product with the next histogram is the cost of that matching. Each new histogram has mass $a$ and squared norm at most $a^2$. Taking $\tau=1024R(N+j)/N$ gives by induction $NE_j\le32768R^2(N+j)^2$. After $N$ rounds the histogram has mass $Na$. Normalizing it gives the stated collision bound.

## Fourier coefficients and restricted sums

Let $\widehat\mu(u)=a^{-1}\sum_{x\in A}\exp(-2\pi iux/p)$, with $p\ge2N$. The construction gives the simultaneous bound
\[
 \sum_{u\bmod p}\big(2|\widehat\mu(u)|^2-1\big)_+^2
  \le 131072\,\frac pN\left(\frac Ra\right)^2 .
\]
For each frequency rotate the endpoint phases $U,V$ by the same scalar of modulus one to make both means real and nonnegative. The pointwise inequality $(\Re U+\Re V)^2\le 2+2\Re(UV)$ follows from $|U|=|V|=1$. Taking expectations bounds the positive excess by the magnitude of the Fourier coefficient of the coupled sum at that frequency. Summing the squares and applying Parseval proves the estimate. In particular, for $p\le4N$, $a\ge cR$, and $\eta>1/\sqrt2$, there are at most $524288/[c^2(2\eta^2-1)^2]$ frequencies with bias exceeding $\eta$. [Lean proof, theorem **excess**](Erdos142ExtremalSpectrum.lean)

There is a related inequality with two prescribed supports. For finite $B,D,E\subset\mathbb Z$, let $P$ count pairs $(w,x)\in B\times A$ with $w+x\in D$ and let $Q$ count pairs with $w-x\in E$. Then
\[
 N(P+Q-|B|a)_+^2\le32(a+28R)^2|B|\,|D|\,|E|.
\]
For each integer sum $s$ set $f(s)=\min(|B|,\#\{(d,e)\in D\times E:d-e=s\})$. If $x,\sigma x$ are paired, every $w$ counted by both $w+x\in D$ and $w-\sigma x\in E$ contributes a representation of $x+\sigma x$ as $d-e$. The combined excess is at most $\sum_x f(x+\sigma x)$, since $\sigma$ permutes $A$. Now $\sum_s f(s)^2\le |B||D||E|$. The matching cost inequality gives the result, including when either support misses some of the pairs. [Finite bounds for prescribed supports](Erdos142RestrictedTriangle.lean)

## Entropy of independent sums

Embed $A$ in $\mathbb Z/p\mathbb Z$ for $2N\le p\le4N$. Here $H$ denotes Shannon entropy with natural logarithms. Write $D=\log(p/a)$ and $C=\log(524288/c^2)$ when $a\ge cR$. The coupled sum has $H(X+Y)\ge\log p-C$, since Shannon entropy dominates collision entropy and the embedding preserves all integer sums. For any independent $W$, put $U=X+W$ and $V=Y-W$. Subadditivity and conditioning give
\[
 H(U)+H(V)\ge H(U,V)=H(X+Y)+H(U\mid X+Y)\ge H(X+Y)+H(W).
\]
For the last inequality, further condition on $X,Y$. This is the entropic triangle argument for dependent endpoints. [Green, Manners and Tao, Lemma 1.1](https://arxiv.org/pdf/2306.13403)

Let $X_1,X_2$ be independent uniform points of $A$. Taking $W$ uniform on $A$ yields
\[
 [H(X_1+X_2)-\log a]+[H(X_1-X_2)-\log a]\ge D-C.
\]
Applying the same triangle argument to the independent endpoints $X_1,-X_2$ and a fresh uniform $W\in A$ gives $H(X_1-X_2)\le 2H(X_1+X_2)-\log a$. In particular the entropy gain for the ordinary independent sum is at least $(D-C)/3$.

For a random walk, take $W$ independent of both the coupled pair and the fresh independent increments $X_1,X_2$. The two marginals $U,V$ have the laws of $W+X_1,W-X_2$. Since independent addition increases entropy, $H(W+X_1-X_2)$ dominates both of their entropies. Writing $d(W)=\log p-H(W)$ gives
\[
 d(W+X_1-X_2)\le \tfrac12(d(W)+C).
\]
Starting uniformly on $A$, after $j$ independent difference increments the entropy deficit is at most $C+2^{-j}D$. The entropy deductions here are mathematical corollaries of the kernel-checked coupling. They give no estimate yet for the exceptional lengths at which $r_k(2N)/(2r_k(N))$ might have a fixed deficit.

## Arbitrary weights on an extremizer

Let $\mu$ be uniform on $A$, with $|A|\ge c r_k(N)$ and $2N\le p\le4N$ prime as above. For every probability law $\nu$ on $A$, write $t=D_{\rm KL}(\nu\Vert\mu)$ and $\gamma=1/\lceil\log_2 k\rceil$. There is a coupling $(X,Y)$ with both marginals $\nu$ such that
\[
       \log p-H(X+Y)\le t+O_{k,c}\big((1+t)^\gamma\big).
       \tag{1}
\]
The coefficient of $t$ is one. In particular, a loss of $t$ in the input entropy costs at most $t+O_{k,c}((1+t)^\gamma)$ in the output entropy.

First suppose $\nu$ is uniform on $B\subset A$, with $b=|B|>0$. Take the least $M$ for which $r_k(M)\ge b$. Adding one site to an interval increases its extremum by at most one, so $r_k(M)=b$. The matching construction above only uses $b\le r_k(M)$ in its final energy estimate. It therefore gives a coupled sum on $B$ with collision probability at most $131072/M$, including for sets $B$ with diameter larger than $M$. The padded digit product and Rankin's lower bound give
\[
 \frac{r_k(M)}{r_k(N)}
 \le C_k\frac MN\exp\!\big(C_k(\log(2N/M))^\gamma\big).
\]
With $t_B=\log(a/b)$ and $L=\log(p/M)$, this implies $L\le t_B+O_{k,c}(1+L^\gamma)$. Since $\gamma<1$, first $L=O_{k,c}(1+t_B)$ and then $L\le t_B+O_{k,c}((1+t_B)^\gamma)$. The entropy bound follows from the collision probability. [Sum coupling](Erdos142SumCoupling.lean) · [Padded-product estimate](Erdos142CapSpread.md)

For general $\nu$, list its masses in decreasing order $w_1\ge\cdots\ge w_a\ge w_{a+1}=0$. Select $J=j$ with probability $j(w_j-w_{j+1})$, then select a uniform rank $I$ in $[1,J]$. The rank $I$ has distribution $(w_i)$. For $0<s<1$, the variational bound for relative entropy gives
\[
 s\,\mathbb E\log(a/J)\le s\,\mathbb E\log(a/I)
 \le t+\log\!\left(\frac1a\sum_{i=1}^a(a/i)^s\right)
 \le t+\log\frac1{1-s}.
\]
The final estimate follows by integrating $x^{-s}$ on $[0,1]$. Choose $s=1-1/(t+2)$. This bounds $\mathbb E\log(a/J)$ by $t+O(\log(2+t))$. Couple within each of the selected prefixes and mix the couplings with these same weights. Entropy is concave, as is $u\mapsto(1+u)^\gamma$. This proves (1), since $\log(2+t)=O_k((1+t)^\gamma)$.

Write $d(W)=\log p-H(W)$. For $W$ independent of $(X,Y)$, the entropy inequality from the preceding section now gives
\[
 d(W+X)+d(W-Y)\le d(W)+t+O_{k,c}((1+t)^\gamma).
\]
In particular, if $X_1,X_2$ are independent with law $\nu$, then
\[
 [H(X_1+X_2)-H(X_1)]+[H(X_1-X_2)-H(X_1)]
       \ge D-O_{k,c}((1+t)^\gamma).
\]
The $t$ terms cancel because $H(X_1)=\log a-t$. For a law symmetric about a point of the prime group, the two gains are equal. This includes the uniform law on each nonempty intersection $A\cap(s-A)$.

## Mixing of ordinary independent sums

Let $d_{i,j}$ denote the entropy deficit of the sum of $i$ independent samples from $\mu$ minus $j$ further independent samples. For $m\ge1$, the difference-walk estimate above gives $d_{m,m}\le C+2^{1-m}D$, starting with one positive sample and applying the first negative increment before $m-1$ difference increments. If $U,V$ are independent $m$-fold sums and $Z$ an independent $s$-fold sum, then
\[
 H(U-V)\le H(U+Z)+H(V+Z)-H(Z).
\]
Indeed $(U+Z)-(V+Z)=U-V$, and conditioning further on $(U,V)$ leaves entropy $H(Z)$ in $U+Z$. Consequently
\[
             d_{s+m,0}\le \tfrac12(d_{s,0}+d_{m,m}).
\]
Choose $m=1+\lceil\log_2(2+D)\rceil$. Starting with $s=1$ and applying this inequality $m$ times gives $d_{1+m^2,0}\le C+2$. Thus a sum of $O((\log(2+D))^2)$ ordinary independent samples has bounded deficit. An equal number of positive and negative samples needs only $O(\log(2+D))$ of each sign.

For sufficiently large $p$ this also gives mixing in total variation. Write $Q$ for the coupled sum law on $A$ and $K=524288/c^2$, so its density relative to Haar has squared norm at most $K$. Every nonzero character of the prime group takes each $p$th root of unity once. If $p\ge8K$, any angular arc of normalized length $1/(8K)$ has Haar mass at most $1/(4K)$ and $Q$-mass at most $1/2$. Applying this at the argument of $\widehat Q(\xi)$ yields $|\widehat Q(\xi)|\le1-c_K$ for $\xi\ne0$. For the coupled variables $X,Y$, Cauchy–Schwarz on the centered variables $\chi(X),\chi(Y)$ gives
\[
    |\widehat Q(\xi)-\widehat\mu(\xi)^2|\le1-|\widehat\mu(\xi)|^2 .
\]
Hence $\sup_{\xi\ne0}|\widehat\mu(\xi)|\le\rho_c<1$.

For a density $f$ of entropy deficit at most $C+2$, its mass above height $T>1$ is at most $(C+2+1/e)/\log T$, since $z\log z\ge-1/e$. The part below $T$ has $L^2$ norm at most $\sqrt T$. Parseval shows that $u$ more independent steps reduce the $L^2$ distance of this part from its mean to at most $\rho_c^u\sqrt T$. Taking $\log T=O_c(1/\varepsilon)$ sufficiently large gives total variation at most $\varepsilon$ after
\[
 O_c\big((\log(2+D))^2+1/\varepsilon\big)
\]
ordinary samples, for $0<\varepsilon<1/2$. For the difference walk the corresponding count of steps is $O_c(\log(2+D)+1/\varepsilon)$. If $f$ is within total variation $\varepsilon$ of Haar, $g=\min(f,1)$ has mean at least $1-\varepsilon$. The inequality $g(y)g(x-y)\ge g(y)+g(x-y)-1$ then gives $(f*f)(x)\ge1-2\varepsilon$ for every site $x$, using normalized Haar convolution. Doubling the number of steps therefore gives a uniform lower bound on every representation probability.

## Transport to the extrapolated point

There is also a uniform-marginal coupling for which the point one step beyond the pair has entropy close to full. With $2N\le p\le4N$ prime, $a=|A|>0$ and $D=\log(p/a)$, the finite bound is
\[
 \log p-H(2X-Y)\le \log513+2\log(1+D)+1+2r_k(N)/a .
\]
Here $X,Y$ both have the uniform law on the original cap. The bound holds for every $k\ge3$. When $k=3$, the extrapolate can belong to $A$ only on the diagonal $X=Y$, by the embedding into the prime group. [Lean entropy theorem](Erdos142EndpointEntropy.lean)

The compression argument can protect either endpoint of a prospective three-term progression. For a finite $B\subset A$, list the residue outputs $2y-z$ with $y,z\in B$. Remove $x$ whenever a different listed residue can round close enough to $x$ to create a false midpoint equality. A dilation exists that leaves at least half the points and gives an injective midpoint-reflecting chart of length $32|2\cdot B-B|$, where $2\cdot B$ means the pointwise dilation. Consequently $|B|\le 2r_k(32|2\cdot B-B|)$. For a forbidden set $T$, use the bipartite graph of pairs with $2x-y\notin T$. If $U$ is any set of left vertices and $V$ is its right neighborhood, every extrapolate from two points of $U\setminus V$ lies in $T$. Hall's theorem gives a partial matching missing at most $2r_k(32|T|)$ sites on each side. [Endpoint compression and matching](Erdos142EndpointModel.lean)

Fix an integer $t\ge1$. In each of $p$ rounds, exclude residues whose accumulated number of matched pairs is at least $ta$. There are at most $\lfloor p/t\rfloor$ such residues. Each round adds at most $a$ to an individual count. Dividing all counts by $pa$ yields a partial coupling whose extrapolate law is at most $(t+1)/p$ at every residue. Its missing mass is at most $2r_k(32\lfloor p/t\rfloor)/a$. Fill the remaining row and column masses by their independent product, normalized by the total missing mass. This residual assigns at most $1/a$ to each extrapolate because for fixed $x,d$, the equation $2x-y=d$ has at most one possible $y$. [Finite simultaneous capacity and completion](Erdos142BoundedTransport.lean)

Take $t=128\cdot3^j$. Ternary packing bounds the missing mass by $2^{1-j}r_k(N)/a$. If the two output submeasures have masses $u(d),v(d)$ at a residue, the inequality $u\log(1+v/u)\le v$ bounds the entropy cost of combining them. Summing gives a total deficit at most $\log(t+1)+1+(2^{1-j}r_k(N)/a)D$. Choosing the least $j$ such that $2^j\ge1+D$ proves the displayed bound.
