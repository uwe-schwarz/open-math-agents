# A bounded-degree progression hypergraph at Behrend density

For every fixed \(k\ge3\) there are constants \(D_k,C_k,c_k>0\) with the following property. For every sufficiently large \(N\) there is a set
\[
 B\subset\{0,\ldots,N-1\},\qquad |B|\ge N\exp(-C_k\sqrt{\log N}),
\]
on which the hypergraph of **all** nonconstant \(k\)-term arithmetic progressions has vertex degree at most \(D_k\). Its pair graph has edge expansion at least \(c_k\). In particular removing \(o(|B|)\) vertices cannot leave only components of size \(o(|B|)\). The construction uses the finite quotient expansion of \(\mathrm{SL}_3(\mathbb Z)\) and a quadratic identity which allows each intended pair of labels to give exactly one progression.

## A transitive expander on digit vectors

Put \(b=2^d,\ q=b^d\). Let \(X\) be the vectors of three residues modulo \(q\) with at least one odd coordinate, so \(|X|=7q^3/8\). Represent every vector as \(3d\) digits in \(\{0,\ldots,b-1\}\), starting with the least significant digit in each of the three coordinates.

Include the identity in the generating list. Its other fixed integer generators are the coordinate swaps \(S_{ij}\) and the matrices \(S_{ij}(I+E_{ij})\), for \(i\ne j\). All are symmetric unimodular matrices with nonnegative entries and row sums at most two. A swap times the corresponding second generator gives \(I+E_{ij}\). The undirected graph on \(X\) for these permutations has expansion bounded below independently of \(d\). Indeed the elementary shears and their inverses generate \(\mathrm{SL}_3(\mathbb Z)\), and their images act transitively on \(X\). Over the local ring \(\mathbb Z/q\mathbb Z\), one coordinate of a primitive vector is a unit. Elementary row operations move a unit into the first position, clear the other positions and multiply the first by its inverse using a diagonal determinant-one elementary product. All elementary operations lift from the residue ring. The congruence expansion theorem for the fixed elementary generators therefore gives a uniform gap on the orthogonal complement of the constants in \(\ell^2(X)\), by viewing a transitive permutation representation inside the regular representation of the finite quotient. Replacing each shear by a word of length two in the displayed generators preserves a positive boundary constant. [Kassabov and Nikolov, *Universal lattices and Property \(\tau\)*](https://arxiv.org/abs/math/0502112)

Write \(T_U x\) for the representative digit vector after a generator \(U\), and use \(U\) also for its action on the three coordinates separately at each digit position. Then
\[
 T_U x=Ux+w_U(x)
\]
over the ordinary integers. For each lane and position, the corresponding entry of \(w_U(x)\) is the previous carry minus \(b\) times the new carry. The initial incoming carry is zero, and every carry is zero or one since \(2(b-1)+1<2b\). This includes the final outgoing bit when reducing modulo \(q\). The carry code \(K_U(x)\) is the ordinary integer with these \(3d\) bits as ternary digits. Equal codes determine equal correction vectors. The set of all such codes is three-progression-free, as the base-three midpoint equation has no carries in binary digits. Its largest member is less than \(3^{3d}\).

## Primary vertices and intermediate points

Let \(m\) be the number of fixed generators. Take a graph with root \(o\) and one triangle \(o,u_i,v_i,o\) for each generator. Label both root edges by identity transports and the oriented chord \(u_i v_i\) by the \(i\)-th generator. Orient the root edges arbitrarily. The degree and all dimensions depending on this template are fixed. Assign each template vertex \(u\) a positive integer \(c_u\). Choose these finitely many integers so that for every edge \(e=(u,v)\) with matrix \(U\), and every \(1\le j<k-1\), the real matrix
\[
 (k-1-j)c_u I+jc_v U
\]
is invertible. This is possible one integer at a time, since each matrix has finitely many eigenvalues and each constraint excludes only finitely many ratios.

Put \(s=k-1\). Associate an integer vector \(P_u(x)\) to \(u,x\) as follows. Its template coordinates are the unit vector \(e_u\). Its \(3d\) data coordinates are \(c_u x\). It has a private coordinate for each template vertex, taking value \(\|x\|^2\) at its own template vertex and zero elsewhere. Two more coordinates, for the carry and the energy, are reserved for each directed template edge.

Fix one edge \(u v\), with transport \(U\), and put \(a=(s-1)c_u,\ h=c_v\). In this edge's carry coordinate put \(K_U(x)\) on the source role and zero everywhere else. Define
\[
\begin{aligned}
 F(x,w)&=ah\|Ux\|^2+a^2 x^\top Ux
       +2a\big(a\,w^\top x+h\,w^\top Ux\big)+ah\|w\|^2,\\
 G(y)&=ah\|y\|^2+h^2 y^\top Uy,\\
 H(z,w)&=z^\top Uz+2a\, w^\top z .
\end{aligned}
\]
In this edge's energy coordinate put \(F(x,w_U(x))\) at the source role, \((s-1)G(y)\) at the target, and zero elsewhere. Every \(P_u(x)\) is thereby defined in all coordinates.

The sites are the primary vectors \(sP_u(x)\) and all intermediate vectors
\[
 Q_{e,j}(x)=(s-j)P_u(x)+jP_v(T_Ux),\qquad 1\le j<s.
\]
Thus every \(x,e\) gives a \(k\)-term progression between the two primary vertices for this matched pair. The following checks show that these are all the nonconstant progressions.

1. The template coordinates are \(se_u\) on primary sites and \((s-j)e_u+je_v\) on intermediate sites. Each coordinate is an integer between 0 and \(s\), and their sum is \(s\). If a nonconstant progression of \(s+1\) tags occurs, a changing coordinate must traverse all the integers from zero to \(s\), up to reversal. One endpoint is \(se_v\), and each coordinate of the opposite endpoint must be divisible by \(s\). Thus that endpoint is \(se_u\), \(u\ne v\), and the intermediate tags require the edge \(uv\). A constant tag identifies a single primary or a single intermediate type. [Lean proof of the integer simplex line classification](Erdos142SparseExpander.lean)
2. Within a primary type, the data coordinates force the initial three digit vectors to satisfy the midpoint equation. The private squared norm then forces them to coincide, by the parallelogram identity. A vector progression with its first two sites equal is constant.
3. Within an intermediate type, the carry coordinates equal \((s-j)K_U(x)\). Their midpoint equation makes the first three carry codes equal. Their correction vector \(w\) is now fixed. The data coordinates are \(((s-j)c_u I+jc_v U)x+jc_v w\). Invertibility forces a midpoint equation on the first three \(x\)'s, and the source private coordinate supplies the same equation on \((s-j)\|x\|^2\). Thus the first three vectors coincide. The same carry and data recovery proves injectivity within each intermediate type.
4. It remains to check a progression between primary sites \(sP_u(x)\) and \(sP_v(y)\). Reverse if necessary to use the edge orientation. Its first intermediate vector has to be \(Q_{e,1}(z_0)\) for some \(z_0\). Equality of the carry coordinates gives \(w_U(x)=w_U(z_0)=w\). Equality of the data coordinates fixes \(z=ax+hy=az_0+hT_Uz_0\). For every \(x,y,w\), symmetry of \(U\) gives the exact identity
   \[
    F(x,w)+G(y)-H(ax+hy,w)=ah\|y-Ux-w\|^2 .
   \]
   The energy coordinate at \(Q_{e,1}(z_0)\) equals \((s-1)H(z,w)\), by the identity at the intended pair. Equality of the actual and intended energy coordinates therefore forces \(y=Ux+w=T_Ux\). The endpoints of a vector progression determine every intermediate site. Thus the progression is the one supplied by this matched pair. [Lean proof of the energy identity and endpoint uniqueness](Erdos142SparseExpander.lean)

## Embedding into one integer interval

All template entries are bounded in terms of \(k\) and the fixed choices. Each data coordinate has size \(O_k(b)\), each norm or energy coordinate has absolute value \(O_k(db^2)\), and each carry coordinate has size \(O_k(3^{3d})\). Add a common translation in every signed coordinate as necessary to make all digits nonnegative. Choose mixed radices strictly greater than twice the largest translated digit in the corresponding coordinate. Then a midpoint equation among encoded integers is equivalent to the coordinatewise midpoint equation, by reducing modulo the first radix and inducting through the coordinates. Coordinatewise vector progressions encode genuine integer progressions as well. Reversing their order if necessary makes their common difference positive.

There are \(3d\) data coordinates and constantly many other coordinates. Thus, for some fixed integer \(C\) and every \(d\ge1\), the sites fit in an interval of length \(2^{3d^2+Cd}\), and their number is exactly \((|V|+(k-2)|E|)\,7\cdot2^{3d^2}/8\), where \(V,E\) are the template's vertices and edges. Given large \(N\), take the largest \(d\) with \(3d^2+Cd\le\log_2 N\). The difference \(\log_2 N-3d^2\) is \(O_k(d)\), proving the stated density at every length.

## Expansion and the remaining threshold

A primary site lies in one progression per incident template edge, and an intermediate site lies in one. To see expansion, keep the adjacent pairs along each intended progression. Group sites into connected clusters indexed by \(x\in X\), retaining the lifts of all primary vertices with this label and all sites of their two identity paths per triangle. Assign the interior of each chord path to its initial cluster. Cluster sizes are bounded by a fixed constant. Contracting them recovers the Schreier edges \(x,T_{U_i}x\). This graph has bounded degree and uniform expansion. For any cut in the uncontracted graph, every partially split cluster contributes an internal crossing. If their number is small compared to the smaller side, most of that side consists of whole clusters, and expansion in the contracted graph forces proportionally many crossing edges even after removing those incident to the partially split clusters. This proves a uniform positive expansion constant. The progression pair graph contains all the adjacent pairs just used. Erasing one original site can destroy only boundedly many progressions and therefore only boundedly many of these pair edges. Uniform expansion rules out deletion of a vanishing fraction of sites leaving only components of vanishing relative size.

Consequently full logarithmic dimension and bounded average degree, even at a density of the form \(\exp(-C_k\sqrt{\log N})\), allow a linear-sized expanding arithmetic component. The exact description of the progressions also makes the maximum *inside this construction* transparent. For \(k\ge3\), if \(Y\) is the set of selected primary vertices, each matched edge with both ends in \(Y\) requires losing one of its own private intermediate sites. Hence
\[
 r_k(B)=(k-2)|E||X|+\max_Y\bigl(|Y|-e_{\rm prim}(Y)\bigr)
       =(k-2)|E||X|+\alpha(G_{\rm prim}),
\]
where \(G_{\rm prim}\) is the bounded-degree graph on the primary vertices. The last equality follows by deleting a vertex incident to an edge of \(Y\), which never decreases \(|Y|-e_{\rm prim}(Y)\). For this triangle template the remaining graph maximum is \(m|X|+\alpha(G_X)\), where \(G_X\) is the Schreier graph of the generators and a loop excludes its own vertex. For a selected root set \(Y\subset X\), the residual \(u_i,v_i\) vertices form a partially retained matching. Their joint maximum is \(|X\setminus Y|+|\{x\notin Y:T_{U_i}x\in Y\}|\). Summing and adding \(|Y|\) gives \(m|X|+|Y|-\sum_i|\{x\in Y:T_{U_i}x\in Y\}|\). As above its maximum is \(m|X|+\alpha(G_X)\).

The identity in the list supplies a loop at every site, giving \(\alpha(G_X)=0\). In particular this expanding example has an explicit local maximum
\[
 r_k(B)=m(3k-5)|X|,\qquad |B|=\bigl(1+m(3k-4)\bigr)|X|.
\]
The chosen outer width can be made explicitly loose. Take \(C\) in \(3d^2+Cd\) larger than the constant furnished by the size calculation and sufficiently large compared with a Behrend lower-bound coefficient. Then \(\log(N/|B|)\ge (C\log 2)d-O_k(1)\), whereas \(\sqrt{\log N}\le(\sqrt{3\log 2}+o(1))d\). The resulting particular family satisfies \(|B|=o(r_3(N))\), hence also \(|B|=o(r_k(N))\). Whether another set with the same expansion and sparsity properties can exceed \((1+\epsilon)r_k(N)\) remains open. [Verified three-term lower bound](Erdos142PlanarResult.lean) An all-length separator theorem restricted to potentially extremal sets would require information beyond this density and degree profile.

## Two expanding arithmetic examples with different local extrema

Omit the identity generator and use \(b=3^d,\ q=b^d\). Let \(X\) consist of the primitive three-vectors modulo \(q\), so \(|X|=(1-3^{-3})q^3\). Write \(\Gamma\) for the group generated by the swaps and the symmetric matrices \(S_{ij}(I+E_{ij})\) above. Each chosen generator has determinant \(-1\). Their even words contain every elementary shear and generate \(\mathrm{SL}_3(\mathbb Z)\).

Put \(H=\mathrm{GL}_3(\mathbb F_2)\), of cardinality 168, and take any order-two subgroup \(K\le H\). The following two finite permutation actions have the same number \(n=168|X|\) of sites.
\[
 \begin{aligned}
 Y_1&=X\times H,&\quad A\cdot(x,h)&=(Ax,\bar A h),\\
 Y_2&=X\times\{-1,1\}\times H/K,&
 A\cdot(x,\eta,hK)&=(Ax,\det(A)\eta,\bar A hK).
 \end{aligned}
\]
Here \(\bar A\) denotes reduction modulo two. The simultaneous images of the elementary shears generate the direct product \(\mathrm{SL}_3(\mathbb Z/q)\times H\). Indeed the Chinese remainder theorem allows a shear with arbitrary coefficient in either factor and coefficient zero in the other. Elementary operations generate the two factors. The even subgroup therefore acts transitively on \(Y_1\) and on each sign half of \(Y_2\). It has a uniform gap for the fixed elementary generators on the orthogonal complement of its invariant functions, by congruence expansion at modulus \(2q\). [Kassabov and Nikolov](https://arxiv.org/abs/math/0502112)

Let \(P\) be the symmetric averaging operator for the generators and their inverses. The two-step walk contains every elementary generator and its inverse with fixed positive weight, so its Dirichlet form dominates a fixed multiple of the elementary walk's form. On \(Y_1\) this gives \(\|P\|_{\ell^2_0}\le1-c\) for some fixed \(c>0\), including the negative end of the spectrum. On \(Y_2\) the same holds on functions orthogonal to both sign-half indicators. The constant and sign functions have eigenvalues \(1,-1\), respectively. Thus both graphs expand. The second is bipartite and any single generator matches its two halves perfectly. Its independence number is exactly \(n/2\). In the first, if a loop-free independent subset has density \(\theta\), then
\[
 0=\langle 1_S,P1_S\rangle
 \ge\theta^2-(1-c)\theta(1-\theta).
\]
Its independence number is at most \(n(1-c)/(2-c)\).

Nevertheless the two graphs have asymptotically the same distributions of marked rooted neighborhoods at radius \(c_0\log n\) for some fixed \(c_0>0\). If a word \(W\) in the generators and inverses is the identity over the integers, it acts trivially in both actions. Otherwise \(W-I\) has a nonzero coefficient of absolute value at most \(C^\ell\) for \(\ell\ge1\) the word length. A primitive vector fixed modulo \(q\) solves one nonzero linear equation in three residues. Holding two inputs fixed, the remaining input has at most \(\gcd(q,a)\le |a|\) solutions, where \(a\ne0\) is that coefficient. Thus the fixed proportion is \(O(C^\ell/q)\). A union bound over the words of length at most \(2T+1\) gives an exceptional root fraction \(O(C_1^{2T+1}/q)\). Outside it the marked radius-\(T\) ball is the ball in the Cayley graph of \(\Gamma\). Taking \(T=c_0\log n\) makes the exceptional probability a negative power of \(n\).

Both actions convert to integer AP hypergraphs by the preceding construction. Encode the finite label on 168 sites by one further digit, extend the symmetric real matrix by the identity on that digit, and include the actual difference between the new label and the old label in the carry code. The difference is bounded by 167 and admits an injective fixed-length binary code. Appending its bits to the other ternary digits keeps the code three-progression-free. The quadratic energy identity permits this known correction on every matched pair. All template roles and all output cardinalities are identical, and the two sets may use the same ambient interval of length \(3^{3d^2+O_k(d)}\).

In the resulting integer sets the local maxima differ by at least
\[
 \left(\tfrac12-\tfrac{1-c}{2-c}\right)n
\]
by the exact template formula above. A uniform root of either arithmetic pair graph consists of a uniformly chosen template type and an independent uniform source site. Its radius-\(t\) neighborhood, including the grouping of pairs into actual progressions, is determined by a marked source neighborhood of radius at most \(2t+2\), since each crossed template edge applies at most one generator or inverse. Therefore the normalized local extrema stay apart by a fixed positive amount even though the rooted progression-incidence distributions at radius \(c'_k\log n\) approach one another in total variation. This distinguishes which information is lost by a local method. Global arithmetic labels or global spectral information can distinguish the two structured examples. Their relation to the true interval maximum has the same padding limitation as above.
