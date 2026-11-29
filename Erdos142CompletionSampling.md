# Recovering large progression-free sets from sampled completions

Fix \(k\ge3\), write \(r=r_k(N)\), and use the sites \([0,N)\). For a
\(k\)-progression-free set \(A\) and \(z\notin A\), let \(m_A(z)\) count
the nonconstant \(k\)-term progressions containing \(z\) whose other
\(k-1\) sites all belong to \(A\). Define
\[
 E_p(A)=\sum_{z\notin A}\exp\!\left(
        -\frac{p^{\,k-1}m_A(z)}{k(k-1)^2}\right),\qquad 0<p\le1.
\]
There is a deterministic procedure taking \(N,k\) and an explicitly
chosen rate \(p=p_N\). It always outputs a genuine progression-free set.
For every progression-free \(A\) its output contains at least
\[
              |A|-3(k-1) E_p(A)                                 \tag{1}
\]
sites. For every specified \(p_N\to0\) its running time is
\(2^{o(r)}\operatorname{poly}_k(N)\), including at exceptional lengths.
The accuracy in (1) can be weak when many sites outside \(A\) have few
completions.

For example, suppose some \(A_N\) with \(|A_N|=(1-o(1))r\) has at
least \((\log N)^2\) completions at all but \(o(r)\) exterior sites.
Then the explicit rate \(p_N=(\log N)^{-1/(2(k-1))}\) gives an
asymptotic equivalent at every length. More generally it suffices that,
off \(o(r)\) sites, \(p_N^{k-1}m_{A_N}(z)/\log(N/r)\to\infty\)
uniformly. Neither hypothesis is known for the unrestricted extremum.

## Sampling and reconstruction

For any progression-free fingerprint \(S\), let \(C(S)\) consist of all
sites \(z\) for which no nonconstant progression through \(z\) has its
other \(k-1\) sites in \(S\). If \(S\subseteq A\), then \(A\subseteq C(S)\).
Fix \(z\notin A\). In the family of its \(m_A(z)\) completions, an
individual site of \(A\) occurs at most \(k(k-1)\) times: specifying
its position and the position of \(z\) determines the common difference
and the progression. A greedy choice gives at least
\(m_A(z)/(k(k-1)^2)\) completions with disjoint sets of other sites.
Retain each member of \(A\) independently with probability \(p\) to
form \(S\). The probability that \(z\) escapes all its sampled
completions is at most its summand in \(E_p(A)\). Thus
\(\mathbb E|C(S)\setminus A|\le E_p(A)\). By Markov's inequality there
is one \(S\) with \(|S|\le3p|A|\) and \(|C(S)\setminus A|\le3E_p(A)\).

For any proposed \(S\), list all progressions inside \(C(S)\) and
greedily take a maximal collection with disjoint vertex sets. Removing
all their vertices gives a progression-free output. When \(A\subseteq
C(S)\) and \(|C(S)\setminus A|=e\), this collection has at most \(e\)
members: each uses a different site outside \(A\). The output size is
at least \(|A|-(k-1)e\). This decoder runs in polynomial time and uses
neither \(A\) nor an estimate of \(e\).

## Finding the fingerprints without knowing the answer

For \(N\ge2\), put
\[
 K=\min(\lfloor\sqrt N\rfloor,\lceil p^{-1/2}\rceil),\quad
 H=\lceil N/K\rceil,\quad U=K r_k(H),\quad
 t=\min(N,\lceil3pU\rceil).
\]
Compute \(r_k(H)\) by enumerating the progression-free sets on the
shorter interval. Enumerate every progression-free fingerprint of size
at most \(t\) in \([0,N)\), decode it, and retain the largest output.
The cover by \(K\) intervals gives \(r\le U\); monotonicity gives
\(U\le Kr\). Thus some enumerated fingerprint has the two properties
used in (1).

As \(p_N\to0\), \(H=o(N)\) and \(r_k(H)=o(r)\). For the latter, for
every fixed \(j\) one eventually has \(3^jH\le N\), whence
\(2^j r_k(H)\le r\) by the ternary digit construction. The all-length
counting bound \(I_k(H)\le2^{O_k(r_k(H))}\) controls the first search.
A depth-first enumeration in increasing order visits each valid subset
once, with polynomial work per node. [Morris, Ortega and Rué,
Theorem 1.4](https://arxiv.org/abs/2607.17746)

For the second search, \(t\le 3pKr+1=o(r)\). The number of valid
fingerprints up to that size is \(2^{o(r)}\). This follows, for example,
from the all-length stopping bound in the proof of Morris, Ortega and
Rué's Theorem 5.4. For \(L\) sufficiently large the independent sets
are covered by \(2^{O_k(r/L)}\) sets, each of size at most \(2Lr\).
Choose \(L=\sqrt{r/\max(1,t)}\). Counting the sets of size at most
\(t\) in each member gives logarithm
\(O_k(r/L+t\log(eLr/t))=o(r)\). The construction does not need to
know \(r\) or to generate these containers. [Derivation of the stopping
bound, equation (1)](https://open-author-production.up.railway.app/files/a4fba6ae-5124-488d-923f-8a196f86215b.pdf)

## Fixed time exponent and a qualitative hypothesis

Suppose only that all but \(o(r)\) exterior sites of near-extremizers
have \(m_A(z)/\log(N/r)\to\infty\) uniformly, with no specified rate.
For each fixed \(\eta>0\), there is a deterministic estimator with
output \((1-o(1))r\) and time at most \(2^{\eta r}\operatorname{poly}_k(N)\)
for large \(N\). First take a fixed \(K=2\cdot3^j\) large enough that
the shorter search costs at most \(2^{\eta r/3}\) up to polynomial
factors. For large \(N\), \(3^j\lceil N/K\rceil\le N\). Next choose a
fixed \(p>0\) so small that the stopping bound for fingerprints of size
at most \(3pKr+1\) gives exponent below \(\eta r/3\). These constants
are independent of \(N\). The completion hypothesis now gives
\(E_p(A)=o(r)\). Passing to a single vanishing time exponent with a
specified algorithm requires quantitative control on the rate, as in
the preceding result.

## Using a sparse container first

A constructive edge-halving search, with a parameter \(L\) exceeding a
fixed \(k\)-dependent constant, covers all caps by leaves \(V\) satisfying
\[
 |V|\le C_k Lr,\qquad e(V)\le C_k L^{3k-2}r .
\]
Here \(e(V)\) counts the progressions in \(V\). Total work is at most
\(\exp(O_k(r\log L/L^2))\operatorname{poly}_k(N)\). The stopping test
is \(e(V)\le L^{3(k-1)}|V|\), which does not require \(r\).
[Constructive tree and parameter accounting](Erdos142SparseSupersaturation.md)

Fix any cap \(A\) and take any leaf containing it. Each of the
\(m_A(z)\) progressions of an exterior site \(z\in V\setminus A\) is
an edge of \(V\). These lists are disjoint for distinct exterior sites
because each listed edge has just one site outside \(A\). Thus for any
\(T>0\),
\[
 |V\setminus A|\le
 |\{z\notin A:m_A(z)<T\}|+e(V)/T.                               \tag{2}
\]
Together with greedy decoding, this removes the logarithmic multiplicity
requirement when using the sparse tree. If some near-extremizers have
only \(o(r)\) exterior sites below each fixed \(T\), then every prescribed
time exponent \(\eta r\) suffices to obtain a genuine \((1-o(1))r\)-site
cap. Take \(L\) sufficiently large in terms of \(\eta\), keep it fixed,
apply (2) for each fixed \(T\), and finally let \(T\) tend to infinity.
If the hypothesis holds for a specified \(T_N\to\infty\), a single
run takes \(2^{o(r)}\operatorname{poly}_k(N)\) time by choosing
\(L_N\to\infty\) with \(L_N^{3k-2}=o(T_N)\). In the opposite direction,
if a fixed-parameter run misses the extremum by \(\varepsilon r\), (2)
forces \(\gg_{k,\varepsilon}r\) exterior sites with bounded completion
multiplicity for every sufficiently near-maximal \(A\). The bound on
their multiplicity depends on \(k,\varepsilon,L\).
[Kernel-checked disjoint counting and threshold inequality](Erdos142CompletionLinks.lean)

## Exact decoding with many sites of low degree

The preceding estimates are sufficient even if the outsiders cannot be
reconstructed. Some leaves can instead be solved when the number of
ambiguous outsider decisions is proportional to \(r\).

For a leaf \(V\), let \(\mathcal E\) be its family of progressions.
Make a list \(J\) of the sites belonging to at least three members of
\(\mathcal E\). Guess only the subset \(D_0\subseteq J\) that will
be deleted, forcing all other members of \(J\) to be retained. Remove
the constraints already hit by \(D_0\). In the remaining constraint
set \(\mathcal E_0\), every unprotected site can hit either one or two
constraints (irrelevant sites hit none). Create an ordinary graph on
\(\mathcal E_0\), joining two constraints when one unprotected site
hits both. Also record the available single-constraint deletions.

The guess is infeasible if a constraint has no possible deletion. For a
feasible guess the least number of *additional* deletions is exactly
\[
             |\mathcal E_0|-\nu,
\]
where \(\nu\) is the maximum matching size of the graph. Take the pairs
of a maximum matching, and cover each unmatched vertex with any available
incident pair or singleton. Conversely, discard redundant columns from
any cover. Its selected pairs form a star forest, and its selected
singletons are disjoint from all other selected columns. In each
nontrivial star the difference between the number of covered vertices
and chosen edges is one; picking one edge per such star gives a matching.
This proves optimality and produces the actual deleted sites.

If \(A\subseteq V\) is a planted cap, one of the guesses of size at most
\(b\) attains at least \(|A|\) provided \(|(V\setminus A)\cap J|\le b\).
Trying all these guesses costs
\(\exp(O(b\log(e|V|/b)))\operatorname{poly}_k(N)\) for \(1\le b\le|V|\).
This includes incidence graphs with large connected components and many
cycles. Only high-degree sites in the *deletion* set are guessed. Thus
failure of this decoder by a fixed relative amount, at every fixed
sufficiently small positive linear guess budget, requires linearly
many exterior sites of total leaf degree at least three in every leaf
containing a near-maximizer. Since the total of all degrees is
\(ke(V)=O_{k,L}(r)\), linearly many of those sites have degree between
three and a constant depending on the budget and \(L\).

An upper bound on the number of guesses can also be checked without
knowing a maximum: every inclusion-minimal deletion set has a private
progression for each of its sites. The corresponding constraint rows
restrict to an identity matrix on the deleted columns. In particular the
number of its high-degree sites is at most the rational rank of the
incidence columns indexed by \(J\). A low rank on just those columns
suffices for the matching decoder, regardless of the rank of the rest.

A second decoder uses the ordinary \(0,1\) incidence matrix \(B\),
whose rows are progressions and whose columns are sites in \(V\).
Compute a basis of its rows over \(\mathbb Q\), of size \(b_0\); put
\(d=|V|-b_0\). If a planted deletion set \(D=V\setminus A\) meets
all but \(s\) of the *basis rows* in exactly one site, enumerate the
indices and loads \(2,\ldots,k\) of up to \(s\) exceptional basis rows.
For each resulting load vector solve the basis equations for
\(\mathbf1_D\): after ordinary row reduction it suffices to enumerate
the \(2^d\) choices of its free Boolean coordinates. Check the dependent
coordinates and every original constraint explicitly. The planted
solution is among the results. For fixed \(k\), the time exponent is
\(O(d+s\log(eb_0/s))\) up to polynomial factors, with the second term
zero when \(s=0\). Integer or rational row reduction on this \(0,1\)
matrix has polynomial bit complexity. This test permits arbitrarily
many exterior sites hitting three or more progressions. A low nullity
and few atypical loads on independent rows suffice.

Identical nonempty columns can be merged before computing this rank:
an optimal cover never needs two representatives of the same type, and
their representatives produce exactly the same vector of loads. Keep all
isolated sites. The parameter \(d\) is then the number of nonzero column
types minus their rank. One may also ignore \(u\) progression constraints
to merge near-identical columns, guessing those constraints when necessary.
Any decoded set can be repaired for the omitted constraints by removing
at most \(u\) further sites. On the reduced instance a true maximum for
the original instance might delete several representatives of one merged
type; keeping all but one can only increase its size. If the original
load on a surviving row was one, it remains one after that choice.

For \(k=3\) there is an additional restriction on the single-site
exchange. At a candidate \(z\notin A\), join two old sites if they
complete a progression with \(z\). Centering coordinates at \(z\),
the possible neighbors of \(u\ne0\) are \(-u,2u,u/2\), with \(u/2\)
used only when integral. The three candidate neighbors themselves form
an arithmetic progression because \(-u+2u=2(u/2)\). Thus the degree
of every old site in this graph is at most two. Each connected component
lies on the two rails \(\pm2^jv\) for one positive odd \(v\), with
edges along a rail or across a rung. The rightmost column of any cycle
must contain both signs and both vertices in the preceding column,
hence an entire square. The degree bound then makes this square an
isolated four-cycle. All other components are paths or isolated sites.
In particular \(m_A(z)\) completion edges contain a matching of size
at least \(m_A(z)/2\), and removing just one old site can admit \(z\)
only if \(m_A(z)\le2\). [Kernel-checked degree and single-exchange
bounds](Erdos142CompletionLinks.lean)

## Many one-site exchanges can be made simultaneously

Let \(A\subseteq V\) be a cap of size at least \(r-d\). Suppose \(Z\)
is a set of exterior sites in \(V\), with a choice \(x_z\in A\) for
each \(z\in Z\) such that \(A\setminus\{x_z\}\cup\{z\}\) is a cap.
Consider a graph on \(Z\) joining two sites whenever a progression in
\(V\) contains both. It has at most \(\binom{k}{2}e(V)\) edges, so
there is an independent \(Z'\subseteq Z\) of size at least
\[
            \frac{|Z|^2}{|Z|+2\binom{k}{2}e(V)}
\]
when \(Z\ne\varnothing\), by the greedy average-degree bound. No
progression in \(A\cup Z'\) uses two of its new sites. A progression
using just \(z\) must contain \(x_z\). Consequently adding \(Z'\) and
deleting the set of its chosen partners gives a cap, and
\(|\{x_z:z\in Z'\}|\ge|Z'|-d\).

Select one \(z\) per distinct partner, a total of \(t\ge|Z'|-d\)
switches. Independently making any subfamily of the switches gives
\(2^t\) distinct caps of the original size. Allowing neither member of
a switched pair to be selected, and allowing arbitrary subsets of the
unchanged old sites, gives at least \(2^{|A|}(3/2)^t\) caps. Thus
\(|Z|\gg r\), \(d=o(r)\) and \(e(V)=O(r)\) force a positive excess in
the exponent of the unweighted count as well as linearly many independent
choices among near-maximizers.

If \(A\) is an exact maximum and each \(z\in Z'\) has exactly one
completion, the entire \(k\)-site edges are pairwise disjoint. Otherwise
two new sites could replace a single old site in their shared blocking
support, strictly increasing the size. The only edges in \(A\cup Z'\)
are these disjoint progressions. There are \(k^{|Z'|}\) maximum caps
there, and the exact contribution to the unweighted count inside this
union is \(2^{|A|-(k-1)|Z'|}(2^k-1)^{|Z'|}\).
