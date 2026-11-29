# Affine labels on a folded interval

Let \(B\subseteq\mathbb Z/d\), let \(p\) be a prime coprime to \(d\), and fix \(k\ge3\). Give each residue in \(B\) one tag in \(\mathbb F_p\). If the graph of these tags is a cyclic cap in \(\mathbb Z/(pd)\), repeating it twice gives \(2|B|\) sites in an ordinary cap of width \(2pd\). An assignment obtained from affine coordinates has both a computable lower estimate and an independent upper limit.

## A finite rank test

Let \(K\) be a finite field of cardinality \(Q\). Use the vector space of maps \(f:B\to K\) whose values on each projected \(k\)-term progression are affine in its position index. For an oriented projected progression \(e=(a,s)\), \(s\ne0\), let \(L_e(f)=f(a+s)-f(a)\). Call the row forced if \(L_e\) vanishes on the entire vector space. This test only requires linear algebra. Use variables \(f(x)\) for the occupied residues, impose zero consecutive second differences along each row, and test whether the slope belongs to the span of the constraint rows. Write \(E_0\) and \(E_1\) for the counts of forced and other oriented rows.

Suppose \(g:K\to\mathbb F_p\) sends no nonconstant \(k\)-term line to an affine tag sequence. Then
\[
    |B|\le \tfrac12 r_k(2pd)+E_0+E_1/Q .
\]
More generally \(E_0\) can be replaced by the size of any set of sites meeting every forced row. After this set is erased, every surviving slope that was nonzero on the old vector space is still nonzero on the new one. For a uniform choice of \(f\), a nonzero slope functional takes the value zero with probability \(1/Q\). Erase the first site of each remaining constant row. Tagging the survivors by \(g(f(x))\) now gives the cyclic cap. [Verified rank and transversal inequalities](Erdos142NormTags.lean)

When \(p\ge k\) one can take \(K=\mathbb F_{p^{k-1}}\) and \(g\) to be its field norm. If \(v\ne0\), the norm of \(u+tv\) is \(\mathrm N(v)\) times the characteristic polynomial of multiplication by \(-u/v\), evaluated at \(t\). Its degree is exactly \(k-1\). It cannot equal an affine polynomial at the \(k\) distinct values \(0,\ldots,k-1\). [Norm and interpolation proofs](Erdos142NormTags.lean)

## Larger fields

For \(\log p\ge1024\) and \(1\le s\le(\log p)/1024\), there also exists such a \(g:\mathbb F_{p^s}\to\mathbb F_p\). In particular the denominator \(Q\) in the rank test can have order \(\exp(c(\log p)^2)\). This construction works for every \(k\ge3\). [Logarithmic dimension theorem](Erdos142FieldPaletteSize.lean)

For the finite construction, take a three-term cap \(T\) in \(\mathbb F_p\) from an interval of length \(\lfloor p/2\rfloor\). In the field of size \(Q=p^s\) there is a three-term cap \(C\) satisfying \(2^s|C|\ge r_3(Q)\). To see this, write an interval maximizer in base \(p\), and keep the largest of the \(2^s\) classes specifying a half of every digit. For a modular midpoint in this class, the ordinary digit sums at the endpoints and at twice the middle differ by less than \(p\). They are equal in every coordinate, giving a midpoint in the original interval.

There are \(|T|\) translates of \(C\) covering the field whenever \(Q(1-|C|/Q)^{|T|}<1\), by averaging independent translates. Color each field element with the tag of any covering translate. Affine tags in \(T\) are constant. A line in a single color class lies in a translate of \(C\) and is also constant. The explicit Behrend bound at \(Q\) and \(\lfloor p/2\rfloor\) gives the dimension above. [Finite covering argument](Erdos142FieldPalette.lean) · [Digit and size estimates](Erdos142FieldPaletteSize.lean)

## Maximum size attainable in the interval

Suppose \(f\) is affine on the projected rows of \(B\), and each fiber of \(f\) in \(B\) is itself a cyclic \(k\)-cap. These fiber conditions are necessary to retain every site using any tag depending only on \(f\). For every \(k\)-progression-free \(C\) in the additive group of \(K\),
\[
       r_3(\lfloor p/2\rfloor)\,|C|\,|B| \le Q\,r_k(pd).
\]
Indeed the pullback of every translate of \(C\) is a cyclic cap in the base. Any progression it contains would give a constant \(f\)-row, excluded by the fiber condition. The average pullback contains \(|C||B|/Q\) sites. Each pullback has size at most \(r_k(d)\), and the ordinary padded product gives \(r_3(\lfloor p/2\rfloor)r_k(d)\le r_k(pd)\). [Finite upper bound](Erdos142FieldPaletteSize.lean)

For the entire range \(1\le s\le(\log p)/1024\) above this yields
\[
                    |B|\le \frac{3}{\sqrt p}\,r_k(pd).
\]
The input may be any retained subset after arbitrary erasures. Thus a construction using a growing number \(p\) of tags, one point per base residue, and only these affine coordinates retains a vanishing fraction of the original interval maximum. Site-dependent tags can change non-affine rows, and multiple lifts over a residue change the constraints. The unrestricted asymptotic remains open.
