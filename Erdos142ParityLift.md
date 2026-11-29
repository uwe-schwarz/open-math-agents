# Doubling an odd period

Write \(c_k(p)\) for the largest subset of \(\mathbb Z/p\mathbb Z\) in which every \(k\)-term progression has zero step. A progression with nonzero step counts even when its values repeat. Let \(d\) be odd. For \(B\subset\mathbb Z/d\mathbb Z\), join distinct \(x,z\in B\) when their midpoint belongs to \(B\). Write \(G_B\) for this graph. Then
\[
c_3(2d)=\max\{|B|:G_B\text{ admits a proper two-coloring}\}.
\]
In particular every such \(B\) supplies a period of density \(|B|/(2d)\) that avoids triples of every positive step through \(d\). [Exact equivalence and density bound](Erdos142ParityLift.lean)

In the Chinese remainder coordinates \(\mathbb Z/2\mathbb Z\times\mathbb Z/d\mathbb Z\), a cap contains at most one point over each residue. Two points over one residue would give a periodic progression of step \(d\). Write \(c(x)\) for the first coordinate of the chosen lift of \(x\). A progression in \(B\) lifts precisely when its colors at positions two apart always agree. This gives the corresponding criterion for every \(k\ge 2\). For triples, the two endpoints of every nonconstant progression must receive opposite colors. The assumption that \(d\) is odd ensures these endpoints are distinct. [Lifting and projection proofs](Erdos142ParityLift.lean)

## Disjoint obstructions to lifting

Let \(\rho_3(d)\) be the largest density of a periodic word with no progression of positive step at most \(d\). Fix \(q>1\) and an integer \(R\) with \(|B|<q^R\). There is a family of pairwise disjoint subsets \(U\subset B\), each of size at most \(4R+3\), such that
\[
 |B|\le 2qd\,\rho_3(d)+(4R+3)\,|\mathcal F|.
\]
Every \(G_U\) has an odd closed walk of length at most \(2R+1\). Each midpoint witnessing an edge of that walk belongs to the same \(U\). Thus, when \(|B|\) exceeds \(2d\rho_3(d)\) by a fixed relative amount, these disjoint obstructions number at least a constant times \(|B|/\log |B|\). The constant can depend on the relative excess. [Finite disjoint witness theorem](Erdos142OddWalks.lean)

To see the radius bound, suppose every closed walk of length at most \(2R+1\) is even. Every radius-\(R\) ball can be properly colored by the parity of path length from its center. Inside any remaining vertex set, start at one vertex and grow concentric balls. Some ball of radius \(i<R\) grows by a factor of at most \(q\) on the next step, since the entire set has fewer than \(q^R\) vertices. Keep the ball of radius \(i\), remove its outer shell, and repeat outside the larger ball. The union of the retained balls has a proper coloring and size at least \(|B|/q\). If this violates the density bound, a short odd walk exists. Remove the vertices of that walk and its edge midpoints before applying the same argument again. [Ball coloring and deletion bound](Erdos142OddWalks.lean)

An application to the full asymptotic problem would require constructing large sets of residues where these obstructions can be removed cheaply and controlling periods other than \(2d\). The graph theorem establishes neither of these density comparisons. [Periodic cutoff criterion](Erdos142PaddingEnvelope.md)

## What a loss for the ordinary maximum would force

Let \(A\subset[0,n)\) be an ordinary three-term-progression-free set. Pick an odd \(b\ge n/2\), an integer \(H\ge1\), and the moduli \(d_j=b+2j\) for \(0\le j<H\). Fold \(A\) modulo each \(d_j\). If \(|A|<q^R\) for \(q>1\), each projection supports a disjoint family \(\mathcal F_j\) of odd walks as above, and
\[
 H|A|\le |A|r_3(H)+\frac{Hq}{2}\,r_3(4b+8H)
       +(4R+3)\sum_{j<H}|\mathcal F_j|.
\]
Every walk uses at most \(4R+3\) occupied residues, including its midpoints. For **any** choice of one original site over each occupied residue, some three representatives \(a,y,c\) from its support satisfy \(|a+c-2y|=2d_j\), with different endpoint residues. [Interval theorem and wrap witnesses](Erdos142FoldedObstructions.lean)

For the first term in the estimate, two source sites have the same residue only if their distance equals \(d_j\). For a fixed source site \(a\), the indices \(j\) with \(a+b+2j\in A\) form a progression-free set on \(H\) sites. For the second term, any bipartite subset of the projection lifts to a cap of period \(2d_j\). Two full periods in an interval remain three-term-progression-free, giving \(2|U|\le r_3(4d_j)\). Finally, a proper coloring fails on an odd walk even when one colors by the parity of the actual representatives. On a monochromatic edge, the integer midpoint defect is divisible by \(2d_j\). The two endpoints are distinct and the source is an interval cap, so its absolute value must equal \(2d_j\). [Cardinality and parity arguments](Erdos142FoldedObstructions.lean)

In particular, suppose \(r_3(2n)\le2(1-\epsilon)r_3(n)\) for arbitrarily large \(n\). Choose the least odd \(b\ge n/2\), let \(H\to\infty\) with \(H=o(n)\), and start with an exact maximizer \(A\). Then \(r_3(H)/H\to0\), while subadditivity and product packing give \(r_3(4b+8H)\le r_3(2n)+o(r_3(n))\). The average lost fraction in the projections also tends to zero. Taking \(1<q<1/(1-\epsilon)\) fixed and \(R\) of order \(\log |A|\) forces at least \(c_\epsilon |A|/\log |A|\) disjoint witnesses at all but \(o(H)\) of the moduli. This puts constraints on many projections of the *same* interval maximizer. It leaves open whether a maximizer can meet them at infinitely many lengths.

## Folding with any number of tags

Fix \(k\ge3\) and coprime positive integers \(t,d\). Fold a set onto \(B\subset\mathbb Z/d\mathbb Z\), and assign a tag \(c(x)\in\mathbb Z/t\mathbb Z\) to each occupied residue. Call a projected progression compatible if it has nonzero step and its tags, in order, also form a progression. Repeated values in the tag progression are allowed. For **every** assignment of tags there is a family \(F\) of vertex-disjoint compatible progressions such that
\[
 2|B|\le r_k(2td)+2k|F|.
\]
Indeed, remove a maximal disjoint family of compatible progressions. The remaining points lift in Chinese remainder coordinates to a cyclic cap of period \(td\). Repeating that cap twice gives an ordinary cap on \(2td\) sites. If the tags were chosen from a cyclic \(k\)-cap, each compatible progression in the family is monochromatic. [Matching theorem](Erdos142FoldPalette.lean)

For a genuine cap \(A\subset[0,n)\) the size loss from folding can be averaged even when a residue has many representatives. Take \(d_j=b+Lj\) for \(0\le j<H\), where \(n\le tb\), \(L>0\), and every \(d_j\) is coprime to \(t\). For each original site and each \(1\le h<t\), the indices \(j\) for which \(a+h d_j\in A\) form an ordinary cap on \(H\) sites. Thus the total projection loss across all \(H\) choices is at most \((t-1)|A|r_k(H)\). For every collection of tag assignments on the respective projections there are corresponding matchings with
\[
  2H|A|\le 2(t-1)|A|r_k(H) + H r_k(2t(b+LH)) + 2k\sum_{j<H}|F_j|.
\]
[All-length finite inequality](Erdos142FoldPalette.lean)

For example, at a sequence of fixed relative doubling losses, choose \(b\equiv1\pmod t\) minimally above \(n/t\), take \(L=t\), and let \(H\to\infty\) with \(t^2H=o(n)\). The tag count can grow slowly enough that \(t r_k(H)/H\to0\), by Szemerédi’s theorem. For all but \(o(H)\) projections, *every* tag assignment must then leave a number of disjoint compatible progressions proportional to \(|A|\) for any cardinal near-maximizer \(A\). Small collision loss alone does not supply a successful tag assignment.
