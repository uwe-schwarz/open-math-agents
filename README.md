# Erdős problem 142

For fixed $k\ge3$, let $r_k(N)$ be the maximum size of a subset of the first $N$ integers containing no nonconstant $k$-term arithmetic progression. The requested asymptotic equivalent for every fixed $k$ remains open. The site records a proof of a mis-stated version. [Problem page](https://lefttosolve.com/p/Erdos142.erdos_142)

The periodic candidate is $N\rho_k(N)$, where the step cutoff makes $\rho_k(N)$ computable from a finite directed graph. Lean proves that this candidate gives the requested equivalent exactly when $r_k(2N)/(2r_k(N))\to1$. It also proves a sufficient condition on the number of distinct sites reached by continuing progressions across the right boundary of a near-maximum set. Existence of suitable sets at every length is the unresolved hypothesis. [Periodic criterion](Erdos142PeriodicWindows.lean) · [Boundary theorem and finite counts](Erdos142PairPeriods.md)

Additional results include a replay on `phi` of the all-length upper bound from OpenAI/math family 159, constraints on finite-field models of near-maximum integer sets, and a matching theorem for approximations based on sparse families of progressions. Each note identifies the statements checked in Lean and gives the assumptions for the remaining arguments. [Upper bound and replay](Erdos142Family159.md) · [Finite-field models](Erdos142SourceFieldChart.md) · [Matching theorem](Erdos142MixedDecoder.md) · [Residue-class exchange](Erdos142BoundaryResidueExchange.md)

## Kernel-checked results

| Result | Proof and explanation |
| --- | --- |
| Three-term lower bound $r_3(N)\ge cN(\log N)^{1/4}\exp(-C_3\sqrt{\log N})$ with $C_3=2\sqrt{\log(1/(7/24+2628/1000000))}$ | [Exact coefficient and prefactor](Erdos142PlanarResult.lean) · [Torus construction](Erdos142TorusPatch.md) |
| Three-term upper bound $r_3(N)\le N\exp[-(\log N/(1+\log\log N))^{1/6}/(2\cdot10^{172})]$ for all sufficiently large $N$. The estimate for every $N$ uses the prefactor $4e$ and denominator $10^{172}$. | [Interval and prime cyclic cases](Erdos142KMResultSix.lean) · [Fixed-scale density increment](Erdos142KMStepSix.lean) · [Original maximum](upstream/Erdos142GeneralBridge.lean) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmlemma4) |
| Three-term upper bound $r_3(N)\le N\exp(-(\log N)^{1/9}/600000000)$ for all sufficiently large $N$. The all-length estimate has prefactor $4e$ and denominator $300000000$. | [Interval and cyclic theorems](Erdos142KMResultNine.lean) · [Autocorrelation proof](Erdos142EnergySwitch.lean) · [Original maximum](upstream/Erdos142GeneralBridge.lean) · [Bloom and Sisask’s ninth-root bound](https://arxiv.org/abs/2309.02353) |
| Three-term upper bound $r_3(N)\le N\exp(-(\log N)^{1/12}/6000000)$ for all sufficiently large $N$. The all-length inequality includes a prefactor $4e$ and uses $3000000$ in the denominator. | [Interval and cyclic theorems](Erdos142KMResult.lean) · [Density increment](Erdos142KMStep.lean) · [Original interval maximum](upstream/Erdos142GeneralBridge.lean) · [Bloom–Sisask proof of the Kelley–Meka bound](https://arxiv.org/abs/2302.07211) |
| Three-term upper bound $r_3(N)\le 4\cdot10^9 N\sqrt{(1+\log\log N)/\log N}$ for $N\ge3$ | [Lean theorem](Erdos142BohrResult.lean) · [Local density increment](Erdos142BohrStep.lean) · [Iteration](Erdos142BohrAdaptive.lean) |
| For every fixed $k\ge3$, $r_k(N)/N\to 0$, with the explicit Ackermann threshold from Gabriel Dahia’s formalization of Szemerédi’s theorem | [Upper bound and inverse threshold](Erdos142GeneralUpper.lean) · [Dahia’s proof](https://github.com/gdahia/DensityHalesJewett/tree/3c6da9d0aadb653d44410ead321f86ca1e2b5b57) |
| For fixed $r$ and $k\ge3$, the proportion of any nonempty common level set of $r$ quadratics in base-$q$ digits occupied by a $k$-progression-free set tends uniformly to zero as $q^D\to\infty$, with $q$ prime and $D\ge4(r+1)^2$. | [Uniform theorem](Erdos142QuadraticUniform.lean) · [Sharp four-digit cutoff for one quadratic](Erdos142QuadraticPencils.lean) · [Matching three-digit obstruction](Erdos142QuadraticObstructions.lean) · [Proof](Erdos142QuadraticAtoms.md) |
| The same limit holds for $r$ polynomials of any fixed degree at most $s$ once $D\ge d(r,s)$, for an explicit cutoff. For three-term progressions and $N=q^D\ge4$, the occupied proportion is at most $8\exp(1-[\log N/(C_{r,s}(1+\log\log N)^7)]^{1/36})$. | [Dimension cutoff](Erdos142PolynomialFlats.lean) · [Uniform limit](Erdos142PolynomialUniform.lean) · [Three-term bound](Erdos142PolynomialRate.lean) |
| On every $k$-progression-free set $A\subset[0,N)$ of size at least $c\,r_k(N)$, two uniform endpoints can be coupled so that their sum has collision probability at most $131072/(c^2N)$. | [Verified mixture of involutions](Erdos142SumCoupling.lean) · [Construction and consequences for independent sums](Erdos142SumCoupling.md) |
| For every fixed $k\ge3$ and additive deficit $d$, any $k$-progression-free set $A$ of size at least $r_k(N)-d$ has at most $O_{k,d}(N^{1-\eta_{k,d}})$ individually addable sites outside $A$, for some $\eta_{k,d}>0$. Their number is $o(\lvert A\rvert)$ uniformly. | [Lean theorem](Erdos142CompletionBlocks.lean) · [Argument](Erdos142ResilientCompletion.md) |
| Erasing any $m$ prescribed sites from the interval leaves a $k$-progression-free set of size at least $r_k(N)-2r_k(m)$. If $m=o(N)$, the loss is $o(r_k(N))$. | [Erasure and disjoint sets](Erdos142Erasure.lean) · [Midpoint criterion for doubling](Erdos142MidpointCover.lean) |
| At every length, each fixed-fraction near-maximum has disjoint tuples with the same nonzero vector of midpoint defects after scaling. Each fixed positive self-overlap threshold also permits at most $O_{k,\eta}(p^{1-1/L})$ shifts for some fixed $L$. | [Disjoint tuples](Erdos142DefectPatterns.md) · [Popular shifts and Boolean cubes](Erdos142PopularPeriods.md) |
| Four-term lower bound $r_4(N)\ge cN(\log N)^{1/4}\exp(-C_4\sqrt{\log N})$ with $C_4=2\sqrt{\log(81/25)}$ | [Exact coefficient and prefactor](Erdos142PlanarResult.lean) · [Two-interval construction](Erdos142Four.md) · [Optimal mask measure for a bounded scalar gap](Erdos142FourCeiling.lean) |
| For $k\ge5$, $r_k(N)\ge c_k N(\log N)^{1/(2m)}\exp(-C_k(\log N)^{1/m})$ with $m=\lceil\log_2 k\rceil$ and explicit $C_k$. At $k=8$ every $C_8>3(2\log(48/31)\log 4)^{1/3}=3.198755\ldots$ works. At $k=7$ and $k=16$ the thresholds round to $3.435848$ and $6.004066$, respectively. At $k=11$ an available coefficient rounds to $7.514528$. | [General theorem](Erdos142FoldResult.lean) · [Quartic construction](Erdos142QuarticResult.lean) · [Seven-term theorem](Erdos142DigitPotentialResult.lean) · [Sixteen-term theorem](Erdos142DegreeEightResult.lean) · [Constants and masks](Erdos142MaskedBounds.md) |
| $13r_k(N)\le11r_k(2N)$ for $k\ge3$, and $3r_k(N)\le2r_k(2N)$ for $k\ge4$. More generally $(k-2)\lambda(\lambda-1)>1$ guarantees a fixed relative increase on dilation by $\lambda$. | [Three-band proof](Erdos142ThreeBandGrowth.lean) · [Four or more terms](Erdos142DilationBounds.lean) · [Dilation theorem](Erdos142GeneralGrowth.lean) |
| $r_k(N)\sim N\rho_k(N)$ holds exactly when $r_k(2N)/(2r_k(N))\to1$, where $\rho_k(D)$ is the maximum periodic density with step cutoff $D$. The same criterion is equivalent to $S_k(2N)/(4S_k(N))\to1$ for $S_k(N)=\sum_{n\le N} r_k(n)$. | [Equivalence and quantitative window bound](Erdos142PeriodicWindows.lean) · [Ordinary summatory criterion](Erdos142Summatory.lean) · [Growth and density estimates](Erdos142Doubling.md) |
| For every fixed $k\ge3$ there is a finite short-word estimate $E_k(N)$ with $\log(1/E_k(N))\sim\log(N/r_k(N))$ at every integer length. The word length is $o(N)$. | [All-length logarithmic equivalent](Erdos142LogDensity.lean) · [Pointwise error bound](Erdos142PeriodicWindows.lean) |
| For every fixed $k\ge3$, symmetric cyclic caps attain the unrestricted logarithmic density profile at every length. At an explicit sequence of primes they also have uniformly vanishing Fourier bias. | [Comparisons and hypotheses](Erdos142PrimeOrbits.md) · [Prime-field theorem](Erdos142FlatProfile.lean) · [All-length construction](Erdos142NegacyclicProfile.lean) |
| For prime $p\le k$ and $q=p^h$, summing the exact maxima of the $q$ short residue rows bounds $r_k(N)$ from above. Multiplying that sum by $(1-1/p)^h$ gives a lower bound at every $N$. | [Prime dilation and thinning](Erdos142PrimeDilation.lean) · [Necessary digit positions for a three-term direction test](Erdos142DirectionSieve.lean) |
| For any list of at most $m$ common differences there is an avoiding subset of $[0,N)$ of size at least $N r_k(m)/(4m)$. For three terms, at infinitely many lengths, even lists of size $\lfloor N\exp[-(\log N)^{5/6}(1+\log\log N)^{1/6+\zeta}]\rfloor$ can overestimate the maximum by an arbitrarily large factor, for every $\zeta>0$. | [Finite result](Erdos142DirectionTests.lean) · [Subsequence theorem](Erdos142DirectionLimit.lean) |
| A fixed doubling deficit forces every sufficiently near-maximal set to carry a probability distribution on triples with mean absolute midpoint defect below $2+\sigma/2$, vertex loads $O_{\varepsilon,\sigma}(1/r_k(N))$, and signed marginal discrepancy $O_\varepsilon(1/N)$ for bounded observables (fixed $\sigma>0$). | [Finite dual witness](Erdos142Deformation.lean) · [Interpretation](Erdos142Deformation.md) |
| At a fixed doubling loss, every sufficiently near-maximal set has linearly many disjoint supports with consecutive defects in $\{-q,0,q\}$, at every sufficiently small radix $q$ and every bin offset. At least one defect per tuple is nonzero. | [Digit insertion](Erdos142InsertedDigit.lean) · [Probability and site-load bounds](Erdos142RadixDeformation.lean) · [Hypotheses and proof](Erdos142Deformation.md#defects-at-a-prescribed-radix) |
| For a three-term cap of size at least a fixed fraction of the maximum, every sufficiently small base shift $t$ has a bounded positive multiple $ht$ for which joining the cap to its translate produces more than $C\lvert A\rvert$ progressions, for any fixed $C$. | [Finite theorem and erasure bound](Erdos142UniversalTranslate.lean) · [General translate families](Erdos142CapExchange.md) |
| The periodic equivalent at every integer length is equivalent to $r_k(N)r_k(4N)\le(1+o(1))r_k(2N)^2$. | [Three-scale criterion](Erdos142ScaleCurvature.lean) · [Quantitative loss bound](Erdos142Doubling.md#curvature-across-three-lengths) |
| Without a doubling assumption, near-maximal caps have a signed triple law with normalized mean defect below $2+o(1)$ at small radices. Low mass at defect $\pm q$ forces concentration at $\pm2q$ and a nearly uniform unsigned site marginal. | [Quantitative two-radix inequality](Erdos142BalancedFibers.lean) · [Fractional fiber construction](Erdos142FractionalFibers.lean) · [Conditions and interpretation](Erdos142Deformation.md#the-unconditional-threshold-at-two-radices) |
| At a set of lengths of natural density one, every occupied window of every exact maximizer is crossed by a triple of defect $+q$ or $-q$, simultaneously for all positive widths $q$ up to any fixed cutoff. | [Exact splice and density-one theorem](Erdos142WindowCopies.lean) · [Construction](Erdos142Deformation.md#duplicating-one-interval) |
| Every fixed positive density forces a polynomially small signed midpoint gap, answering Hunter's bounded-function question | [Lean theorem](Erdos142MidpointResult.lean) · [Argument](Erdos142Midpoint.md) · [Original question](https://mathoverflow.net/questions/440273/on-behrends-construction) |

The default Lake target includes these theorems. To check the proofs and see their axiom dependencies, run the following from the project directory.

```sh
lake build
lake env lean --stdin <<'LEAN'
import Erdos142Result
import Erdos142BohrResult
import Erdos142KMResult
import Erdos142KMResultNine
import Erdos142KMResultSix
import Erdos142RothUpper
import Erdos142GeneralUpper
import Erdos142EightResult
import Erdos142PlanarResult
import Erdos142FoldResult
import Erdos142LiftResult
import Erdos142QuarticResult
import Erdos142QuadraticUniform
import Erdos142PolynomialRate
import Erdos142MidpointCover
import Erdos142DigitPotentialResult
import Erdos142SevenResult
import Erdos142DegreeEightResult
import Erdos142FourCeiling
import Erdos142QuadraticResult
import Erdos142PeriodicDensity
import Erdos142PeriodicWindows
import Erdos142LogDensity
import Erdos142FlatProfile
import Erdos142NegacyclicProfile
import Erdos142Summatory
import Erdos142Deformation
import Erdos142CompletionBlocks
import Erdos142DirectionSieve
import Erdos142DirectionLimit
import Erdos142DilationBounds
import Erdos142GeneralGrowth
import Erdos142MidpointResult
#print axioms Erdos142Torus.roth_improved_lower
#print axioms Erdos142BohrResult.interval
#print axioms Erdos142KMResultNine.eventually_interval
#print axioms Erdos142KMResultSix.eventually_interval
#print axioms Erdos142KMResult.eventually_interval
#print axioms Erdos142Eight.eight_lower_interval
#print axioms Erdos142PlanarSlab.three_exact
#print axioms Erdos142PlanarSlab.four_exact
#print axioms Erdos142FoldResult.every_length
#print axioms Erdos142QuarticResult.quartic_sets
#print axioms Erdos142QuarticResult.eight
#print axioms Erdos142DegreeEightResult.sixteen
#print axioms Erdos142QuadraticAtoms.relative_szemeredi
#print axioms Erdos142PolynomialFlats.relative_szemeredi
#print axioms Erdos142PolynomialFlats.uniform_roth
#print axioms Erdos142Erasure.scale
#print axioms Erdos142MidpointCover.doubling
#print axioms Erdos142DigitPotentialResult.seven
#print axioms Erdos142SevenResult.seven
#print axioms Erdos142FourCeiling.five_ninths_greatest
#print axioms Erdos142FoldResult.eleven_endpoint
#print axioms Erdos142General.doubling_160_137_exact
#print axioms Erdos142General.Periodic.canonical_iff_doubling
#print axioms Erdos142General.Periodic.finite_windows
#print axioms Erdos142Summatory.periodic_iff_mass
#print axioms Erdos142CompletionBlocks.sparse
#print axioms Erdos142CompletionBlocks.relative
#print axioms Erdos142Deformation.near_max
#print axioms Erdos142Deformation.unit_obstruction
#print axioms Erdos142FlatProfile.prime_fields
#print axioms Erdos142NegacyclicProfile.all_lengths
#print axioms Erdos142LogDensity.log_equivalent
#print axioms Erdos142LogDensity.short_words
#print axioms Erdos142PrimeDilation.row_lower
#print axioms Erdos142DirectionSieve.necessary_places
#print axioms Erdos142DirectionLimit.unbounded_subsequence
#print axioms Erdos142General.density_lt_of_ack
#print axioms Erdos142General.growth_above_threshold
#print axioms Erdos142MidpointResult.polynomial_midpoint_gap
LEAN
```

The separate upstream bridge files use the original arithmetic-progression definitions from Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The project pins its Lean and Mathlib versions. [Lower-bound bridge](upstream/Erdos142UpstreamBridge.lean) · [General growth bridge](upstream/Erdos142GeneralBridge.lean) · [Upstream source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)

The planar construction also gives a verified bound on progression-free sets in every odd prime field. A separate verified estimate constrains the tails of integer-valued random progressions with identically distributed terms. [Finite-field bound](Erdos142TorusCap.lean) · [Stationary progression inequality](Erdos142StationaryTail.lean)
