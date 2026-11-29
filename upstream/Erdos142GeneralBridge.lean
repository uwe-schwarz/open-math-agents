import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Erdos142GeneralGrowth
import Erdos142SubGolden
import Erdos142SubThreshold
import Erdos142LeafPacking
import Erdos142LeafFamily
import Erdos142TiedLeaf
import Erdos142LeafPeeling
import Erdos142InnerLeaves
import Erdos142PowerResult
import Erdos142DilationBounds
import Erdos142ThreeBandGrowth
import Erdos142PowerDilation
import Erdos142OverlappingDigits
import Erdos142PrimeWindows
import Erdos142FiniteWindowEnvelope
import Erdos142ParityDigits
import Erdos142StrictSixDoubling
import Erdos142IndependentBands
import Erdos142WideDilation
import Erdos142MixedLengths
import Erdos142SingleDilation
import Erdos142RothUpper
import Erdos142FourResult
import Erdos142PeriodicDensity
import Erdos142FlexibleResult
import Erdos142QuadraticResult
import Erdos142GeneralUpper
import Erdos142PlanarResult
import Erdos142FoldResult
import Erdos142BohrResult
import Erdos142KMResult
import Erdos142KMResultNine
import Erdos142KMResultSix
import Erdos142CellResult
import Erdos142LiftResult
import Erdos142QuarticResult
import Erdos142DigitPotentialResult
import Erdos142SevenResult
import Erdos142DegreeEightResult
import upstream.Erdos142UpstreamBridge

/-!
# Dilation and power-of-two lower bounds for the upstream Erdős extremum

The upstream maximum uses the interval [1,N] and set-valued progressions.
Here it is identified with the ordered-progression maximum on [0,N) for every
length k ≥ 2, including the empty ambient interval N = 0.
-/

namespace Erdos142General

open Finset Filter

theorem upstream_free_iff {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree k ↔ APFree k S := by
  constructor
  · intro h a d hall
    by_contra hd
    have hd' : 0 < d := Nat.pos_of_ne_zero hd
    let T := (range k).image (fun j : ℕ => a+j*d)
    have inj : Function.Injective (fun j : ℕ => a+j*d) := fun _ _ he =>
      Nat.eq_of_mul_eq_mul_right hd' (Nat.add_left_cancel he)
    have hcard : T.card = k := by simp [T,card_image_of_injective _ inj]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact hall j (mem_range.mp hj)
    have hAP : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a,d,?_,?_⟩
      · simp [hcard]
      · ext x
        simp [T]
    have : k ≤ 1 := by exact_mod_cast h T hsub hAP
    omega
  · rintro hf T hsub ⟨a,d,hcard,hT⟩
    have hd := hf a d (by
      intro j hj
      apply hsub
      rw [hT]
      exact ⟨j,by exact_mod_cast hj,by simp⟩)
    have hsingle : T = {a} := by
      ext x
      rw [hT,hd]
      constructor
      · rintro ⟨j,_,hj⟩
        simpa [eq_comm] using hj
      · intro hx
        exact ⟨0,by exact_mod_cast (show 0 < k by omega),by simpa [eq_comm] using hx⟩
    rw [hsingle] at hcard
    simpa using hcard.ge

theorem upstream_maxCard_eq_r {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = r k N := by
  rw [Set.IsAPOfLengthFree.maxCard]
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S,hS,hfree,rfl⟩
    let A := S.image Nat.pred
    have pos {x} (hx : x ∈ S) : 1 ≤ x := (mem_Icc.mp (hS hx)).1
    have inj : Set.InjOn Nat.pred (S : Set ℕ) := by
      intro x hx y hy he
      have := pos hx; have := pos hy
      simp only [Nat.pred_eq_sub_one] at he
      omega
    have lift {x} (hx : x ∈ A) : x+1 ∈ S := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have he : y.pred + 1 = y := Nat.succ_pred_eq_of_pos (pos hy)
      rwa [he]
    rw [← card_image_of_injOn inj]
    apply le_r
    · intro x hx
      have h := mem_Icc.mp (hS (lift hx))
      exact mem_range.mpr (by omega)
    · intro a d h
      apply (upstream_free_iff hk S).1 hfree (a+1) d
      exact fun j hj => by simpa only [Nat.add_right_comm] using lift (h j hj)
  · obtain ⟨A,hA,hfree,hcard⟩ := r_spec (by omega : 0 < k) N
    let S := A.image Nat.succ
    have hS : S ⊆ Icc 1 N := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨by omega,mem_range.mp (hA hy)⟩
    have freeS : APFree k S := by
      intro a d h
      obtain ⟨y,_,he⟩ := mem_image.mp (h 0 (by omega))
      simp at he
      apply hfree (a-1) d
      intro j hj
      obtain ⟨x,hx,he'⟩ := mem_image.mp (h j hj)
      have : a-1+j*d=x := by omega
      rwa [this]
    apply le_csSup
    · refine ⟨(Icc 1 N).card, ?_⟩
      rintro _ ⟨U,hU,_,rfl⟩
      exact card_le_card hU
    · exact ⟨S,hS,(upstream_free_iff hk S).2 freeS,
        (card_image_of_injective _ Nat.succ_injective).trans hcard⟩

/-- The strict dilation bound in the notation of the original extremal problem. -/
theorem upstream_growth_above_threshold {k a b : ℕ} (hk : 3 ≤ k) (ha : 0 < a)
    (h : a*a < (k-2)*b*(b-a)) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ N : ℕ in atTop, c*Set.IsAPOfLengthFree.maxCard k N ≤
      Set.IsAPOfLengthFree.maxCard k (b*N/a) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using growth_above_threshold hk ha h

/-- Keeping all but a fraction `1/p^e` at each of `h` places gives an
all-length lower bound for the original extremum at dilation `p^h`. -/
theorem upstream_power_dilation {p k e : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p^e ≤ k) (h N : ℕ) :
    (p^e-1)^h * (p^h*Set.IsAPOfLengthFree.maxCard k N) ≤
      (p^e)^h*Set.IsAPOfLengthFree.maxCard k (p^h*N) := by
  simpa only [upstream_maxCard_eq_r hk] using Erdos142PowerDilation.dilation hp hpk h N

/-- Strict growth at a specified three-term dilation below the golden ratio. -/
theorem upstream_sub_golden_growth : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*Set.IsAPOfLengthFree.maxCard 3 N ≤ Set.IsAPOfLengthFree.maxCard 3
      (Erdos142SubGolden.upperEnd*N/Erdos142SubGolden.lowerEnd) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth]
    using Erdos142SubGolden.sub_golden_growth

/-- Eight translated subintervals of an extremizer give strict growth at 647/400. -/
theorem upstream_leaf_growth : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*Set.IsAPOfLengthFree.maxCard 3 N ≤ Set.IsAPOfLengthFree.maxCard 3 (647*N/400) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth]
    using Erdos142LeafPacking.growth

/-- Positive all-scale growth for every real dilation strictly greater than 21/13. -/
theorem upstream_leaf_family {lam : ℝ} (h : 21/13<lam) :
    ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop, c*Set.IsAPOfLengthFree.maxCard 3 N ≤
      Set.IsAPOfLengthFree.maxCard 3 ⌊lam*(N:ℝ)⌋₊ := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth] using
    Erdos142LeafFamily.growth_above h

/-- Reusing a subinterval of the source gives strict growth at 21/13 itself. -/
theorem upstream_tied_leaf : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*Set.IsAPOfLengthFree.maxCard 3 N ≤ Set.IsAPOfLengthFree.maxCard 3 (21*N/13) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth] using
    Erdos142TiedLeaf.growth

/-- An explicit relative increment at a rational dilation strictly below 8/5. -/
theorem upstream_leaf_peeling : ∀ᶠ N : ℕ in atTop,
    (300001/300000:ℝ)*Set.IsAPOfLengthFree.maxCard 3 N ≤
      Set.IsAPOfLengthFree.maxCard 3 (18596183471*N/11622614670) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth] using
    Erdos142LeafPeeling.growth

/-- A fixed positive relative increment at a rational dilation slightly below 11/7. -/
theorem upstream_inner_leaves : ∀ᶠ N : ℕ in atTop,
    ((3*10^8+1)/(3*10^8):ℝ)*Set.IsAPOfLengthFree.maxCard 3 N ≤
      Set.IsAPOfLengthFree.maxCard 3 ((66*3^28-1)*N/(42*3^28)) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3),Erdos142BohrUpper.r_three_eq_roth] using
    Erdos142InnerLeaves.growth

/-- Every fixed progression length has strict growth at some rational
dilation below the positive root of (k−2)λ(λ−1)=1. -/
theorem upstream_growth_below_threshold {k : ℕ} (hk : 3≤k) : ∃ a b : ℕ,
    0<a ∧ a<b ∧ (k-2)*b*(b-a)<a^2 ∧ ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
      c*Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k (b*N/a) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142SubThreshold.below_threshold hk

/-- The iterated polynomial-shell bound on the original interval [1,N]. -/
theorem upstream_power_lower {m k : ℕ} (hm : 3 ≤ m) (hk : 2^m ≤ k) {c : ℝ}
    (hc : Erdos142PowerResult.coefficient m < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.exp (-c*(Real.log N)^((m:ℝ)⁻¹)) ≤
      Set.IsAPOfLengthFree.maxCard k N := by
  have hk2 : 2 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)).trans hk
  simpa only [upstream_maxCard_eq_r hk2] using Erdos142PowerResult.power_bound hm hk hc

/-- The explicit sixteen-term coefficient on the upstream maximum. -/
theorem upstream_sixteen_lower {c : ℝ}
    (hc : 4*(8*Real.log 2*Real.log 3*Real.log 11)^(1/4:ℝ) < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.exp (-c*(Real.log N)^(1/4:ℝ)) ≤
      Set.IsAPOfLengthFree.maxCard 16 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2 ≤ 16)] using
    Erdos142PowerResult.sixteen_bound hc

/-- The endpoint lower coefficient, with a single logarithmic power in the prefactor. -/
theorem upstream_power_lower_exact {m k : ℕ} (hm : 3 ≤ m) (hk : 2^m ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (Real.log N)^((m:ℝ)⁻¹)
      (N:ℝ) ≤ C*t*Real.exp (Erdos142PowerResult.coefficient m*t)*
        Set.IsAPOfLengthFree.maxCard k N := by
  have hk2 : 2 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)).trans hk
  simpa only [upstream_maxCard_eq_r hk2] using Erdos142PowerResult.power_bound_exact hm hk

/-- The classical double-logarithmic upper bound for the original three-term extremum. -/
theorem upstream_roth_le_div_log_log {N : ℕ} (hN : 4 ≤ N) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) ≤ 2048*N/Real.log (Real.log (N:ℝ)) := by
  simpa only [Erdos142Torus.upstream_maxCard_three_eq_rothNumberNat] using
    Erdos142RothUpper.roth_le_div_log_log hN

theorem upstream_doubling_160_137_all {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    160*Set.IsAPOfLengthFree.maxCard k N ≤ 137*Set.IsAPOfLengthFree.maxCard k (2*N) +
      160*Set.IsAPOfLengthFree.maxCard k (N%54) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using doubling_160_137_all hk N

theorem upstream_doubling_eventually_160_137 {k : ℕ} (hk : 3 ≤ k) {c : ℝ}
    (hc : c < 160/137) : ∀ᶠ N : ℕ in atTop, c*Set.IsAPOfLengthFree.maxCard k N ≤
      Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using doubling_eventually_160_137 hk hc

/-- A three-band rearrangement checked for the original interval extremum. -/
theorem upstream_doubling_thirteen_elevenths {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    13*Set.IsAPOfLengthFree.maxCard k N ≤ 11*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142ThreeBandGrowth.all_lengths hk N

/-- A ternary residue construction for progressions of length at least six. -/
theorem upstream_tripling_seven_thirds {k : ℕ} (hk : 6 ≤ k) (N : ℕ) :
    7*Set.IsAPOfLengthFree.maxCard k N ≤ 3*Set.IsAPOfLengthFree.maxCard k (3*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142PowerDilation.tripling_six hk N

theorem upstream_doubling_five {k : ℕ} (hk : 5≤k) (N : ℕ) :
    32*Set.IsAPOfLengthFree.maxCard k N ≤ 21*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142LongDoubling.five hk N

theorem upstream_doubling_six {k : ℕ} (hk : 6≤k) (N : ℕ) :
    18*Set.IsAPOfLengthFree.maxCard k N ≤ 11*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142IndependentBands.six_and_longer hk N

theorem upstream_doubling_above_golden : ∃z : ℝ, (1+Real.sqrt 5)/2<z ∧ ∀k≥6, ∀N : ℕ,
    z*Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k (2*N) := by
  obtain ⟨z,larger,all⟩ := Erdos142StrictSixDoubling.uniform
  exact ⟨z,larger,fun k hk N=> by
    simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using all k hk N⟩

/-- Dilation by thirteen with the low digit chosen using the source parity. -/
theorem upstream_parity_thirteen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    9*Set.IsAPOfLengthFree.maxCard k N ≤ 2*Set.IsAPOfLengthFree.maxCard k (13*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142ParityDigits.thirteen hk N

theorem upstream_parity_fifteen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    5*Set.IsAPOfLengthFree.maxCard k N ≤ Set.IsAPOfLengthFree.maxCard k (15*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142ParityDigits.fifteen hk N

theorem upstream_parity_seventeen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    11*Set.IsAPOfLengthFree.maxCard k N ≤ 2*Set.IsAPOfLengthFree.maxCard k (17*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142ParityDigits.seventeen hk N

theorem upstream_doubling_three_halves_exact {k : ℕ} (hk : 4 ≤ k) (N : ℕ) :
    3*Set.IsAPOfLengthFree.maxCard k N ≤ 2*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using doubling_three_halves_exact hk N

theorem upstream_doubling_relative_bound {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (2*(k/2))*Set.IsAPOfLengthFree.maxCard k N ≤
      (k/2+1)*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using doubling_relative_bound hk N

theorem upstream_linear_profile_gap {k : ℕ} (hk : 3 ≤ k) {u N : ℕ} (hu : u ≤ N) :
    |(N:ℝ)*Set.IsAPOfLengthFree.maxCard k u-(u:ℝ)*Set.IsAPOfLengthFree.maxCard k N| ≤
      (N:ℝ)*Set.IsAPOfLengthFree.maxCard k (2*N/(k-1)) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using linear_profile_gap hk hu

theorem upstream_linear_profile_relative {k : ℕ} (hk : 3 ≤ k) {u N : ℕ} (hu : u ≤ N) :
    ((k/2:ℕ):ℝ)*|(N:ℝ)*Set.IsAPOfLengthFree.maxCard k u-
      (u:ℝ)*Set.IsAPOfLengthFree.maxCard k N| ≤ 2*(N:ℝ)*Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2 ≤ k)] using linear_profile_relative hk hu

/-- The four-term torus mask gives an explicit coefficient on the upstream extremum. -/
theorem upstream_four_lower {k : ℕ} (hk : 4≤k) {c : ℝ}
    (hc : 2*Real.sqrt (Real.log (81/25)) < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.exp (-c*Real.sqrt (Real.log N)) ≤ Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142FourMask.four_lower hk hc

/-- The finite schedule gives the Rankin exponent for every original progression length. -/
theorem upstream_every_length {k : ℕ} (hk : 3≤k) :
    let n := Nat.clog 2 k-1
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+1 : ℕ)
      let t := (Real.log N)^m⁻¹
      (N:ℝ) ≤ C*t*Real.exp (m*(Erdos142MultiAsymptotic.weight
        (Erdos142FlexibleResult.radices (fun _ => 0) 0 n))^m⁻¹*t)*Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142FlexibleResult.every_length hk

open scoped Topology Asymptotics

/-- The relative periodic error for the original interval extremum is
uniform in its positive length and tends to zero as k increases. -/
theorem upstream_periodic_error {k N : ℕ} (hk : 3≤k) (hn : 0<N) :
    0≤1-(N:ℝ)*Periodic.rho k N/Set.IsAPOfLengthFree.maxCard k N ∧
    1-(N:ℝ)*Periodic.rho k N/Set.IsAPOfLengthFree.maxCard k N≤4/((k:ℝ)+2) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142PrimeWindows.uniform hk hn

theorem upstream_periodic_growing (N : ℕ→ℕ) (hn : ∀k,0<N k) :
    Tendsto (fun k : ℕ=>(N k:ℝ)*Periodic.rho k (N k)/Set.IsAPOfLengthFree.maxCard k (N k))
      atTop (𝓝 1) := by
  apply (Erdos142PrimeWindows.growing N hn).congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [upstream_maxCard_eq_r hk]

/-- The periodic candidate is an upstream asymptotic equivalent conditional on dyadic stabilization. -/
theorem upstream_equivalent_of_doubling {k : ℕ} (hk : 2≤k)
    (h : Tendsto (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k (2*n):ℝ)/(2*Set.IsAPOfLengthFree.maxCard k n))
      atTop (𝓝 1)) :
    (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*Periodic.rho k n) := by
  simp only [upstream_maxCard_eq_r hk] at h ⊢
  exact Periodic.equivalent_of_doubling hk h

/-- A limit at any one real dilation greater than one forces the periodic
equivalent and determines the numerical value of the limit. -/
theorem upstream_equivalent_of_one_limit {k : ℕ} (hk : 3≤k) {a b : ℝ} (ha : 1<a)
    (h : Tendsto (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k ⌊a*n⌋₊:ℝ)/
      Set.IsAPOfLengthFree.maxCard k n) atTop (𝓝 b)) :
    b=a ∧ (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ => (n:ℝ)*Periodic.rho k n) := by
  simp only [upstream_maxCard_eq_r (by omega : 2≤k)] at h ⊢
  exact Erdos142SingleDilation.of_one_limit hk ha h

/-- The single optimal guard uses the independently evaluated periodic densities. -/
theorem upstream_equivalent_iff_optimal_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ=>(n:ℝ)*Periodic.rho k n)) ↔
    Tendsto (fun n : ℕ=>(Erdos142PaddingEnvelope.guard k n:ℝ)/n) atTop (𝓝 0) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using
    Erdos142PaddingEnvelope.canonical_iff_optimal_guard hk

theorem upstream_equivalent_iff_rational_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ=>(n:ℝ)*(Erdos142FiniteCycles.value k n:ℝ))) ↔
    Tendsto (fun n : ℕ=>(Erdos142PaddingEnvelope.rationalGuard k n:ℝ)/n) atTop (𝓝 0) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k),
    Erdos142FiniteCycles.value_eq (by omega : 2≤k)] using
    Erdos142PaddingEnvelope.canonical_iff_rational_guard hk

/-- A finite-window cutoff selected from powers of two tests the equivalent
on the original extremal function. -/
theorem upstream_equivalent_iff_finite_window_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ=>(n:ℝ)*(Erdos142WindowDP.periodicValue k n:ℝ))) ↔
    Tendsto (fun n : ℕ=>(Erdos142FiniteWindowEnvelope.guard k n:ℝ)/n) atTop (𝓝 0) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k),Erdos142WindowDP.periodicValue_eq (by omega : 2≤k)]
    using Erdos142FiniteWindowEnvelope.canonical_iff_guard hk

theorem upstream_finite_window_sharp_iff {k : ℕ} (hk : 3≤k) :
    Tendsto (fun n : ℕ=>(Erdos142FiniteWindowEnvelope.estimate k n:ℝ)/
      Set.IsAPOfLengthFree.maxCard k n) atTop (𝓝 1) ↔
    ((fun n : ℕ=>(Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ=>(n:ℝ)*(Erdos142WindowDP.periodicValue k n:ℝ))) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k),Erdos142WindowDP.periodicValue_eq (by omega : 2≤k)]
    using Erdos142FiniteWindowEnvelope.sharp_iff hk

theorem upstream_fibonacci_dilation {k : ℕ} (hk : 4≤k) (h N : ℕ) :
    Nat.fib (h+3)*Set.IsAPOfLengthFree.maxCard k N ≤ 2*Set.IsAPOfLengthFree.maxCard k (2^h*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142OverlappingDigits.fibonacci hk h N

theorem upstream_sixfold {k : ℕ} (hk : 3≤k) (N : ℕ) :
    5*Set.IsAPOfLengthFree.maxCard k N ≤ 2*Set.IsAPOfLengthFree.maxCard k (6*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142ParityDigits.six hk N

theorem upstream_five_doubling_with_remainder {k : ℕ} (hk : 5≤k) (N : ℕ) :
    84*Set.IsAPOfLengthFree.maxCard k N ≤ 55*Set.IsAPOfLengthFree.maxCard k (2*N)
      + 84*Set.IsAPOfLengthFree.maxCard k (N%30) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142IndependentBands.five_all hk N

theorem upstream_four_quadrupling {k : ℕ} (hk : 4≤k) (N : ℕ) :
    13*Set.IsAPOfLengthFree.maxCard k N ≤ 5*Set.IsAPOfLengthFree.maxCard k (4*N)
      + 13*Set.IsAPOfLengthFree.maxCard k (N%6) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142WideDilation.four hk N

theorem upstream_five_tripling {k : ℕ} (hk : 5≤k) (N : ℕ) :
    300*Set.IsAPOfLengthFree.maxCard k N ≤ 137*Set.IsAPOfLengthFree.maxCard k (3*N)
      + 300*Set.IsAPOfLengthFree.maxCard k (N%60) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142WideDilation.five hk N

theorem upstream_four_quadrupling_exact {k : ℕ} (hk : 4≤k) (N : ℕ) :
    13*Set.IsAPOfLengthFree.maxCard k N ≤ 5*Set.IsAPOfLengthFree.maxCard k (4*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142WideDilation.four_exact hk N

theorem upstream_five_tripling_exact {k : ℕ} (hk : 5≤k) (N : ℕ) :
    300*Set.IsAPOfLengthFree.maxCard k N ≤ 137*Set.IsAPOfLengthFree.maxCard k (3*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142WideDilation.five_exact hk N

theorem upstream_five_doubling_exact {k : ℕ} (hk : 5≤k) (N : ℕ) :
    84*Set.IsAPOfLengthFree.maxCard k N ≤ 55*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142WideDilation.doubling_exact hk N

theorem upstream_mixed_prime {k p : ℕ} (hp : p.Prime) (h : 2*p≤k) (N : ℕ) :
    (p-1)*Set.IsAPOfLengthFree.maxCard k N + Set.IsAPOfLengthFree.maxCard (k/p) N
      ≤ Set.IsAPOfLengthFree.maxCard k (p*N) := by
  have pos := hp.pos
  have len : 2≤k/p := (Nat.le_div_iff_mul_le pos).mpr h
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k),upstream_maxCard_eq_r len] using
    Erdos142MixedLengths.prime hp (by omega : p≤k) N

theorem upstream_equivalent_of_length_ratio {k p : ℕ} (hp : p.Prime) (h : 2*p≤k)
    (limit : Tendsto (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard (k/p) n:ℝ)/
      Set.IsAPOfLengthFree.maxCard k n) atTop (𝓝 1)) :
    (fun n : ℕ => (Set.IsAPOfLengthFree.maxCard k n:ℝ)) ~[atTop]
      (fun n : ℕ => (n:ℝ)*Periodic.rho k n) := by
  have pos := hp.one_lt
  have len : 2≤k/p := (Nat.le_div_iff_mul_le hp.pos).mpr h
  simp only [upstream_maxCard_eq_r (by omega : 2≤k),upstream_maxCard_eq_r len] at limit ⊢
  exact Erdos142MixedLengths.equivalent_of_length_ratio (by omega) hp (by omega) limit

theorem upstream_growth_or_length_gap {k N u q : ℕ} (hk : 3≤k) (cover : N≤q*u) :
    q*Set.IsAPOfLengthFree.maxCard (k-1) N + Set.IsAPOfLengthFree.maxCard k N ≤
      q*Set.IsAPOfLengthFree.maxCard k (N+(u-1)+u) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k),upstream_maxCard_eq_r (by omega : 2≤k-1)]
    using Erdos142MixedLengths.growth_or_length_gap (by omega : 2≤k) cover

theorem upstream_doubling_160_137_exact {k : ℕ} (hk : 3≤k) (N : ℕ) :
    160*Set.IsAPOfLengthFree.maxCard k N ≤ 137*Set.IsAPOfLengthFree.maxCard k (2*N) := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using doubling_160_137_exact hk N

/-- Dahia's explicit Szemerédi bound for the upstream interval extremum. -/
theorem upstream_density_lt_of_ack {k N : ℕ} (hk : 3≤k) {δ : ℝ} (hd : 0<δ)
    (hn : ack (4*k+1) (k+⌈1/δ⌉₊)≤N) :
    (Set.IsAPOfLengthFree.maxCard k N:ℝ)<δ*N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using density_lt_of_ack hk hd hn

theorem upstream_density_tendsto_zero {k : ℕ} (hk : 3≤k) :
    Tendsto (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N:ℝ)/N) atTop (𝓝 0) := by
  simp only [upstream_maxCard_eq_r (by omega : 2≤k)]
  exact density_tendsto_zero hk

theorem upstream_masked_every_length {k : ℕ} (hk : 4≤k) :
    let n := Nat.clog 2 k-2
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+2 : ℕ)
      let t := (Real.log N)^m⁻¹
      (N:ℝ) ≤ C*t^2*Real.exp (m*(2*Real.log (9/5)*Erdos142MultiAsymptotic.weight
        (Erdos142FlexibleResult.radices (fun _ => 0) 1 n))^m⁻¹*t)*Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142MaskedResult.every_length hk

theorem upstream_eleven_endpoint {k : ℕ} (hk : 11≤k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (Real.log N)^((4:ℝ)⁻¹)
      (N:ℝ)≤C*t*Real.exp (4*(8*Real.log (5/3)*Real.log (3000/751)*Real.log 16)^((4:ℝ)⁻¹)*t)*
        Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [upstream_maxCard_eq_r (by omega : 2≤k)] using Erdos142QuadraticResult.eleven_endpoint hk

theorem upstream_three_exact :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*Real.sqrt (Real.sqrt (Real.log N))*
        Real.exp (-(2*Real.sqrt (Real.log (1/Erdos142Torus.certifiedArea))*Real.sqrt (Real.log N))) ≤
        Set.IsAPOfLengthFree.maxCard 3 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142PlanarSlab.three_exact

theorem upstream_four_exact :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*Real.sqrt (Real.sqrt (Real.log N))*
        Real.exp (-(2*Real.sqrt (Real.log (81/25))*Real.sqrt (Real.log N))) ≤
        Set.IsAPOfLengthFree.maxCard 4 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤4)] using Erdos142PlanarSlab.four_exact

/-- A thin-shell lower bound expressed directly with the upstream maximum. -/
def UpstreamBound (k m : ℕ) (I w : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
    let t := (Real.log N)^((m:ℝ)⁻¹)
    c*N*t^I*Real.exp (-((m:ℝ)*w^((m:ℝ)⁻¹)*t)) ≤ Set.IsAPOfLengthFree.maxCard k N

theorem upstream_of_slab_bound {k m : ℕ} {I w : ℝ} (hk : 2≤k)
    (h : Erdos142SlabResult.Bound k m I w) : UpstreamBound k m I w := by
  simpa only [UpstreamBound,Erdos142SlabResult.Bound,upstream_maxCard_eq_r hk] using h

theorem upstream_fold_every_length {k : ℕ} (hk : 5≤k) :
    let n := Nat.clog 2 k-2
    UpstreamBound k (n+2) (1/2:ℝ) (2*Real.log (Erdos142FoldResult.factor k)*
      Erdos142MultiAsymptotic.weight (Erdos142FlexibleResult.radices (fun _ => 0) 1 n)) :=
  upstream_of_slab_bound (by omega) (Erdos142FoldResult.every_length hk)

theorem upstream_fold_eight {k : ℕ} (hk : 8≤k) :
    UpstreamBound k 3 (1/2:ℝ) (4*Real.log (Erdos142FoldResult.factor k)*Real.log 3) :=
  upstream_of_slab_bound (by omega) (Erdos142FoldResult.eight_endpoint hk)

/-- The parabola construction lowers the exponential cost for eight terms. -/
theorem upstream_quartic_eight {C : ℝ}
    (hc : 3*(2*Real.log (48/31)*Real.log 4)^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (Real.log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*Real.exp (-C*t) ≤ Set.IsAPOfLengthFree.maxCard 8 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤8)] using Erdos142QuarticResult.eight hc

theorem upstream_binary_seven {C : ℝ}
    (hc : 3*(4*Real.log (14/9)*Real.log 4*(1-Erdos142SevenResult.exponent))^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (Real.log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*Real.exp (-C*t) ≤ Set.IsAPOfLengthFree.maxCard 7 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤7)] using Erdos142SevenResult.seven hc

theorem upstream_potential_seven {C : ℝ}
    (hc : 3*(4*Real.log (14/9)*Real.log 4*(1-Erdos142DigitPotentialResult.exponent))^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (Real.log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*Real.exp (-C*t) ≤ Set.IsAPOfLengthFree.maxCard 7 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤7)] using Erdos142DigitPotentialResult.seven hc

theorem upstream_graph_sixteen {C : ℝ}
    (hc : 4*(4*Real.log (700/503)*Real.log (3000/751)*Real.log 16)^((4:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (Real.log N)^((4:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*Real.exp (-C*t) ≤ Set.IsAPOfLengthFree.maxCard 16 N := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤16)] using Erdos142DegreeEightResult.sixteen hc

theorem upstream_fold_eleven {k : ℕ} (hk : 11≤k) :
    UpstreamBound k 4 (1/2:ℝ) (8*Real.log (3/2)*Real.log (3000/751)*Real.log 16) :=
  upstream_of_slab_bound (by omega) (Erdos142FoldResult.eleven_endpoint hk)

theorem upstream_fold_sixteen {k : ℕ} (hk : 16≤k) :
    UpstreamBound k 4 (1/2:ℝ) (8*Real.log (3/2)*Real.log 3*Real.log 11) :=
  upstream_of_slab_bound (by omega) (Erdos142FoldResult.sixteen_endpoint hk)

theorem upstream_cells_sixteen {k : ℕ} (hk : 16≤k) :
    UpstreamBound k 4 (1/2:ℝ) (8*Real.log (42/29)*Real.log 3*Real.log 11) :=
  upstream_of_slab_bound (by omega) (Erdos142CellResult.sixteen_endpoint hk)

theorem upstream_lift_sixteen {k : ℕ} (hk : 16≤k) :
    UpstreamBound k 4 (1/2:ℝ) (8*Real.log (700/503)*Real.log 3*Real.log 11) :=
  upstream_of_slab_bound (by omega) (Erdos142LiftResult.sixteen_bands hk)

theorem upstream_lift_every_length {k : ℕ} (hk : 16≤k) :
    let n := Nat.clog 2 k-2
    UpstreamBound k (n+2) (1/2:ℝ) (2*Real.log (700/503)*Erdos142MultiAsymptotic.weight
      (Erdos142FlexibleResult.radices (fun _ => 0) 1 n)) :=
  upstream_of_slab_bound (by omega) (Erdos142LiftResult.every_length_above_sixteen hk)

/-- Explicit Bohr-set upper bound on the original three-term extremum. -/
theorem upstream_roth_bohr {N : ℕ} (hN : 3≤N) :
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      (4*10^9)*N*Real.sqrt ((1+Real.log (Real.log N))/Real.log N) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142BohrResult.interval hN

/-- The quasipolynomial Roth bound on the original interval maximum. -/
theorem upstream_roth_km (N : ℕ) :
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      4*N*Real.exp (1-(Real.log N)^((12:ℝ)⁻¹)/3000000) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResult.interval N

theorem upstream_roth_km_eventually : ∀ᶠ N : ℕ in atTop,
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      N*Real.exp (-(Real.log N)^((12:ℝ)⁻¹)/6000000) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResult.eventually_interval

/-- Ninth-root decay for the original three-term interval maximum. -/
theorem upstream_roth_nine (N : ℕ) :
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      4*N*Real.exp (1-(Real.log N)^((9:ℝ)⁻¹)/300000000) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResultNine.interval N

theorem upstream_roth_nine_eventually : ∀ᶠ N : ℕ in atTop,
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      N*Real.exp (-(Real.log N)^((9:ℝ)⁻¹)/600000000) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResultNine.eventually_interval

/-- Sixth-root decay with the iterated logarithmic correction on the original maximum. -/
theorem upstream_roth_six (N : ℕ) :
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      4*N*Real.exp (1-(Real.log N/(1+Real.log (Real.log N)))^((6:ℝ)⁻¹)/10^172) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResultSix.interval N

theorem upstream_roth_six_eventually : ∀ᶠ N : ℕ in atTop,
    (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) ≤
      N*Real.exp (-(Real.log N/(1+Real.log (Real.log N)))^((6:ℝ)⁻¹)/(2*10^172)) := by
  simpa only [upstream_maxCard_eq_r (by decide : 2≤3)] using Erdos142KMResultSix.eventually_interval

end Erdos142General
