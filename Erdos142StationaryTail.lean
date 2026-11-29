import Mathlib

/-! Equal one-dimensional marginals of a symmetric progression force mass through
every sufficiently large truncation scale. All expectation hypotheses use bounded functions. -/

namespace Erdos142StationaryTail

open MeasureTheory Filter Set

/-- The absolute value truncated at radius R. -/
def cap (R x : ℝ) : ℝ := min |x| R

/-- Local Jensen gain from trajectories entirely inside the truncation window. -/
noncomputable def localGain (R y d : ℝ) : ℝ :=
  if |y|+|d| ≤ R then max (|d|-|y|) 0 else 0

/-- Only the average of the two endpoint expectations is needed. -/
def StationaryCaps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y D : Ω → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    (∫ x, cap R (Y x+D x) ∂μ) + (∫ x, cap R (Y x-D x) ∂μ) = 2*(∫ x, cap R (Y x) ∂μ)

theorem localGain_nonneg (R y d : ℝ) : 0 ≤ localGain R y d := by
  unfold localGain
  split_ifs <;> positivity

theorem localGain_mono {S T : ℝ} (hST : S ≤ T) (y d : ℝ) :
    localGain S y d ≤ localGain T y d := by
  unfold localGain
  split_ifs <;> first | positivity | linarith

private theorem abs_bounds (y d : ℝ) :
    2*|y| ≤ |y+d|+|y-d| ∧ 2*|d| ≤ |y+d|+|y-d| := by
  constructor
  · have h := abs_add_le (y+d) (y-d)
    rwa [show y+d+(y-d)=2*y by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  · have h := abs_sub (y+d) (y-d)
    rwa [show y+d-(y-d)=2*d by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h

/-- The pointwise cutoff inequality; it also applies to nonstationary triples. -/
theorem pointwise {T : ℝ} (hT : 0 ≤ T) (y d : ℝ) :
    2*(localGain T y d + cap (T/2) y) ≤ cap T (y+d)+cap T (y-d) := by
  obtain ⟨hy,hd⟩ := abs_bounds y d
  have hsmall := min_le_left |y| (T/2)
  have hlarge := min_le_right |y| (T/2)
  unfold cap localGain
  split_ifs with h
  · rw [min_eq_left ((abs_add_le _ _).trans h),min_eq_left ((abs_sub _ _).trans h)]
    rcases le_total (|d|-|y|) 0 with hh|hh
    · rw [max_eq_right hh]; linarith
    · rw [max_eq_left hh]; linarith
  · by_cases hp : |y+d| ≤ T
    · rw [min_eq_left hp]
      by_cases hn : |y-d| ≤ T
      · rw [min_eq_left hn]; linarith
      · rw [min_eq_right (le_of_not_ge hn)]; linarith [abs_nonneg (y+d)]
    · rw [min_eq_right (le_of_not_ge hp)]
      linarith [le_min (abs_nonneg (y-d)) hT]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y D : Ω → ℝ}

private theorem integrable_cap (hY : Measurable Y) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun x => cap T (Y x)) μ := by
  have hm : Measurable (fun x => cap T (Y x)) := hY.abs.min measurable_const
  apply (integrable_const T).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,cap,abs_of_nonneg (le_min (abs_nonneg _) hT)]
    exact min_le_right _ _

private theorem integrable_localGain (hY : Measurable Y) (hD : Measurable D)
    {T : ℝ} (hT : 0 ≤ T) : Integrable (fun x => localGain T (Y x) (D x)) μ := by
  have hm : Measurable (fun x => localGain T (Y x) (D x)) := by
    unfold localGain
    exact Measurable.ite (measurableSet_le (hY.abs.add hD.abs) measurable_const)
      ((hD.abs.sub hY.abs).max measurable_const) measurable_const
  apply (integrable_const T).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (localGain_nonneg ..)]
    unfold localGain
    split_ifs with h
    · exact max_le (by linarith [abs_nonneg (Y x)]) hT
    · exact hT

omit [IsFiniteMeasure μ] in
/-- Equal endpoint and center marginal laws supply the bounded expectation hypothesis. -/
theorem stationaryCaps_of_identDistrib
    (hp : ProbabilityTheory.IdentDistrib (fun x => Y x+D x) Y μ μ)
    (hn : ProbabilityTheory.IdentDistrib (fun x => Y x-D x) Y μ μ) : StationaryCaps μ Y D := by
  intro R _
  have hc : Measurable (cap R) := measurable_id.abs.min measurable_const
  have h₁ := (hp.comp hc).integral_eq
  have h₂ := (hn.comp hc).integral_eq
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁,h₂]
  ring

/-- Every octave of the truncated first moment pays the local Jensen gain. -/
theorem octave (hY : Measurable Y) (hD : Measurable D) (hs : StationaryCaps μ Y D)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ x, localGain T (Y x) (D x) ∂μ) ≤
      (∫ x, cap T (Y x) ∂μ) - (∫ x, cap (T/2) (Y x) ∂μ) := by
  have hg := integrable_localGain (μ := μ) hY hD hT
  have hc := integrable_cap (μ := μ) hY (show 0 ≤ T/2 by linarith)
  have hp := integrable_cap (μ := μ) (hY.add hD) hT
  have hn := integrable_cap (μ := μ) (hY.sub hD) hT
  have hh := integral_mono ((hg.add hc).const_mul 2) (hp.add hn)
    (fun x => pointwise hT (Y x) (D x))
  change Integrable (fun x => cap T (Y x+D x)) μ at hp
  change Integrable (fun x => cap T (Y x-D x)) μ at hn
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_add hg hc,integral_add hp hn] at hh
  linarith [hs T hT]

/-- At each radius, the tail probability times the radius dominates the local gain
of all triples that fit within twice that radius. -/
theorem tail_mass (hY : Measurable Y) (hD : Measurable D) (hs : StationaryCaps μ Y D)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, localGain (2*R) (Y x) (D x) ∂μ) ≤ R*μ.real {x | R < |Y x|} := by
  have h2 : 0 ≤ 2*R := by positivity
  have hh := octave hY hD hs h2
  rw [show 2*R/2=R by ring] at hh
  have hE : MeasurableSet {x | R < |Y x|} := measurableSet_lt measurable_const hY.abs
  rw [← integral_sub (integrable_cap hY h2) (integrable_cap hY hR)] at hh
  have hi : Integrable (({x | R < |Y x|} : Set Ω).indicator (fun _ => R)) μ :=
    (integrable_const R).indicator hE
  have hupper := integral_mono ((integrable_cap (μ:=μ) hY h2).sub (integrable_cap hY hR)) hi
    (show ∀ x, cap (2*R) (Y x)-cap R (Y x) ≤ ({x | R < |Y x|} : Set Ω).indicator (fun _ => R) x by
      intro x
      by_cases hl : R < |Y x|
      · rw [indicator_of_mem hl,cap,cap,min_eq_right hl.le]
        linarith [min_le_right |Y x| (2*R)]
      · rw [indicator_of_notMem hl,cap,cap,min_eq_left (le_of_not_gt hl),
          min_eq_left (by linarith : |Y x| ≤ 2*R)]
        simp)
  simpa only [Pi.sub_apply, integral_indicator_const _ hE,smul_eq_mul,mul_comm] using hh.trans hupper

/-- A mass J visible at one radius yields at least nJ growth after n doublings. -/
theorem dyadic_growth (hY : Measurable Y) (hD : Measurable D) (hs : StationaryCaps μ Y D)
    {R J : ℝ} (hR : 0 ≤ R) (hJ : J ≤ ∫ x, localGain R (Y x) (D x) ∂μ) (n : ℕ) :
    (∫ x, cap R (Y x) ∂μ) + n*J ≤ ∫ x, cap (R*2^n) (Y x) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hT : R ≤ R*2^(n+1) := le_mul_of_one_le_right hR (one_le_pow₀ (by norm_num))
    have hg := integral_mono (integrable_localGain (μ:=μ) hY hD hR)
      (integrable_localGain hY hD (hR.trans hT)) (fun x => localGain_mono hT (Y x) (D x))
    have hh := octave hY hD hs (hR.trans hT)
    rw [show R*2^(n+1)/2=R*2^n by rw [pow_succ]; ring] at hh
    push_cast
    linarith

/-- In an integer-valued law, any fixed moving atom with bounded step witnesses growth
after translating that atom to the origin. The event need not exhaust the atom. -/
theorem dyadic_growth_of_event (hY : Measurable Y) (hD : Measurable D) (hs : StationaryCaps μ Y D)
    {R : ℝ} (hR : 0 ≤ R) {E : Set Ω} (hE : MeasurableSet E)
    (hm : ∀ x ∈ E, Y x=0 ∧ 1 ≤ |D x| ∧ |D x| ≤ R) (n : ℕ) :
    (∫ x, cap R (Y x) ∂μ) + n*μ.real E ≤ ∫ x, cap (R*2^n) (Y x) ∂μ := by
  apply dyadic_growth hY hD hs hR _ n
  rw [← integral_indicator_one hE]
  apply integral_mono ((integrable_const (1:ℝ)).indicator hE) (integrable_localGain hY hD hR)
  intro x
  by_cases hx : x ∈ E
  · obtain ⟨hy,hd,hu⟩ := hm x hx
    simpa [hx,localGain,hy,hu] using (hd.trans (le_max_left |D x| 0))
  · simpa [hx] using localGain_nonneg R (Y x) (D x)

end Erdos142StationaryTail
