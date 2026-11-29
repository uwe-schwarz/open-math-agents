import Erdos142TorusDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A uniformly translated finite list of points hits a measurable torus block with
expected multiplicity equal to its area times the length of the list. -/

noncomputable section
namespace Erdos142Torus
open MeasureTheory Set

def wrapAdd (b t : Point) : Point := (Int.fract (b.1+t.1), Int.fract (b.2+t.2))

def hitIndices {ι : Type*} (s : Finset ι) (t : ι → Point) (T : Set Point) (b : Point) :
    Finset ι := by classical exact s.filter (fun i => wrapAdd b (t i) ∈ T)

private abbrev intervalVolume : Measure ℝ := volume.restrict (Ico 0 1)

private theorem fract_shift (t : ℝ) :
    MeasurePreserving (fun b : ℝ => Int.fract (b+t)) intervalVolume intervalVolume := by
  let quotient : ℝ → UnitAddCircle := (↑)
  let repr (b : UnitAddCircle) : ℝ := ((AddCircle.equivIco 1 0 b).val)
  have hq : MeasurePreserving quotient intervalVolume volume := by
    rw [intervalVolume, restrict_Ico_eq_restrict_Ioc]
    simpa [quotient] using UnitAddCircle.measurePreserving_mk 0
  have hr : Measurable repr :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hrepr (x : ℝ) : repr (quotient x) = Int.fract x := by
    change ((AddCircle.equivIco 1 0 (x : UnitAddCircle)).val) = Int.fract x
    nth_rw 1 [← AddCircle.coe_fract x]
    have hx : Int.fract x ∈ Ico 0 (0 + 1) := ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one x⟩
    rw [AddCircle.equivIco_coe_eq hx]
  have hp : MeasurePreserving repr volume intervalVolume := by
    refine ⟨hr, ?_⟩
    rw [← hq.map_eq, Measure.map_map hr hq.measurable]
    calc
      _ = Measure.map id intervalVolume := Measure.map_congr (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0 : ℝ)) (b := 1))] with x hx
        exact (hrepr x).trans (Int.fract_eq_self.mpr hx))
      _ = _ := Measure.map_id
  have ht := hp.comp ((measurePreserving_add_right volume (quotient t)).comp hq)
  convert ht using 1
  funext x
  exact (hrepr (x+t)).symm

private abbrev squareVolume : Measure Point :=
  volume.restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)

private theorem square_shift (t : Point) :
    MeasurePreserving (fun b => wrapAdd b t) squareVolume squareVolume := by
  have h := (fract_shift t.1).prod (fract_shift t.2)
  unfold squareVolume
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  exact h

theorem exists_offset {ι : Type*} (s : Finset ι) (t : ι → Point) {T : Set Point}
    (hT : MeasurableSet T) (hunit : T ⊆ Ico 0 1 ×ˢ Ico 0 1) :
    ∃ b : Point, volume.real T * s.card ≤ ((hitIndices s t T b).card : ℝ) := by
  classical
  let : IsProbabilityMeasure squareVolume :=
    ⟨by simp [squareVolume, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico]⟩
  let event (i : ι) := (fun b => wrapAdd b (t i)) ⁻¹' T
  have hmeas (i : ι) : MeasurableSet (event i) := (square_shift _).measurable hT
  have hmeasure (i : ι) : squareVolume (event i) = volume T := by
    change squareVolume ((fun b => wrapAdd b (t i)) ⁻¹' T) = volume T
    rw [(square_shift _).measure_preimage hT.nullMeasurableSet]
    exact (Measure.restrict_apply hT).trans (congrArg volume (inter_eq_left.mpr hunit))
  let f (i : ι) := (event i).indicator (1 : Point → ℝ)
  have hfi (i : ι) : Integrable (f i) squareVolume := (integrable_const 1).indicator (hmeas i)
  have hfint (i : ι) : ∫ b, f i b ∂squareVolume = volume.real T := by
    change (∫ b, (event i).indicator (1 : Point → ℝ) b ∂squareVolume) = _
    rw [integral_indicator_one (hmeas i), measureReal_def, hmeasure, measureReal_def]
  obtain ⟨b, hb⟩ := exists_integral_le (integrable_finsetSum s fun i _ => hfi i)
  refine ⟨b, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hfi i)] at hb
  simp only [hfint, Finset.sum_const, nsmul_eq_mul] at hb
  rw [mul_comm] 
  convert hb using 1
  simp [hitIndices, f, event, Set.indicator, Finset.sum_boole]

end Erdos142Torus
