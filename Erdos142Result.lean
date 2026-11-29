import Erdos142TorusArea
import Erdos142TorusAsymptotic
import Erdos142TorusFinite

/-!
# A quantitative lower bound for the three-term case of Erdős problem 142

The polygon has a certified area strictly larger than 7/24. A separated
radix orbit transfers the planar construction to subsets of integer intervals.
-/

namespace Erdos142Torus

noncomputable def certifiedArea : ℝ := 7/24 + 2628/1000000

/-- The finite construction applies to every interval fitting in the radix grid. -/
theorem radix_lower : RadixCountingBound (fun N => rothNumberNat N) certifiedArea blockBound := by
  intro m d N hm _hd hN
  exact finite_lower_of_area (by norm_num [certifiedArea]) block_volume_real_lower
    measurable_block block_unit hm hN

/-- Unconditional bound for the actual extremal function of three-term progressions. -/
theorem roth_improved_lower {c : ℝ} (hc : 2 * Real.sqrt (Real.log (1/certifiedArea)) < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log N)) ≤ rothNumberNat N := by
  apply eventually_lower_of_radix_counting (by norm_num [certifiedArea])
    (by norm_num [certifiedArea]) _ radix_lower hc
  unfold blockBound oldBound
  positivity

/-- The exponential threshold in the certified bound is below the 7/24 threshold. -/
theorem improved_threshold :
    2 * Real.sqrt (Real.log (1/certifiedArea)) < 2 * Real.sqrt (Real.log (24/7)) := by
  have hpos : 0 < Real.log (1 / certifiedArea) := Real.log_pos (by norm_num [certifiedArea])
  have hlog : Real.log (1/certifiedArea) < Real.log (24/7) :=
    Real.strictMonoOn_log (by norm_num [certifiedArea]) (by norm_num)
      (by norm_num [certifiedArea])
  have h := Real.sqrt_lt_sqrt hpos.le hlog
  linarith

end Erdos142Torus
