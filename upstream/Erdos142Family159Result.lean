import OAI.Combinatorics.Progressions.Results.Conclusions
import upstream.Erdos142Family159Transfer

/-! The quantitative bound actually stated in the Lean source of OpenAI/math
family 159, commit 3344da59991ed94f9ba711217b29c1d760badfa6, written for the
extremal function in the original Erdős problem. -/

namespace Erdos142Family159

theorem all_lengths_upper {k : ℕ} (hk : 3 ≤ k) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) :=
  quantitative_transfer OAI.Erdos3.manuscriptQuantitativeDensityTheorem hk

/-- Every length has arbitrarily large dyadic scales at which packing two
extremizers loses at least the indicated logarithmic density. -/
theorem all_lengths_dyadic_drops {k : ℕ} (hk : 3 ≤ k) :
    ∃ b η : ℝ, 0 < b ∧ 0 < η ∧ ∀ J : ℕ, ∃ j ≥ J,
      b * (Real.log ((j:ℝ)*Real.log 2)) ^ η / ((j:ℝ)+1) ≤
        Real.log (2 * (Set.IsAPOfLengthFree.maxCard k (2^j):ℝ) /
          Set.IsAPOfLengthFree.maxCard k (2^(j+1))) :=
  dyadic_drop_transfer OAI.Erdos3.manuscriptQuantitativeDensityTheorem hk

end Erdos142Family159
