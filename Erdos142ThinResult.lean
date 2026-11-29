import Erdos142AlternatingTerminal
import Erdos142SlabResult

/-! Thin-shell endpoints for the alternating quadratic and quartic constructions. -/

namespace Erdos142ThinResult
open Real Erdos142FlexibleRadix Erdos142SlabResult

theorem eight_endpoint {k : ℕ} (hk : 8≤k) :
    Bound k 3 (1/2:ℝ) (4*log (7/4)*log 3) := by
  apply eight_of_terminal hk
  simpa only [radix_two_one,Nat.cast_ofNat] using
    Erdos142AlternatingTerminal.alternating (k:=k) (D:=2) (a:=0) (s:=1)
      (by decide) hk (by decide) (by decide)

theorem sixteen_endpoint {k : ℕ} (hk : 16≤k) :
    Bound k 4 (1/2:ℝ) (8*log (45/28)*log 3*log 11) := by
  apply sixteen_of_terminal hk
  simpa only [radix_four_three,Nat.cast_ofNat] using
    Erdos142AlternatingTerminal.alternating (k:=k) (D:=4) (a:=3) (s:=3)
      (by decide) hk (by decide) (by decide)

end Erdos142ThinResult
