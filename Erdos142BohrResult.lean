import Erdos142BohrAdaptive
import Erdos142BohrSharp
import Erdos142BohrStep

/-! The inverse-square local density bound for cyclic caps and integer intervals. -/

namespace Erdos142BohrResult
open Real Finset

theorem cyclic : Erdos142BohrSharp.CapBound (10^18) := by
  intro P prime oddP A nonempty free
  letI : Fact P.Prime := ⟨prime⟩
  let a := (A.card:ℝ)/P
  let reg := fun Γ r => Erdos142BohrStep.Regular (P:=P) Γ r (a^2/10000)
  have hc : 0<(A.card:ℝ) := by exact_mod_cast nonempty.card_pos
  have hp : 0<(P:ℝ) := by exact_mod_cast prime.pos
  have ha : 0<a := div_pos hc hp
  have h := Erdos142BohrAdaptive.log_bound A ha le_rfl reg
    (Erdos142BohrStep.regular_empty 1 _ (by positivity)) (by
      intro Γ r x α hr hr1 hα hα1 hreg hstart
      exact Erdos142BohrStep.one_step_quadratic oddP A free a ha Γ r x α hr hr1 hα hα1 hreg hstart)
  simpa only [a,inv_div] using h

/-- An explicit polylogarithmic Roth bound for every interval of length at least three. -/
theorem interval {N : ℕ} (hN : 3≤N) : (Erdos142General.r 3 N:ℝ) ≤
    (4*10^9)*N*sqrt ((1+log (log N))/log N) :=
  Erdos142BohrSharp.r_three_explicit cyclic hN

end Erdos142BohrResult
