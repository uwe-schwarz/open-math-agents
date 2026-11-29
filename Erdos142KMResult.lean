import Erdos142KMIteration
import Erdos142KMStep

/-! A quasipolynomial Roth bound from the local moment and almost-periodicity estimates. -/

noncomputable section
namespace Erdos142KMResult
open Real Finset Filter Erdos142KMIteration

/-- The inverse density of every nonempty prime-cyclic cap controls the ambient order. -/
theorem cyclic : CapBound ((3*10^6:ℝ)^12) := by
  intro P prime oddP A nonempty free
  let : Fact P.Prime := ⟨prime⟩
  have estimate := cap_of_steps A nonempty 16 (by
    intro h hh _
    let reg := fun Γ r => Erdos142BohrStep.Regular (P:=P) Γ r ((dyadic h)^2/10000)
    refine ⟨reg,Erdos142BohrStep.regular_empty 1 _ (by positivity),?_⟩
    intro Γ r x α hr hr1 hα hα1 hreg hstart
    exact Erdos142KMStep.increment oddP A free h hh Γ r x α hr hr1 hα hα1 hreg hstart)
  exact estimate.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

private theorem inverse_root : ((3*10^6:ℝ)^12)^((12:ℝ)⁻¹)=3000000 := by
  rw [←rpow_natCast_mul (by positivity) 12]
  norm_num

/-- A cardinality estimate for every finite prime-cyclic cap; empty sets are allowed. -/
theorem cyclic_card (P : ℕ) (hp : P.Prime) (hP : 2<P) (A : Finset (ZMod P))
    (free : ThreeAPFree (A : Set (ZMod P))) :
    (A.card:ℝ) ≤ P*exp (1-(log P)^((12:ℝ)⁻¹)/3000000) := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · simp only [card_empty,Nat.cast_zero]; positivity
  simpa only [inverse_root] using cyclic_bound (by positivity) cyclic P hp hP A ne free

/-- An explicit upper estimate for every interval length. -/
theorem interval (N : ℕ) : (Erdos142General.r 3 N:ℝ) ≤
    4*N*exp (1-(log N)^((12:ℝ)⁻¹)/3000000) := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [Erdos142BohrUpper.r_three_eq_roth]
  simpa only [inverse_root] using r_three_bound (by positivity) cyclic hn

/-- For sufficiently long intervals, the prefactor can be absorbed into the exponential. -/
theorem eventually_interval : ∀ᶠ N : ℕ in atTop, (Erdos142General.r 3 N:ℝ) ≤
    N*exp (-(log N)^((12:ℝ)⁻¹)/6000000) := by
  filter_upwards [eventually_r_three (by positivity) cyclic] with N bound
  rw [inverse_root] at bound
  convert bound using 2
  congr 1
  ring

end Erdos142KMResult
