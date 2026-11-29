import Erdos142KMStepSix

/-! A three-term progression bound with sixth-root exponent and logarithmic correction. -/

noncomputable section
namespace Erdos142KMResultSix
open Real Finset Filter Erdos142KMAdaptive

theorem cyclic : CapBound (((10:ℝ)^172)^6) := by
  intro P prime oddP A nonempty free
  let : Fact P.Prime := ⟨prime⟩
  have estimate := cap_of_steps A nonempty 1000 (by
    intro h hh _
    let reg := fun Γ r => Erdos142BohrStep.Regular (P:=P) Γ r (1/10000)
    exact ⟨reg,Erdos142BohrStep.regular_empty 1 _ (by norm_num),of_fixed (by decide)
      (Erdos142KMStepSix.increment oddP A free h hh)⟩)
  let V := 1+log ((P:ℝ)/A.card)
  have ha : (0:ℝ)<A.card := by exact_mod_cast nonempty.card_pos
  have hu : (1:ℝ) ≤ (P:ℝ)/A.card := (one_le_div ha).mpr (by
    exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have v1 : 1≤V := by dsimp [V]; linarith [log_nonneg hu]
  have vl := log_nonneg v1
  change log P ≤ ((10:ℝ)^172)^6*V^6*(1+log V)
  change log P ≤ (10^(1000+24)*((1000:ℝ)+1)^2)*V^6*(1+log V) at estimate
  have c : (10:ℝ)^(1000+24)*((1000:ℝ)+1)^2 ≤ ((10:ℝ)^172)^6 := by
    calc _ ≤ (10:ℝ)^(1000+24)*10^8 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
         _ = _ := by rw [←pow_add,←pow_mul]
  exact estimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
    (by positivity))

private theorem inverse_root : (((10:ℝ)^172)^6)^((6:ℝ)⁻¹)=10^172 := by
  rw [←rpow_natCast_mul (by positivity) 6]
  norm_num

theorem cyclic_card (P : ℕ) (hp : P.Prime) (A : Finset (ZMod P))
    (free : ThreeAPFree (A : Set (ZMod P))) :
    (A.card:ℝ) ≤ P*exp (1-(log P/(1+log (log P)))^((6:ℝ)⁻¹)/10^172) := by
  by_cases oddP : 2<P
  · simpa only [inverse_root] using Erdos142KMAdaptive.cyclic_card (by norm_num) cyclic P hp oddP A free
  have pe : P=2 := by have := hp.two_le; omega
  subst P
  have lecard : (A.card:ℝ) ≤ 2 := by
    exact_mod_cast (show A.card≤2 by simpa [ZMod.card] using A.card_le_univ)
  have rr : (log 2/(1+log (log 2)))^((6:ℝ)⁻¹)/10^172 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact small_ratio.trans (by norm_num)
  norm_num only [Nat.cast_ofNat]
  exact lecard.trans (le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by linarith)))

/-- The explicit estimate holds on every integer interval, including the empty interval. -/
theorem interval (N : ℕ) : (Erdos142General.r 3 N:ℝ) ≤
    4*N*exp (1-(log N/(1+log (log N)))^((6:ℝ)⁻¹)/10^172) := by
  simpa only [inverse_root] using Erdos142KMAdaptive.r_three_all (by norm_num) cyclic N

theorem eventually_interval : ∀ᶠ N : ℕ in atTop, (Erdos142General.r 3 N:ℝ) ≤
    N*exp (-(log N/(1+log (log N)))^((6:ℝ)⁻¹)/(2*10^172)) := by
  simpa only [inverse_root] using Erdos142KMAdaptive.eventually_r_three (by norm_num) cyclic

end Erdos142KMResultSix
