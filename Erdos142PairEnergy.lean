import Erdos142EnergySwitch

/-! Fourier mass of the cross-correlation after sifting, bounded by the two self-correlations. -/

noncomputable section
namespace Erdos142PairEnergy
open Finset ZMod Erdos142AlmostPeriods Erdos142AlmostFourier Erdos142EnergySwitch
open Erdos142Bohr Erdos142BohrSpectral Erdos142FourierPairs Erdos142Sifting Erdos142SiftShift
open Erdos142Unbalancing
open scoped Pointwise
variable {P : ℕ} [NeZero P]

def self (A S : Finset (ZMod P)) : ℝ := pairs S S (count A) / ((S.card:ℝ)*S.card)

theorem self_neg (A S : Finset (ZMod P)) : self A (-S)=self A S := by
  simp only [self,card_neg,Erdos142Sifting.pairs,sum_product,sum_neg_index,neg_sub_neg]
  rw [sum_comm]

theorem norm_hat_count (A : Finset (ZMod P)) (k : ZMod P) :
    ‖hat (count A) k‖=‖dft (indicator A) k‖^2 := by
  have eq : count A=corr (ind A) (ind A) := funext fun x => (autocorr_indicator A x).symm
  rw [eq,hat,dft_autocorr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖hat (ind A) k‖^2=_
  rw [hat_ind]

private theorem corr_shift (A : Finset (ZMod P)) (y z : ZMod P) :
    ∑ t : ZMod P, ind A (t-y)*ind A (t-z) = count A (z-y) := by
  unfold count
  rw [←autocorr_indicator]
  rw [←Equiv.sum_comp (Equiv.addRight y) (fun t : ZMod P => ind A (t-y)*ind A (t-z))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,corr,
    show ∀ x : ZMod P,x+y-z=x-(z-y) by intro x; abel]

theorem self_energy (A S : Finset (ZMod P)) :
    ∑ t, (avg A S t)^2 = self A S := by
  simp only [avg_eq,div_pow]
  simp only [pow_two,sum_mul,mul_sum,←sum_div,self,Erdos142Sifting.pairs,sum_product]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  exact corr_shift A z s

theorem spectral_self (A S : Finset (ZMod P)) :
    ∑ k, (‖mean S k‖*‖dft (indicator A) k‖)^2 = (P:ℝ)*self A S := by
  have e := energy_dft (fun t => (avg A S t:ℂ))
  change energy (hat (avg A S)) = _ at e
  simpa only [energy,hat_avg,norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,self_energy] using e

theorem mass_of_self (A M Z : Finset (ZMod P)) {U : ℝ} (hm : self A M≤U) (hz : self A Z≤U) :
    ∑ k, ‖hat (average M (average Z (count A))) k‖ ≤ (P:ℝ)*U := by
  have compare : 2*∑ k, ‖hat (average M (average Z (count A))) k‖ ≤
      (P:ℝ)*self A M + P*self A Z := by
    rw [←spectral_self,←spectral_self,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    simp only [hat_average,norm_mul,norm_hat_count]
    nlinarith only [sq_nonneg ((‖mean M k‖*‖dft (indicator A) k‖)-
      (‖mean Z k‖*‖dft (indicator A) k‖))]
  have h := add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) P))
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) P))
  linarith only [compare,h]

end Erdos142PairEnergy
