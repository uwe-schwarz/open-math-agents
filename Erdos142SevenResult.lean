import Erdos142QuarticResult
import Erdos142BinarySeven

/-! A seven-term lower bound using a two-symbol base-seven alphabet for quartics. -/

noncomputable section
namespace Erdos142SevenResult
open Real Finset Filter Erdos142FlexibleRadix Erdos142SlabResult

def exponent : ℝ := log 2/log 7

theorem at_length {N : ℕ} (hN : 0<N) :
    ∃ A : Finset ℕ, A⊆range N ∧ Admits 7 4 0 A ∧ (N:ℝ)^exponent ≤ 2*A.card := by
  have hex : 0<exponent := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have pow7 : (7:ℝ)^exponent=2 := by
    have e : log 7 * (log 2/log 7)=log 2 := by
      field_simp [ne_of_gt (log_pos (show (1:ℝ)<7 by norm_num))]
    rw [rpow_def_of_pos (by norm_num),exponent,e,exp_log (by norm_num)]
  let n := Nat.log 7 N
  obtain ⟨A,sub,ok,card⟩ := Erdos142BinarySeven.exists_large n
  refine ⟨A,sub.trans (range_mono (Nat.pow_log_le_self _ hN.ne')),ok,?_⟩
  have high : (N:ℝ)≤(7:ℝ)^(n+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<7) N).le
  calc
    (N:ℝ)^exponent ≤ ((7:ℝ)^(n+1))^exponent := rpow_le_rpow (by positivity) high hex.le
    _ = (2:ℝ)^(n+1) := by
      rw [←rpow_natCast_mul (by norm_num),mul_comm ((n+1:ℕ):ℝ) exponent,rpow_mul_natCast (by norm_num),pow7]
    _ = 2*A.card := by rw [card,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_comm]

theorem lower :
    Bound 7 3 (-(1-exponent)) (2*log (14/9)*(2*log 4*(1-exponent))) := by
  have h7 := log_pos (by norm_num : (1:ℝ)<7)
  have low : exponent<1 := (div_lt_one h7).mpr (log_lt_log (by norm_num) (by norm_num))
  apply Erdos142QuarticResult.two_layers (by decide) (sub_pos.mpr low)
  apply Erdos142PatternPowers.scale_of_power (sub_pos.mpr low).le (by norm_num : (0:ℝ)<2)
  intro N hN
  simpa only [sub_sub_cancel] using at_length hN

theorem seven {C : ℝ}
    (hC : 3*(4*log (14/9)*log 4*(1-exponent))^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r 7 N := by
  apply Erdos142QuarticResult.relax_coefficient (by decide : 0<3) lower
  convert hC using 1; push_cast; ring_nf

end Erdos142SevenResult
