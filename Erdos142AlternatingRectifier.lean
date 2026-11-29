import Erdos142FlexibleRadix

/-! Half-open interval rectification for ordinary plus alternating polynomial trajectories. -/

namespace Erdos142AlternatingRectifier

open Finset Polynomial Erdos142FlexibleRadix Erdos142PolynomialRecurrence Erdos142InnerPolynomial

/-- The integer stencil annihilates constants, including when there is no alternating mode. -/
theorem sum_coeffs (D s : ℕ) : ∑ i, (coeffs D s i : ℝ) = 0 := by
  have h := eval_trajectory_kernel (m:=D+1) (s:=s) (p:=1) (q:=0)
    (by simpa using (show (0 : WithBot ℕ) < ((D+1:ℕ):WithBot ℕ) by
      exact_mod_cast Nat.succ_pos D)) (by simp) 0
  simpa [kernel_coeff] using h

/-- Each nonnegative side of the signed relation has mass at most B.
In an interval of width 1/B with open right endpoint, the dot product
is strictly between −1 and 1. -/
theorem signed_dot_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hB : 0 < B) (w : ι → ℤ) (x : ι → ℝ)
    (hp : ∑ i, (w i).toNat ≤ B) (hn : ∑ i, (-(w i)).toNat ≤ B)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1/(B:ℝ)) :
    |∑ i, (w i:ℝ)*x i| < 1 := by
  classical
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image x univ_nonempty
  let M := x j
  have hM : 0 ≤ M := (hx j).1
  have hbound : (B:ℝ)*M < 1 := by
    have hh := (lt_div_iff₀ (by exact_mod_cast hB : (0:ℝ)<B)).mp (hx j).2
    simpa [M,mul_comm] using hh
  have bounds (c : ι → ℕ) (hc : ∑ i, c i ≤ B) :
      0 ≤ ∑ i, (c i:ℝ)*x i ∧ (∑ i, (c i:ℝ)*x i) ≤ B*M := by
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i).1), ?_⟩
    calc
      _ ≤ ∑ i, (c i:ℝ)*M := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) (Nat.cast_nonneg _)
      _ = (∑ i, (c i:ℝ))*M := (sum_mul ..).symm
      _ ≤ (B:ℝ)*M := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM
  have hp' := bounds (fun i => (w i).toNat) hp
  have hn' := bounds (fun i => (-(w i)).toNat) hn
  have decomp (i : ι) : (w i:ℝ) = ((w i).toNat:ℝ)-((-(w i)).toNat:ℝ) := by
    exact_mod_cast (show w i=((w i).toNat:ℤ)-((-(w i)).toNat:ℤ) by omega)
  simp only [decomp,sub_mul,sum_sub_distrib]
  rw [abs_lt]
  constructor <;> linarith

/-- Multiply a fitted scalar trajectory by any real frequency and add any offset
modulo one. A sequence of readings in the retained interval then fits the wider
ordinary-plus-alternating polynomial model. -/
theorem rectify {k D a s : ℕ} (ha : a ≤ s) (z x : ℕ → ℝ)
    (hz : Fits k D a z) (off freq : ℝ)
    (hx : ∀ j < k, 0 ≤ x j ∧ x j < 1/(radix D s : ℝ))
    (cong : ∀ j < k, ∃ e : ℤ, x j = off+freq*z j+e) : Fits k D s x := by
  classical
  obtain ⟨p,q,hp,hq,hz⟩ := hz
  have scalar := (represents_iff_recurrence (D+1) s k z).mp
    ⟨p,q,(degree_lt_succ_iff p D).mpr hp,hq.trans_le (by exact_mod_cast ha),hz⟩
  have localRec (j : ℕ) (hj : j+(D+1+s) < k) :
      ∑ i : Fin (D+1+s+1), (kernel (D+1) s).coeff i.val * x (j+i.val) = 0 := by
    have inside (i : Fin (D+1+s+1)) : j+i.val < k := by have := i.isLt; omega
    choose e he using fun i : Fin (D+1+s+1) => cong (j+i.val) (inside i)
    let Z : ℤ := ∑ i, coeffs D s i * e i
    have hrec := scalar j hj
    simp only [kernel_coeff] at hrec ⊢
    have hz' : (∑ i, (coeffs D s i:ℝ)*x (j+i.val)) = (Z:ℝ) := by
      calc
        _ = (∑ i, (coeffs D s i:ℝ))*off +
            freq*(∑ i, (coeffs D s i:ℝ)*z (j+i.val)) + (Z:ℝ) := by
          simp only [Z, Int.cast_sum, Int.cast_mul, sum_mul,mul_sum,←sum_add_distrib]
          apply sum_congr rfl
          intro i _
          rw [he]
          ring
        _ = _ := by rw [sum_coeffs,hrec]; ring
    have small := signed_dot_lt_one (Nat.zero_lt_of_lt (one_lt_radix D s)) (coeffs D s)
      (fun i => x (j+i.val)) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (fun i => hx _ (inside i))
    rw [hz'] at small ⊢
    have hint : |Z| < (1:ℤ) := by exact_mod_cast small
    rw [abs_lt] at hint
    exact_mod_cast (show Z=0 by omega)
  obtain ⟨p',q',hp',hq',hrep⟩ := (represents_iff_recurrence (D+1) s k x).mpr localRec
  exact ⟨p',q',(degree_lt_succ_iff p' D).mp hp',hq',hrep⟩

end Erdos142AlternatingRectifier
