import Erdos142FlexibleRadix

/-! Explicit values of the digit factors, including the ordinary factor at every degree. -/

namespace Erdos142FlexibleRadix

open Polynomial Finset

theorem coeffs_formula (D s : ℕ) (j : Fin (D+1+s+1)) :
    coeffs D s j = ∑ i∈range (j.val+1),
      ((-1:ℤ)^(D+1-i)*(D+1).choose i)*s.choose (j.val-i) := by
  unfold coeffs
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [show (X-1 : ℤ[X])=X+C (-1:ℤ) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,coeff_X_add_one_pow]

/-- The positive and negative binomial coefficient masses are both 2^D. -/
theorem radix_plain (D : ℕ) (hD : 0<D) : radix D 0=2^D := by
  let W := coeffs D 0
  let P := ∑ j, (W j).toNat
  let Q := ∑ j, (-(W j)).toNat
  have co (j : Fin (D+1+0+1)) : W j=(-1:ℤ)^(D+1-j.val)*(D+1).choose j.val := by
    simp only [W,coeffs,pow_zero,mul_one,
      show (X-1:ℤ[X])=X+C (-1:ℤ) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
  have norm (j : Fin (D+1+0+1)) :
      (W j).toNat+(-(W j)).toNat=(D+1).choose j.val := by
    have e : (W j).toNat+(-(W j)).toNat=(W j).natAbs := by cases W j <;> simp
    rw [e,co,Int.natAbs_mul,Int.natAbs_pow]; simp
  have total : P+Q=2^(D+1) := calc
    _ = ∑ j, ((W j).toNat+(-(W j)).toNat) := sum_add_distrib.symm
    _ = ∑ j : Fin (D+1+1), (D+1).choose j.val := sum_congr rfl (fun j _ => norm j)
    _ = _ := by rw [Fin.sum_univ_eq_sum_range,Nat.sum_range_choose]
  let f : ℤ[X] := (X-1)^(D+1)
  have coeff (j : Fin (D+1+1)) : W j = f.coeff j.val := by simp [W,coeffs,f]
  have deg : f.natDegree < D+1+1 := by
    have hd : (X-1 : ℤ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℤ)
    dsimp [f]
    rw [natDegree_pow,hd]; omega
  have cancel : ∑ j, W j=0 := calc
    _ = ∑ j : Fin (D+1+1), f.coeff j.val := sum_congr rfl (fun j _ => coeff j)
    _ = f.eval 1 := by rw [Fin.sum_univ_eq_sum_range,eval_eq_sum_range' deg]; simp
    _ = 0 := by simp [f]
  have separate (j) : W j=((W j).toNat:ℤ)-((-(W j)).toNat:ℤ) := by omega
  have equal : P=Q := by
    have both : ∑ j, W j=(P:ℤ)-(Q:ℤ) := by
      dsimp [P,Q]
      push_cast
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => separate j)
    rw [both] at cancel
    exact_mod_cast sub_eq_zero.mp cancel
  have size : P=2^D := by rw [pow_succ] at total; omega
  have minrad : 2≤2^D := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤D by omega)
  change max 2 (max P Q)=2^D
  rw [← equal,max_self,size,max_eq_right minrad]

theorem radix_two_one : radix 2 1=3 := by
  norm_num [radix,coeffs_formula,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]

theorem radix_four_one : radix 4 1=10 := by
  norm_num [radix,coeffs_formula,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]

theorem radix_four_three : radix 4 3=11 := by
  norm_num [radix,coeffs_formula,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]

end Erdos142FlexibleRadix
