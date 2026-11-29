import Erdos142BohrKernel
import Erdos142FourierPairs

/-! # From a localized Fourier coefficient to a density increment -/

namespace Erdos142Bohr

open Finset ZMod
open scoped Pointwise

variable {P : ℕ} [NeZero P]

private theorem card_half_le_phase_sum (C : Finset (ZMod P)) (ξ : ZMod P)
    (hphase : ∀ h ∈ C, ‖stdAddChar (-(h*ξ))-1‖ ≤ (1:ℝ)/2) :
    (C.card : ℝ)/2 ≤ ‖dft (Erdos142FourierPairs.indicator C) ξ‖ := by
  classical
  let s : ℂ := ∑ h ∈ C, stdAddChar (-(h*ξ))
  have hcoef : dft (Erdos142FourierPairs.indicator C) ξ = s := by
    simp [s, dft_apply, Erdos142FourierPairs.indicator, smul_eq_mul, mul_ite]
  have herr : ‖s - (C.card : ℂ)‖ ≤ (C.card : ℝ)/2 := by
    have heq : s - (C.card : ℂ) = ∑ h ∈ C, (stdAddChar (-(h*ξ))-1) := by
      simp [s, sum_sub_distrib]
    rw [heq]
    calc
      _ ≤ ∑ h ∈ C, ‖stdAddChar (-(h*ξ))-1‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ C, (1:ℝ)/2 := sum_le_sum hphase
      _ = _ := by simp [nsmul_eq_mul]; ring
  have ht := norm_add_le (s : ℂ) (- (s - C.card))
  rw [show s + -(s-C.card) = (C.card : ℂ) by ring, norm_neg] at ht
  rw [hcoef]
  simp only [Complex.norm_natCast] at ht
  linarith

omit [NeZero P] in
private theorem ind_cast (A : Finset (ZMod P)) (x : ZMod P) :
    Erdos142FourierPairs.indicator A x = (ind A x : ℂ) := by
  classical
  by_cases h : x ∈ A <;> simp [Erdos142FourierPairs.indicator, ind, h]

private theorem conv_balanced (A B C : Finset (ZMod P)) (β : ℝ) (hC : C.Nonempty)
    (x : ZMod P) :
    Erdos142FourierPairs.conv (Erdos142FourierPairs.indicator C)
      (fun y => Erdos142FourierPairs.indicator A y - (β:ℂ)*Erdos142FourierPairs.indicator B y) x =
    ((avg A C x - β*avg B C x)*(C.card:ℝ) : ℝ) := by
  classical
  unfold Erdos142FourierPairs.conv
  simp_rw [ind_cast A, ind_cast B]
  simp only [Erdos142FourierPairs.indicator, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  push_cast
  rw [sum_sub_distrib, ← mul_sum]
  simp only [avg_eq, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  have hc' : (C.card : ℂ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

omit [NeZero P] in
private theorem avg_zero_of_not_mem {A C Bplus : Finset (ZMod P)}
    (hsub : A+C ⊆ Bplus) {x : ZMod P} (hx : x ∉ Bplus) : avg A C x = 0 := by
  classical
  rw [avg_eq]
  have hz (h : ZMod P) (hc : h ∈ C) : ind A (x-h) = 0 := by
    have ha : x-h ∉ A := fun hA => hx (hsub
      (Finset.mem_add.mpr ⟨x-h,hA,h,hc,sub_add_cancel x h⟩))
    simp [ind, ha]
  rw [sum_eq_zero hz, zero_div]

/-- A coefficient of the balanced indicator that is large at a phase nearly
constant on C gives a translate of C with higher density. The outer shell of
B+C controls the loss from the ambient boundary. -/
theorem fourier_increment {A B C Bplus : Finset (ZMod P)} {β τ : ℝ} (ξ : ZMod P)
    (hAB : A ⊆ B) (hB : B.Nonempty) (hC : C.Nonempty)
    (hβ : β*(B.card:ℝ) = (A.card:ℝ)) (hτ : 0 < τ)
    (hplus : B+C ⊆ Bplus)
    (hbd : ((Bplus \ B).card : ℝ) ≤ τ*(B.card:ℝ)/16)
    (hphase : ∀ h ∈ C, ‖stdAddChar (-(h*ξ))-1‖ ≤ (1:ℝ)/2)
    (hlarge : τ*(B.card:ℝ) ≤ ‖dft (fun x => Erdos142FourierPairs.indicator A x -
      (β:ℂ)*Erdos142FourierPairs.indicator B x) ξ‖) :
    ∃ x, β+τ/8 ≤ avg A C x := by
  classical
  let f : ZMod P → ℂ := fun x => Erdos142FourierPairs.indicator A x -
    (β:ℂ)*Erdos142FourierPairs.indicator B x
  let d : ZMod P → ℝ := fun x => avg A C x-β*avg B C x
  have hc : 0 < (C.card:ℝ) := by exact_mod_cast hC.card_pos
  have hb : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  have houterA : A+C ⊆ Bplus := (Finset.add_subset_add hAB (Subset.rfl)).trans hplus
  have outside (x : ZMod P) (hx : x ∉ Bplus) : d x = 0 := by
    simp [d, avg_zero_of_not_mem houterA hx, avg_zero_of_not_mem hplus hx]
  have largeL1 : τ*(B.card:ℝ)/2 ≤ ∑ x, |d x| := by
    have hD := Erdos142FourierPairs.dft_conv (Erdos142FourierPairs.indicator C) f ξ
    have hlow : (C.card:ℝ)/2 * (τ*(B.card:ℝ)) ≤
        ‖dft (Erdos142FourierPairs.conv (Erdos142FourierPairs.indicator C) f) ξ‖ := by
      rw [hD, norm_mul]
      exact mul_le_mul (card_half_le_phase_sum C ξ hphase) hlarge
        (mul_nonneg hτ.le hb.le) (norm_nonneg _)
    have hhigh : ‖dft (Erdos142FourierPairs.conv (Erdos142FourierPairs.indicator C) f) ξ‖ ≤
        (∑ x, |d x|)*(C.card:ℝ) := by
      rw [dft_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      simp only [f, smul_eq_mul, norm_mul, AddChar.norm_apply, one_mul,
        conv_balanced A B C β hC, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc.le, d]
      exact le_rfl
    apply (le_of_mul_le_mul_right · hc)
    linarith [hlow.trans hhigh]
  by_contra! hn
  have hsumA : ∑ x ∈ Bplus, avg A C x = (A.card:ℝ) := by
    rw [← avg_sum A C hC]
    exact sum_subset (subset_univ _) (fun x _ hx => avg_zero_of_not_mem houterA hx)
  have hsumB : ∑ x ∈ Bplus, avg B C x = (B.card:ℝ) := by
    rw [← avg_sum B C hC]
    exact sum_subset (subset_univ _) (fun x _ hx => avg_zero_of_not_mem hplus hx)
  have hsumd : ∑ x ∈ Bplus, d x = 0 := by
    simp only [d, sum_sub_distrib, ← mul_sum, hsumA, hsumB, hβ, sub_self]
  have hcard : (Bplus.card:ℝ) ≤ ((Bplus \ B).card:ℝ)+(B.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := Bplus) (t := B))
  have hpoint (x : ZMod P) : |d x| ≤ 2*(τ/8*avg B C x+(1-avg B C x))-d x := by
    have ha0 := avg_nonneg A C x
    have ha1 := avg_le_one A C x
    have hb0 := avg_nonneg B C x
    have hb1 := avg_le_one B C x
    have h1 := mul_le_mul_of_nonneg_right (hn x).le hb0
    have h2 := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hb1)
    have hu : d x ≤ τ/8*avg B C x+(1-avg B C x) := by
      dsimp [d]
      nlinarith only [h1,h2]
    have hnon : 0 ≤ τ/8*avg B C x+(1-avg B C x) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrestrict : ∑ x ∈ Bplus, |d x| = ∑ x, |d x| :=
    sum_subset (subset_univ _) (fun x _ hx => by rw [outside x hx, abs_zero])
  have hu := sum_le_sum (s := Bplus) (fun x _ => hpoint x)
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, hsumB, hsumd,
    sum_const, nsmul_eq_mul, mul_one, sub_zero, hrestrict] at hu
  nlinarith only [largeL1, hu, hcard, hbd, mul_pos hτ hb]

end Erdos142Bohr
