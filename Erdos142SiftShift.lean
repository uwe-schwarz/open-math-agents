import Erdos142Sifting
import Erdos142Unbalancing
import Erdos142BohrKernel

/-! Recover a high moment on one translated pair of finite sets from a
moment weighted by the convolution of their two autocorrelations. -/

noncomputable section
namespace Erdos142SiftShift

open Finset Erdos142Unbalancing Erdos142Sifting Erdos142Bohr
variable {P : ℕ} [NeZero P]

def uniform (C : Finset (ZMod P)) (x : ZMod P) : ℝ := ind C x / C.card

theorem corr_indicator (C D : Finset (ZMod P)) (d : ZMod P) :
    corr (ind C) (ind D) d = ((D.filter (fun b => b+d∈C)).card:ℝ) := by
  classical
  rw [corr,←Equiv.sum_comp (Equiv.addRight d) (fun y => ind C y*ind D (y-d))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  calc
    _ = ∑ b : ZMod P, if b∈D ∧ b+d∈C then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro b _
      by_cases h : b∈D <;> by_cases k : b+d∈C <;> simp [ind,h,k]
    _ = _ := by rw [sum_boole]; congr 2; ext b; simp

theorem autocorr_indicator (A : Finset (ZMod P)) (d : ZMod P) :
    corr (ind A) (ind A) d = (diffCount A d:ℝ) := corr_indicator A A d

theorem uniform_pairs (C D : Finset (ZMod P)) (f : ZMod P → ℝ) :
    (∑ d, corr (uniform C) (uniform D) d*f d) = pairs C D f/((C.card:ℝ)*D.card) := by
  have e (d : ZMod P) : corr (uniform C) (uniform D) d =
      corr (ind C) (ind D) d/((C.card:ℝ)*D.card) := by
    simp only [corr,uniform,div_mul_div_comm,sum_div]
  simp only [e,corr_indicator,div_mul_eq_mul_div,←sum_div,pairs_by_difference]

private theorem rconv_sum (a b f : ZMod P → ℝ) :
    (∑ d, (∑ z,a z*b (d-z))*f d) = ∑ z,a z*(∑ y,b y*f (y+z)) := by
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←Equiv.sum_comp (Equiv.addRight z) (fun d => a z*(b (d-z)*f d))]
  simp

omit [NeZero P] in
private theorem rearrange (C D : Finset (ZMod P)) (f : ZMod P → ℝ) :
    pairs C C (fun w => pairs D D (fun v => f (v+w))) =
      pairs D C (fun t => pairs C D (fun v => f (v+t))) := by
  simp only [pairs, sum_product]
  rw [sum_comm]
  conv_lhs =>
    enter [2,b]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  congr 1
  abel

theorem convolution_box_average (C D : Finset (ZMod P)) (f : ZMod P → ℝ) :
    (∑ d, (∑ z, corr (uniform C) (uniform C) z * corr (uniform D) (uniform D) (d-z))*f d) =
    pairs D C (fun t => pairs C D (fun v => f (v+t))) /
      ((C.card:ℝ)*D.card)^2 := by
  rw [rconv_sum]
  simp only [uniform_pairs,←mul_div_assoc,←sum_div]
  rw [rearrange, div_div]
  congr 1
  ring

omit [NeZero P] in
theorem pairs_translate (C D : Finset (ZMod P)) (t : ZMod P) (f : ZMod P → ℝ) :
    pairs C (D.image (fun b => b+t)) f = pairs C D (fun v => f (v-t)) := by
  simp only [pairs,sum_product,sum_image (add_left_injective t).injOn]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  congr 1
  abel

/-- One translate of D preserves the mean of the test function over the
convolution of two autocorrelation weights. -/
theorem exists_translate (C D : Finset (ZMod P)) (hC : C.Nonempty) (hD : D.Nonempty)
    (f : ZMod P → ℝ) {T : ℝ}
    (moment : T ≤ ∑ d, (∑ z, corr (uniform C) (uniform C) z *
      corr (uniform D) (uniform D) (d-z))*f d) :
    ∃ t : ZMod P, (C.card:ℝ)*D.card*T ≤ pairs C (D.image (fun b => b+t)) f := by
  rw [convolution_box_average] at moment
  let m : ℝ := (C.card:ℝ)*D.card
  have hm : 0 < m := mul_pos (by exact_mod_cast hC.card_pos) (by exact_mod_cast hD.card_pos)
  have bound := (le_div_iff₀ (pow_pos hm 2)).mp moment
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (hD.product hC) (fun w _ => by
    have h := bad (-(w.1-w.2))
    rw [pairs_translate] at h
    simpa only [sub_neg_eq_add] using h)
  simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] at strict
  change pairs D C (fun w => pairs C D (fun v => f (v+w))) < _ at strict
  dsimp [m] at bound
  nlinarith

/-- Translation and scalar normalization of a high autocorrelation moment,
in the counting form consumed by the sifting theorem. -/
theorem translate_high_moment (A C D : Finset (ZMod P))
    (hC : C.Nonempty) (hD : D.Nonempty) {K T : ℝ} (hK : 0<K) (p : ℕ)
    (moment : T^p ≤ ∑ d, (∑ z, corr (uniform C) (uniform C) z *
      corr (uniform D) (uniform D) (d-z)) * (corr (ind A) (ind A) d/K)^p) :
    ∃ t : ZMod P, (C.card:ℝ)*(D.image (fun b => b+t)).card*(T*K)^p ≤
      pairs C (D.image (fun b => b+t)) (fun d => (diffCount A d:ℝ)^p) := by
  obtain ⟨t,ht⟩ := exists_translate C D hC hD _ moment
  refine ⟨t,?_⟩
  rw [card_image_of_injective _ (add_left_injective t),mul_pow]
  simp only [autocorr_indicator,div_pow,pairs,←sum_div] at ht ⊢
  have hh := (le_div_iff₀ (pow_pos hK p)).mp ht
  linarith

/-- Sifting directly from a localized autocorrelation moment. The second
ambient set is translated without changing its size. -/
theorem localized_sift (A C D : Finset (ZMod P)) (hA : A.Nonempty)
    (hC : C.Nonempty) (hD : D.Nonempty) {K T ε δ : ℝ}
    (hK : 0<K) (hT : 0<T) (he : 0<ε) (he1 : ε<1) (hd : 0<δ) {p : ℕ} (hp : 0<p)
    (moment : T^p ≤ ∑ d, (∑ z, corr (uniform C) (uniform C) z *
      corr (uniform D) (uniform D) (d-z)) * (corr (ind A) (ind A) d/K)^p) :
    let q := max p (extraShifts ε δ)
    ∃ (u : ZMod P) (s : Fin q → ZMod P),
      let X := sift A C s
      let Y := sift A (D.image (fun b => b+u)) s
      (C.card:ℝ)*(T*K/A.card)^q/4 ≤ X.card ∧
      (D.card:ℝ)*(T*K/A.card)^q/4 ≤ Y.card ∧
      pairs X Y (fun d => if (diffCount A d:ℝ) ≤ (1-ε)*(T*K) then 1 else 0) ≤
        δ*(X.card:ℝ)*Y.card := by
  obtain ⟨u,hu⟩ := translate_high_moment A C D hC hD hK p moment
  obtain ⟨s,hx,hy,hbad⟩ := sift_with_error A C _ hp hA hC (hD.image _)
    (mul_pos hT hK) he he1 hd hu
  exact ⟨u,s,hx,by rwa [card_image_of_injective _ (add_left_injective u)] at hy,hbad⟩

end Erdos142SiftShift
