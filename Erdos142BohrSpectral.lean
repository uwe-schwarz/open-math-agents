import Erdos142FourierPairs

/-! A localized Fourier dichotomy for three-term progressions. The number of
possible midpoints enters linearly, even when their containing Bohr set is small. -/

noncomputable section
namespace Erdos142BohrSpectral
open Finset ZMod Erdos142FourierPairs
open scoped ComplexConjugate

variable {P : ℕ} [NeZero P]

def sample (D : Finset (ZMod P)) (g : ZMod P → ℂ) : ℂ := ∑ v∈D, g (2*v)

private theorem indicator_transform (D : Finset (ZMod P)) (k : ZMod P) :
    dft (indicator D) k = ∑ v∈D, stdAddChar (-(v*k)) := by
  simp only [dft_apply,indicator,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
  simp

theorem sample_formula (D : Finset (ZMod P)) (g : ZMod P → ℂ) :
    (P:ℂ)*sample D g = ∑ k, dft g k * dft (indicator D) (-(2*k)) := by
  simp only [indicator_transform,mul_sum,sample]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have inv := congrFun (dft_dft g) (-(2*v))
  simp only [neg_neg,smul_eq_mul] at inv
  rw [← inv,dft_apply]
  apply sum_congr rfl
  intro k _
  rw [show -(k*-(2*v))= -(v*-(2*k)) by ring]
  exact mul_comm .. 

def mean (H : Finset (ZMod P)) (k : ZMod P) := (H.card:ℂ)⁻¹ * dft (indicator H) k

def smooth (H : Finset (ZMod P)) (f : ZMod P → ℂ) (x : ZMod P) :=
  (H.card:ℂ)⁻¹ * ∑ h∈H, f (x+2*h)

theorem dft_smooth (H : Finset (ZMod P)) (f : ZMod P → ℂ) (k : ZMod P) :
    dft (smooth H f) k = dft f k * mean H (-(2*k)) := by
  unfold smooth
  rw [show dft (fun x => (H.card:ℂ)⁻¹ * ∑ h∈H,f (x+2*h)) k =
      (H.card:ℂ)⁻¹*dft (fun x => ∑ h∈H,f (x+2*h)) k from
    congrFun (dft_const_mul _ _) k]
  rw [mean,mul_left_comm,dft_apply (fun x => ∑ h∈H,f (x+2*h)),indicator_transform]
  congr 1
  simp only [smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← Equiv.sum_comp (Equiv.addRight (-(2*h)))
    (fun x : ZMod P => stdAddChar (-(x*k))*f (x+2*h))]
  simp only [Equiv.coe_addRight,neg_add_cancel_right,dft_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [show -((x+ -(2*h))*k)= -(x*k) + -(h*-(2*k)) by ring,AddChar.map_add_eq_mul]
  ring

theorem smoothing_error (D H : Finset (ZMod P)) (f : ZMod P → ℂ) {U : ℝ}
    (hu : ∀ k, ‖dft (indicator D) k * (1-mean H k)‖≤U) :
    ‖sample D (conv f f)-sample D (conv f (smooth H f))‖≤U*energy f := by
  have he : (P:ℂ)*(sample D (conv f f)-sample D (conv f (smooth H f))) =
      ∑ k, (dft f k)^2 * (dft (indicator D) (-(2*k))*(1-mean H (-(2*k)))) := by
    rw [mul_sub,sample_formula,sample_formula,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [dft_conv,dft_conv,dft_smooth]
    ring
  have hn : ‖(P:ℂ)*(sample D (conv f f)-sample D (conv f (smooth H f)))‖ ≤
      U*energy (dft f) := by
    rw [he,energy,mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k _
    rw [norm_mul,norm_pow,mul_comm U]
    exact mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _)
  rw [norm_mul,Complex.norm_natCast,energy_dft,mul_left_comm U] at hn
  exact le_of_mul_le_mul_left hn (by exact_mod_cast NeZero.pos P : (0:ℝ)<P)


theorem norm_indicator_transform (S : Finset (ZMod P)) (k : ZMod P) :
    ‖dft (indicator S) k‖ ≤ S.card := by
  rw [indicator_transform]
  exact (norm_sum_le _ _).trans (by simp [stdAddChar_apply])

theorem mean_norm_le (H : Finset (ZMod P)) (k : ZMod P) : ‖mean H k‖≤1 := by
  rw [mean,norm_mul]
  by_cases zero : H.card=0
  · simp [zero]
  · rw [norm_inv,Complex.norm_natCast]
    calc
      _ ≤ (H.card:ℝ)⁻¹*H.card := by gcongr; exact norm_indicator_transform H k
      _ = 1 := inv_mul_cancel₀ (by exact_mod_cast zero)

private theorem shift_error (B Bplus : Finset (ZMod P)) (h k : ZMod P)
    (hsub : ∀b∈B, b+h∈Bplus) :
    ‖dft (indicator B) k*(1-stdAddChar (-(h*k)))‖≤2*((Bplus\B).card:ℝ) := by
  let T := B.image (fun b => b+h)
  have hinj : Function.Injective (fun b : ZMod P => b+h) := add_left_injective h
  have ht : T ⊆ Bplus := by rintro _ hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hx; exact hsub b hb
  have card : T.card=B.card := card_image_of_injective _ hinj
  have H : dft (indicator T) k = dft (indicator B) k * stdAddChar (-(h*k)) := by
    simp only [indicator_transform,T,sum_image hinj.injOn,sum_mul,add_mul,neg_add,AddChar.map_add_eq_mul]
  have cut : dft (indicator B) k - dft (indicator T) k =
      dft (indicator (B\T)) k - dft (indicator (T\B)) k := by
    simp only [indicator_transform]
    let f (x : ZMod P) := stdAddChar (-(x*k))
    have e := sum_inter_add_sum_sdiff B T f
    have e' := sum_inter_add_sum_sdiff T B f
    rw [inter_comm T B] at e'
    linear_combination e' - e
  rw [mul_sub,mul_one,← H,cut]
  have hcard : ((T\B).card:ℝ)≤(Bplus\B).card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff ht Subset.rfl))
  refine (norm_sub_le ..).trans ?_
  have he := card_sdiff_comm card
  linarith [norm_indicator_transform (B\T) k,norm_indicator_transform (T\B) k,
    show ((T\B).card:ℝ)=(B\T).card by exact_mod_cast he]

theorem ambient_error (B Bplus H : Finset (ZMod P)) (hH : H.Nonempty) (k : ZMod P)
    (hs : ∀ b∈B, ∀ h∈H, b+h∈Bplus) :
    ‖dft (indicator B) k*(1-mean H k)‖ ≤ 2*((Bplus\B).card:ℝ) := by
  have hc : (H.card:ℂ)≠0 := by exact_mod_cast hH.card_pos.ne'
  have hc' : 0<(H.card:ℝ) := by exact_mod_cast hH.card_pos
  have eq : dft (indicator B) k*(1-mean H k) =
      (H.card:ℂ)⁻¹*∑h∈H, dft (indicator B) k*(1-stdAddChar (-(h*k))) := by
    rw [mean,indicator_transform H,←mul_sum,sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    field_simp
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hc']
  refine (norm_sum_le _ _).trans ?_
  simpa [nsmul_eq_mul] using sum_le_sum (s:=H)
    (fun h hh => shift_error B Bplus h k (fun b hb => hs b hb h hh))

theorem exists_balanced {D B Bplus H A : Finset (ZMod P)} {β τ : ℝ}
    (hβ : 0≤β) (hH : H.Nonempty) (hs : ∀ b∈B, ∀ h∈H, b+h∈Bplus)
    (hgap : (2*τ*B.card+2*β*(Bplus\B).card)*A.card <
      ‖sample D (conv (indicator A) (indicator A)) -
        sample D (conv (indicator A) (smooth H (indicator A)))‖) :
    ∃ k : ZMod P, τ*B.card < ‖dft (fun x => indicator D x-(β:ℂ)*indicator B x) k‖ := by
  by_contra! small
  apply hgap.not_ge
  rw [←energy_indicator A]
  apply smoothing_error
  intro k
  let f := fun x => indicator D x-(β:ℂ)*indicator B x
  have eq : dft (indicator D) k = dft f k+(β:ℂ)*dft (indicator B) k := by
    change _=dft (indicator D - fun x => (β:ℂ)*indicator B x) k+_
    rw [map_sub,dft_const_mul]; simp
  have nh : ‖1-mean H k‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith [mean_norm_le H k])
  rw [eq,add_mul,mul_assoc (β:ℂ)]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hβ]
  have main := mul_le_mul (small k) nh (norm_nonneg _) ((norm_nonneg _).trans (small k))
  have err := mul_le_mul_of_nonneg_left (ambient_error B Bplus H hH k hs) hβ
  dsimp [f]
  linarith only [main,err]

end Erdos142BohrSpectral
