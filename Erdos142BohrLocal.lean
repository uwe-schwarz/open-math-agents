import Erdos142BohrSpectral
import Erdos142BohrKernel

/-! Local Fourier detection from a three-progression-free pair of scales. -/

noncomputable section
namespace Erdos142BohrLocal
open Finset ZMod Erdos142FourierPairs Erdos142BohrSpectral Erdos142Bohr

variable {P : ℕ} [NeZero P]

def negDouble (H : Finset (ZMod P)) := H.image (fun h => -(2*h))

theorem smooth_indicator (H A : Finset (ZMod P))
    (hinj : Function.Injective (fun h : ZMod P => -(2*h))) (x : ZMod P) :
    smooth H (indicator A) x = ((avg A (negDouble H) x : ℝ):ℂ) := by
  rw [avg_eq]
  simp only [negDouble,card_image_of_injective _ hinj,sum_image hinj.injOn,sub_neg_eq_add]
  unfold smooth
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro h _
  by_cases hh : x+2*h∈A <;> simp [indicator,ind,hh]

private theorem sample_smoothed (H A D : Finset (ZMod P))
    (hinj : Function.Injective (fun h : ZMod P => -(2*h))) :
    sample D (conv (indicator A) (smooth H (indicator A))) =
    ((∑ v∈D,∑ u∈A,avg A (negDouble H) (2 • v-u):ℝ):ℂ) := by
  simp only [sample,conv,smooth_indicator _ _ hinj,indicator,ite_mul,one_mul,
    zero_mul,←sum_filter,Complex.ofReal_sum,Finset.filter_mem_eq_inter,univ_inter,two_nsmul,two_mul]

private theorem sample_cap (D A : Finset (ZMod P))
    (free : ∀ u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v) :
    sample D (conv (indicator A) (indicator A)) =
      ((∑ v∈D,pairCount A A (2*v) : ℕ):ℂ) ∧ (∑ v∈D,pairCount A A (2*v))≤D.card := by
  constructor
  · simp [sample,conv_indicator]
  · calc
      _ ≤ ∑ _v∈D,1 := by
        apply sum_le_sum
        intro v hv
        change (A.filter (fun u => 2*v-u∈A)).card≤1
        apply (card_le_card (t:={v}) ?_).trans (by simp)
        intro u hu
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
        simpa only [mem_singleton] using free u h₁ v hv (2*v-u) h₂ (by ring)
      _ = _ := by simp

theorem local_frequency {A1 D B Bplus H : Finset (ZMod P)} {α0 α β : ℝ}
    (hinj : Function.Injective (fun h : ZMod P => -(2*h)))
    (hH : H.Nonempty) (hB : B.Nonempty) (h0 : 0<α0) (h0α : α0≤α) (hα1 : α≤1)
    (hβ1 : β≤1) (hden : β*B.card=D.card) (hdense : α-3*(α0^2/10000)≤β)
    (hbig : 8≤α*A1.card) (hs : ∀b∈B,∀h∈H,b+h∈Bplus)
    (hleak : ((Bplus\B).card:ℝ)≤(α0^2/10000)*B.card)
    (free : ∀ u∈A1,∀v∈D,∀w∈A1,u+w=v+v→u=v)
    (hc : (α/2)*A1.card*D.card≤∑v∈D,∑u∈A1,avg A1 (negDouble H) (2 • v-u)) :
    ∃ ξ : ZMod P, α0^2/64*B.card <
      ‖dft (fun x => indicator D x-(β:ℂ)*indicator B x) ξ‖ := by
  let S : ℝ := ∑ v∈D,∑ u∈A1,avg A1 (negDouble H) (2 • v-u)
  let T := ∑ v∈D,pairCount A1 A1 (2*v)
  have ha0 : α0^2≤α0 := by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr (h0α.trans hα1))]
  have ha : 0<α := h0.trans_le h0α
  have hB' : (0:ℝ)<B.card := by exact_mod_cast hB.card_pos
  have hβ : α0/2<β := by linarith
  have hA' : (0:ℝ)<A1.card := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) hbig) ha.le
  have hD' : (0:ℝ)<D.card := hden ▸ mul_pos (by linarith) hB'
  have hβ' : 0≤β := by linarith
  obtain ⟨he,hT⟩ := sample_cap D A1 free
  have ht : (T:ℝ)≤D.card := by exact_mod_cast hT
  apply exists_balanced hβ' hH hs
  rw [he,sample_smoothed _ _ _ hinj]
  change _ < ‖(T:ℂ)-(S:ℂ)‖
  rw [show (T:ℂ)-(S:ℂ) = (((T:ℝ)-S:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  have bound : 2*(α0^2/64)*B.card+2*β*(Bplus\B).card < (α/4)*D.card := calc
    _ ≤ (2*(α0^2/64)+2*(α0^2/10000))*B.card := by
      nlinarith only [mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg (Bplus\B).card),hleak]
    _ < (α/4*β)*B.card := by
      apply mul_lt_mul_of_pos_right _ hB'
      nlinarith only [mul_pos h0 (sub_pos.mpr hβ),mul_nonneg (sub_nonneg.mpr h0α) hβ',sq_pos_of_pos h0]
    _ = _ := by rw [mul_assoc,hden]
  have ht' := mul_le_mul_of_nonneg_right hbig hD'.le
  have berr := mul_lt_mul_of_pos_right bound hA'
  change (α/2)*A1.card*D.card≤S at hc
  linarith only [ht,ht',berr,hc]

end Erdos142BohrLocal
