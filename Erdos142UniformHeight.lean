import Erdos142CellLift
import Erdos142FourierPairs

/-! A dense system of Fourier-uniform cells supports long midpoint walks. -/

open Finset Erdos142CoarseHeight Erdos142MidpointHoles Erdos142CellLift
open Erdos142FourierIncrement Erdos142FourierPairs

namespace Erdos142UniformHeight

private theorem errors_small {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (he : η ≤ δ^3/100) :
    144*η^2/δ^4 ≤ δ^2/16 := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hsq := pow_le_pow_left₀ hη he 2
  nlinarith only [hsq,pow_nonneg hδ.le 6]

/-- The hypotheses concern the original masks. Pruning simultaneously preserves
a nonempty subset of every good cell and a symmetric move at each interior site. -/
theorem uniform_height {M L : ℕ} {bad carrier : Finset ℤ} (X : ℤ → Finset ℕ)
    (hM : 100 ≤ M) (hL : 0 < L) (hbad : 1000*bad.card ≤ M)
    {δ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hη : 0 ≤ η) (he : η ≤ δ^3/100)
    (hX : ∀ i, X i ⊆ range L)
    (hcarrier : ∀ i : ℤ, 0 ≤ i → i < M → i ∉ bad → ∀ u ∈ X i, i*(L:ℤ)+u ∈ carrier)
    (hunif : ∀ i : ℤ, 0 ≤ i → i < M → i ∉ bad →
      δ*(L:ℝ) ≤ (X i).card ∧ ∀ θ : ℝ,
        ‖coefficient (balanced (X i) ((X i).card/(L:ℝ))) L θ‖ ≤ η*L)
    {F : ℤ → ℝ} {H : ℝ} (hF : ∀ x ∈ carrier, 0 ≤ F x ∧ F x ≤ H)
    (hgap : ∀ x ∈ carrier, ∀ h : ℕ, 0 < h → x-h ∈ carrier → x+h ∈ carrier →
      1 ≤ secondDiff F x h) : (M:ℝ)^2 ≤ 8000*H := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let d (i : ℤ) := radius bad i
  let left (i : ℤ) := i-(d i:ℤ)
  let right (i : ℤ) (j : Fin 3) := i+(d i:ℤ)-1+j.val
  let inner (i : ℤ) : Prop := (M:ℤ) ≤ 4*i ∧ 4*i ≤ 3*M ∧ i ∉ bad
  let E (i : ℤ) := if inner i then (range L).filter (fun u =>
    pairs L (X (left i)) (fun j => X (right i j)) u < δ^2*L/2) else ∅
  let U (i : ℤ) := X i \ E i
  have active (i : ℤ) (hi : inner i) :
      (0 ≤ left i ∧ left i < M ∧ left i ∉ bad) ∧
      ∀ j, 0 ≤ right i j ∧ right i j < M ∧ right i j ∉ bad := by
    obtain ⟨lo,up⟩ := radius_in_interval hM hbad hi.1 hi.2.1
    obtain ⟨hd,hg⟩ := radius_spec bad i
    obtain ⟨a,b,c,e⟩ := hg
    refine ⟨⟨lo,by dsimp [left,d]; omega,a⟩,?_⟩
    intro j
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    refine ⟨by dsimp [right,d]; omega,by dsimp [right,d]; omega,?_⟩
    dsimp [right,d]
    rcases hj with h|h|h <;> rw [h] <;> push_cast <;> first | simpa using b | simpa using c | simpa [show i+(radius bad i:ℤ)-1+2 = i+(radius bad i:ℤ)+1 by ring] using e
  have boundE (i : ℤ) : ((E i).card:ℝ) ≤ δ^2*L/16 := by
    by_cases ii : inner i
    · obtain ⟨left_ok,right_ok⟩ := active i ii
      have ld := hunif _ left_ok.1 left_ok.2.1 left_ok.2.2
      have rd (j) := hunif _ (right_ok j).1 (right_ok j).2.1 (right_ok j).2.2
      have size : (X (left i)).card ≤ L := (card_le_card (hX _)).trans_eq (card_range _)
      have hp : ((X (left i)).card:ℝ)/(L:ℝ) ≤ 1 :=
        (div_le_one hL').mpr (by exact_mod_cast size)
      have h := natural_prune (hX (left i)) (fun j => hX (right i j)) hδ
        ((le_div_iff₀ hL').mpr ld.1) hp (fun j => (le_div_iff₀ hL').mpr (rd j).1)
        ld.2 (fun j => (rd j).2)
      dsimp [E]; rw [ite_eq_left ii]
      apply h.trans
      have hh := mul_le_mul_of_nonneg_right (errors_small hδ hη he) hL'.le
      calc
        _ = (144*η^2/δ^4)*L := by ring
        _ ≤ (δ^2/16)*L := hh
        _ = _ := by ring
    · simp [E,ii]
      positivity
  have loss (i : ℤ) : (((X i \ U i).card):ℝ) ≤ δ^2*L/16 := by
    apply le_trans _ (boundE i)
    exact_mod_cast card_le_card (show X i \ U i ⊆ E i from by
      intro u hu
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hu
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨hx,hh⟩))
  have box (i) : U i ⊆ range L := fun _ hu => hX i (mem_sdiff.mp hu).1
  apply mask_height U hM hL hbad box _ _ _ hF hgap
  · intro i h₀ h₁ hi
    by_contra! hempty
    have hz := hempty
    have h := loss i
    rw [hz,sdiff_empty] at h
    have hd := (hunif i h₀ h₁ hi).1
    have sq : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
    nlinarith only [hd,h,mul_le_mul_of_nonneg_right sq hL'.le,mul_pos hδ hL']
  · intro i h₀ h₁ hi u hu
    exact hcarrier i h₀ h₁ hi u (mem_sdiff.mp hu).1
  · intro i h₀ h₁ hi u hu
    have ii : inner i := ⟨h₀,h₁,hi⟩
    have uml := mem_range.mp (box i hu)
    have hh := (mem_sdiff.mp hu).2
    have hp : δ^2*L/2 ≤ pairs L (X (left i)) (fun j => X (right i j)) u := by
      by_contra! h
      apply hh
      simp only [E,ite_eq_left ii,mem_filter,mem_range]
      exact ⟨uml,h⟩
    exact natural_retained_pair uml hδ (box _) (fun j => box (right i j)) hp
      (loss (left i)) (fun j => loss (right i j))

end Erdos142UniformHeight
