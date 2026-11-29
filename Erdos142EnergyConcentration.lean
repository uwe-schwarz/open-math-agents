import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Counting narrow intervals in sums of independent bounded finite coordinates. -/

noncomputable section
open Finset
namespace Erdos142EnergyConcentration

def energy {n : ℕ} {α : Fin n → Type*} (f : (i : Fin n) → α i → ℝ)
    (x : (i : Fin n) → α i) : ℝ := ∑ i, f i (x i)

private theorem moments {n : ℕ} (α : Fin n → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] (f : (i : Fin n) → α i → ℝ) (H : ℝ)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ H) :
    ∃ a : ℝ, (∑ x, (energy f x - a)) = 0 ∧
      (∑ x, (energy f x - a)^2) ≤ (Fintype.card ((i : Fin n) → α i) : ℝ) * n * H^2 := by
  classical
  induction n with
  | zero => exact ⟨0, by simp [energy], by simp [energy]⟩
  | succ n ih =>
    let Y := (i : Fin n) → α i.succ
    let g := fun (i : Fin n) (y : α i.succ) => f i.succ y
    obtain ⟨a, ha, hvar⟩ := ih (fun i => α i.succ) g (fun i x => hf i.succ x)
    let A : ℝ := Fintype.card (α 0)
    let B : ℝ := Fintype.card Y
    let b := (∑ x, f 0 x)/A
    let u := fun x => f 0 x - b
    let v := fun y : Y => energy g y - a
    have hA : 0 < A := Nat.cast_pos.mpr Fintype.card_pos
    have hB : 0 ≤ B := Nat.cast_nonneg _
    have hb : b*A = ∑ x, f 0 x := div_mul_cancel₀ _ hA.ne'
    have hb0 : 0 ≤ b := div_nonneg (sum_nonneg fun x _ => (hf 0 x).1) hA.le
    have hbH : b ≤ H := by
      apply (div_le_iff₀ hA).mpr
      calc
        _ ≤ ∑ _ : α 0, H := sum_le_sum fun x _ => (hf 0 x).2
        _ = _ := by simp [A,mul_comm]
    have hu : ∑ x, u x = 0 := by simp [u,sum_sub_distrib,← hb,A,mul_comm]
    have hv : ∑ y, v y = 0 := ha
    have hu2 : (∑ x, (u x)^2) ≤ A*H^2 := by
      calc
        _ ≤ ∑ _ : α 0, H^2 := sum_le_sum fun x _ => by
          dsimp [u]
          have h1 := hf 0 x
          nlinarith [mul_nonneg (show 0 ≤ H-(f 0 x-b) by linarith)
            (show 0 ≤ H+(f 0 x-b) by linarith)]
        _ = _ := by simp [A]
    have hv2 : (∑ y, (v y)^2) ≤ B*n*H^2 := hvar
    let e := Fin.consEquiv α
    have he (x : α 0 × Y) : energy f (e x) - (b+a) = u x.1 + v x.2 := by
      change (∑ i, f i (Fin.cons x.1 x.2 i)) - (b+a) = _ 
      rw [Fin.sum_univ_succ]
      simp [u,v,energy,g]
      ring
    have hc : (Fintype.card ((i : Fin (n+1)) → α i) : ℝ) = A*B := by
      rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
    refine ⟨b+a, ?_, ?_⟩
    · rw [← e.sum_comp (fun x => energy f x - (b+a)), Fintype.sum_prod_type]
      simp_rw [he]
      change (∑ x : α 0, ∑ y : Y, (u x + v y)) = 0
      have hinner (x : α 0) : (∑ y : Y, (u x + v y)) = B*u x := by
        rw [sum_add_distrib, hv,add_zero]
        simp [B]
      simp_rw [hinner]
      rw [← mul_sum,hu,mul_zero]
    · rw [← e.sum_comp (fun x => (energy f x - (b+a))^2), Fintype.sum_prod_type, hc]
      simp_rw [he]
      change (∑ x : α 0, ∑ y : Y, (u x + v y)^2) ≤ _
      have hs (x : α 0) : (∑ y : Y, (u x + v y)^2) = B*(u x)^2 + ∑ y, (v y)^2 := by
        simp_rw [add_sq,sum_add_distrib]
        rw [← mul_sum, hv, mul_zero,add_zero]
        simp [B]
      simp_rw [hs]
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hu2 hB
      have h2 := mul_le_mul_of_nonneg_left hv2 hA.le
      change _ + A * _ ≤ _
      push_cast
      nlinarith

/-- A slab of prescribed positive width containing a fixed fraction of the
central window, for a finite law with a given second-moment bound. -/
theorem slab_of_second_moment {X : Type*} [Fintype X] (F : X → ℝ)
    (a T Δ : ℝ) (hT : 0 < T) (hΔ : 0 < Δ)
    (hvar : (∑ x, (F x-a)^2) ≤ (Fintype.card X : ℝ)*T^2) :
    ∃ l : ℝ, min 1 (Δ/T) * (Fintype.card X : ℝ)/8 ≤
      ((univ.filter fun x => l ≤ F x ∧ F x < l+Δ).card : ℝ) := by
  classical
  let G := univ.filter fun x => |F x-a| < 2*T
  have hbad : (Gᶜ.card : ℝ)*(4*T^2) ≤ ∑ x, (F x-a)^2 := by
    calc
      _ = ∑ _ ∈ Gᶜ, 4*T^2 := by simp
      _ ≤ ∑ x ∈ Gᶜ, (F x-a)^2 := sum_le_sum fun x hx => by
        have ht : 2*T ≤ |F x-a| := by simpa [G] using hx
        nlinarith [sq_abs (F x-a), mul_nonneg (sub_nonneg.mpr ht)
          (show 0 ≤ |F x-a|+2*T by positivity)]
      _ ≤ ∑ x, (F x-a)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hcard : (Gᶜ.card : ℝ) + G.card = Fintype.card X := by
    exact_mod_cast Finset.card_compl_add_card G
  have hcentral : 3*(Fintype.card X:ℝ) ≤ 4*G.card := by
    have hc : 4*(Gᶜ.card : ℝ) ≤ Fintype.card X := by
      apply le_of_mul_le_mul_right (a := T^2) _ (sq_pos_of_pos hT)
      nlinarith [hbad.trans hvar]
    linarith
  let w := a-2*T
  let K := ⌊4*T/Δ⌋₊+1
  let bin (x : X) := ⌊(F x-w)/Δ⌋₊
  have hK : 0 < K := Nat.succ_pos _
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hinside (x : X) (hx : x ∈ G) : 0 ≤ F x-w ∧ F x-w < 4*T := by
    have ht : |F x-a| < 2*T := (mem_filter.mp hx).2
    obtain ⟨hl,hr⟩ := abs_lt.mp ht
    dsimp [w]
    constructor <;> linarith
  have hmap (x : X) (hx : x ∈ G) : bin x ∈ range K := by
    rw [mem_range, Nat.floor_lt (div_nonneg (hinside x hx).1 hΔ.le)]
    dsimp [K]
    push_cast
    exact (div_lt_div_of_pos_right (hinside x hx).2 hΔ).trans (Nat.lt_floor_add_one _)
  obtain ⟨i,hi,hcount⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (G.card:ℝ)/K) hmap (nonempty_range_iff.mpr hK.ne') (by
      simp only [card_range,nsmul_eq_mul]
      field_simp
      exact le_rfl)
  let l := w+(i:ℝ)*Δ
  refine ⟨l, le_trans ?_ (le_trans hcount ?_)⟩
  · apply (le_div_iff₀ hKR).2
    have hk' : (K:ℝ) ≤ 4*T/Δ + 1 := by
      dsimp [K]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ 4*T/Δ by positivity)]
    let z : ℝ := min 1 (Δ/T)
    have hz0 : 0 ≤ z := le_min (by norm_num) (by positivity)
    have hz1 : z ≤ 1 := min_le_left .. 
    have hz2 : z*T ≤ Δ := (le_div_iff₀ hT).mp (min_le_right ..)
    have h4 : z*(4*T/Δ) ≤ 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hΔ]
      linarith
    have hprod : z*K ≤ 5 := calc
      _ ≤ z*(4*T/Δ+1) := mul_le_mul_of_nonneg_left hk' hz0
      _ ≤ 5 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _)
    change z * _ / 8 * _ ≤ _
    nlinarith
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hbin⟩ := mem_filter.mp hx
    have h0 : 0 ≤ (F x-w)/Δ := div_nonneg (hinside x hx).1 hΔ.le
    have hl := (Nat.floor_le h0)
    have hu := Nat.lt_floor_add_one ((F x-w)/Δ)
    change ⌊(F x-w)/Δ⌋₊ = i at hbin
    rw [hbin] at hl hu
    rw [le_div_iff₀ hΔ] at hl
    rw [div_lt_iff₀ hΔ] at hu
    apply mem_filter.mpr
    exact ⟨mem_univ _, by dsimp [l]; constructor <;> linarith⟩

/-- Product counting version with arbitrary nonempty finite coordinate alphabets. -/
theorem exists_energy_slab {n : ℕ} (hn : 0 < n) (α : Fin n → Type*)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (f : (i : Fin n) → α i → ℝ)
    (H Δ : ℝ) (hH : 0 < H) (hΔ : 0 < Δ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ H) :
    ∃ l : ℝ, min 1 (Δ/(H*Real.sqrt n)) * (Fintype.card ((i : Fin n) → α i) : ℝ)/8 ≤
      ((univ.filter fun x => l ≤ energy f x ∧ energy f x < l+Δ).card : ℝ) := by
  classical
  obtain ⟨a,_,hvar⟩ := moments α f H hf
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply slab_of_second_moment (energy f) a (H*Real.sqrt n) Δ (by positivity) hΔ
  rw [mul_pow,Real.sq_sqrt hn'.le]
  convert hvar using 1
  ring

end Erdos142EnergyConcentration
