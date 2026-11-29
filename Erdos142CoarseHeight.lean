import Erdos142CoarseBarrier
import Erdos142DenseMidpoint

/-! Height forced by symmetric moves between a dense set of occupied coarse cells. -/

open Finset Erdos142CoarseBarrier Erdos142MidpointHoles Erdos142DenseMidpoint

namespace Erdos142CoarseHeight

/-- One cell on the left and three adjacent cells on the right are available. -/
def GoodAt (bad : Finset ℤ) (i : ℤ) (d : ℕ) : Prop :=
  i - d ∉ bad ∧ i + d - 1 ∉ bad ∧ i + d ∉ bad ∧ i + d + 1 ∉ bad

private theorem exists_bounded_radius (bad : Finset ℤ) (i : ℤ) :
    ∃ d : ℕ, 3 ≤ d ∧ GoodAt bad i d ∧ d ≤ 4*bad.card+3 := by
  let A := bad.image (fun z => (i-z).toNat)
  let B := bad.image (fun z => (z-i+1).toNat)
  let C := bad.image (fun z => (z-i).toNat)
  let D := bad.image (fun z => (z-i-1).toNat)
  let forbidden := (A ∪ B) ∪ (C ∪ D)
  have hc : forbidden.card ≤ 4*bad.card := by
    have h₁ : A.card ≤ bad.card := card_image_le
    have h₂ : B.card ≤ bad.card := card_image_le
    have h₃ : C.card ≤ bad.card := card_image_le
    have h₄ : D.card ≤ bad.card := card_image_le
    have h₅ := card_union_le A B
    have h₆ := card_union_le C D
    have h₇ := card_union_le (A ∪ B) (C ∪ D)
    dsimp only [forbidden]
    omega
  obtain ⟨d,hd,hfree⟩ : ∃ d ∈ Icc 3 (4*bad.card+3), d ∉ forbidden := by
    by_contra! hall
    have ht := (card_le_card hall).trans hc
    rw [Nat.card_Icc] at ht
    omega
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
  refine ⟨d,hlo,?_,hhi⟩
  simp only [forbidden, mem_union, not_or] at hfree
  rcases hfree with ⟨⟨ha,hb⟩,hc',hd'⟩
  refine ⟨fun hz => ha (mem_image.mpr ⟨_,hz,?_⟩), fun hz => hb (mem_image.mpr ⟨_,hz,?_⟩),
    fun hz => hc' (mem_image.mpr ⟨_,hz,?_⟩), fun hz => hd' (mem_image.mpr ⟨_,hz,?_⟩)⟩ <;> omega

private theorem exists_radius (bad : Finset ℤ) (i : ℤ) : ∃ d : ℕ, 3 ≤ d ∧ GoodAt bad i d := by
  obtain ⟨d,h,g,_⟩ := exists_bounded_radius bad i
  exact ⟨d,h,g⟩

/-- The first radius reaching the required four cells. -/
noncomputable def radius (bad : Finset ℤ) (i : ℤ) : ℕ := by
  classical
  exact Nat.find (exists_radius bad i)

theorem radius_spec (bad : Finset ℤ) (i : ℤ) : 3 ≤ radius bad i ∧ GoodAt bad i (radius bad i) := by
  classical
  exact Nat.find_spec (exists_radius bad i)

theorem radius_le (bad : Finset ℤ) (i : ℤ) : radius bad i ≤ 4*bad.card+3 := by
  classical
  obtain ⟨d,h,g,hd⟩ := exists_bounded_radius bad i
  exact (Nat.find_min' (exists_radius bad i) ⟨h,g⟩).trans hd

/-- The selected endpoint cells stay in the grid whenever the center is in its middle half. -/
theorem radius_inside {bad : Finset ℤ} {M : ℕ} {i : ℤ} (hM : 100 ≤ M)
    (hbad : 1000*bad.card ≤ M) (hl : (M : ℤ) ≤ 4*i) (hr : 4*i ≤ 3*M) :
    0 ≤ i-radius bad i ∧ i+radius bad i+1 < M := by
  have hd := radius_le bad i
  omega

/-- If every good cell is populated, one of its sites starts sufficiently close
to the middle of the whole interval for the height comparison. -/
theorem exists_central_site {bad T : Finset ℤ} {M L : ℕ} (hM : 100 ≤ M)
    (hbad : 1000*bad.card ≤ M)
    (hpop : ∀ i : ℤ, 0 ≤ i → i < M → i ∉ bad → ∃ x ∈ T, x ∈ cell 0 L i) :
    ∃ x ∈ T, |(x : ℝ) - (M : ℝ)*L/2| ≤ (M : ℝ)*L/16 := by
  let a : ℤ := M/2
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ Icc a (a+bad.card), i ∉ bad := by
    by_contra! hc
    have hs := card_le_card hc
    simp [Int.card_Icc] at hs
    omega
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have ham : 2*a ≤ M ∧ (M : ℤ) ≤ 2*a+1 := by dsimp [a]; omega
  have hi₀ : 0 ≤ i := by omega
  have hiM : i < M := by omega
  obtain ⟨x,hx,hc⟩ := hpop i hi₀ hiM hi'
  obtain ⟨hxl,hxr⟩ := mem_Ico.mp hc
  simp only [zero_add] at hxl hxr
  have hx₁ : (i : ℝ)*L ≤ x := by exact_mod_cast hxl
  have hx₂ : (x : ℝ) < (i : ℝ)*L+L := by exact_mod_cast hxr
  have hi₁ : (M : ℝ)-1 ≤ 2*i := by exact_mod_cast (show (M : ℤ)-1 ≤ 2*i by omega)
  have hi₂ : 2*(i : ℝ) ≤ M+2*(bad.card : ℝ) := by
    exact_mod_cast (show 2*i ≤ (M : ℤ)+2*bad.card by omega)
  have h₃ : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have h₄ : 1000*(bad.card : ℝ) ≤ M := by exact_mod_cast hbad
  have hn := Nat.cast_nonneg (α := ℝ) L
  refine ⟨x,hx,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith only [hx₁,hx₂,
    mul_le_mul_of_nonneg_right hi₁ hn, mul_le_mul_of_nonneg_right hi₂ hn,
    mul_le_mul_of_nonneg_right h₃ hn, mul_le_mul_of_nonneg_right h₄ hn]

private def neighbors (bad : Finset ℤ) : Finset ℤ :=
  bad ∪ (bad.image (·+1) ∪ bad.image (·-1))

private def holes (bad : Finset ℤ) (L : ℕ) : Finset ℤ :=
  (neighbors bad).biUnion (cell 0 L)

private theorem holes_card (bad : Finset ℤ) (L : ℕ) : (holes bad L).card ≤ 3*bad.card*L := by
  have hc : (neighbors bad).card ≤ 3*bad.card := by
    have h₁ : (bad.image (·+1)).card ≤ bad.card := card_image_le
    have h₂ : (bad.image (·-1)).card ≤ bad.card := card_image_le
    have h₃ := card_union_le (bad.image (·+1)) (bad.image (·-1))
    have h₄ := card_union_le bad (bad.image (·+1) ∪ bad.image (·-1))
    dsimp only [neighbors]
    omega
  calc
    _ ≤ ∑ i ∈ neighbors bad, (cell 0 L i).card := card_biUnion_le
    _ = (neighbors bad).card*L := by simp [cell,Int.card_Ico]
    _ ≤ _ := Nat.mul_le_mul_right L hc

private theorem missing_cells (bad : Finset ℤ) (i : ℤ) (L k : ℕ)
    (hk : 3 ≤ k) (hd : k+3 ≤ radius bad i) :
    cell (i*L) L (-(k : ℤ)) ⊆ holes bad L ∨ cell (i*L) L (k : ℤ) ⊆ holes bad L := by
  classical
  have hf : ¬ GoodAt bad i k := fun h =>
    Nat.find_min (exists_radius bad i) (show k < radius bad i by omega) ⟨hk,h⟩
  have sub {a : ℤ} (ha : i+a ∈ neighbors bad) : cell (i*L) L a ⊆ holes bad L := by
    have he : cell (i*L) L a = cell 0 L (i+a) := by simp [cell, add_mul]
    rw [he]
    exact subset_biUnion_of_mem (cell 0 L) ha
  by_cases hl : i-k ∈ bad
  · left
    apply sub
    exact mem_union_left _ (by simpa [sub_eq_add_neg] using hl)
  right
  apply sub
  by_cases hc : i+k ∈ bad
  · exact mem_union_left _ hc
  apply mem_union_right
  by_cases ha : i+k-1 ∈ bad
  · exact mem_union_left _ (mem_image.mpr ⟨_,ha,by omega⟩)
  · have hb : i+k+1 ∈ bad := by by_contra hz; exact hf ⟨hl,ha,hc,hz⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,hb,by omega⟩)

/-- The range of a midpoint potential grows quadratically in the number of cells when
at most one cell in a thousand is bad. Only sites in the middle half need a move. -/
theorem coarse_height {bad T : Finset ℤ} {M L : ℕ} {H : ℝ} (hM : 100 ≤ M) (hL : 0 < L)
    (hbad : 1000*bad.card ≤ M)
    (hT : ∀ x ∈ T, ∃ i : ℤ, 0 ≤ i ∧ i < M ∧ i ∉ bad ∧ x ∈ cell 0 L i)
    (hstart : ∃ x ∈ T, |(x : ℝ) - (M : ℝ)*L/2| ≤ (M : ℝ)*L/16)
    (hmove : ∀ (i : ℤ), (M : ℤ) ≤ 4*i → 4*i ≤ 3*M → i ∉ bad →
      ∀ y ∈ T, y ∈ cell 0 L i → ∃ h : ℕ, 0 < h ∧
      (radius bad i-1)*L ≤ h ∧ h ≤ (radius bad i+1)*L ∧ y-h ∈ T ∧ y+h ∈ T)
    (F : ℤ → ℝ) (hF : ∀ x ∈ T, 0 ≤ F x ∧ F x ≤ H)
    (hgap : ∀ x ∈ T, ∀ h : ℕ, 0 < h → x-h ∈ T → x+h ∈ T → 1 ≤ secondDiff F x h) :
    (M : ℝ)^2 ≤ 8000*H := by
  let N := (M : ℝ)*L
  let c := N/2
  let U := holes bad L
  let A := ∑ z ∈ U, |c - (z : ℝ)|
  let G (x : ℤ) := ((x : ℝ)-c)^2 - 4*(holePotential U x-A)
  have hpM : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : 0 < N := by dsimp [N]; positivity
  have hNdef : N = (M : ℝ)*L := rfl
  have small : 1000*(U.card : ℝ) ≤ 3*N := by
    have h₁ : (U.card : ℝ) ≤ 3*(bad.card : ℝ)*L := by exact_mod_cast holes_card bad L
    have h₂ : 1000*(bad.card : ℝ) ≤ M := by exact_mod_cast hbad
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg L), hNdef]
  have abs_cost (x : ℤ) :
      |holePotential U x - A| ≤ (U.card : ℝ)*|(x : ℝ)-c| := by
    unfold holePotential
    dsimp only [A]
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ z ∈ U, abs (|(x : ℝ) - z| - |c-z|) := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ U, |(x : ℝ)-c| := by
        apply sum_le_sum
        intro z _
        simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub ((x : ℝ)-z) (c-z)
      _ = _ := by simp
  have hG (x : ℤ) (hx : |(x : ℝ)-c| ≤ N) :
      ((x : ℝ)-c)^2 - 12*N^2/1000 ≤ G x ∧ G x ≤ ((x : ℝ)-c)^2 + 12*N^2/1000 := by
    have h₁ := (abs_cost x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg U.card))
    obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
    have h₄ := mul_le_mul_of_nonneg_right small hN.le
    dsimp only [G]
    constructor <;> nlinarith only [h₂,h₃,h₄]
  obtain ⟨start,hs,hs₁⟩ := hstart
  change |(start : ℝ)-c| ≤ N/16 at hs₁
  have hslow : G start ≤ N^2/60 := by
    have h₁ := (hG start (hs₁.trans (by linarith))).2
    have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hs₁
    rw [sq_abs] at h₂
    nlinarith only [h₁,h₂,sq_nonneg N]
  have Kpos : 0 ≤ 122*(L : ℝ)^2 := by positivity
  have hosc := barrier_oscillation (G := G) hs Kpos hF hslow (high := N^2/30) (by
    intro y hy hg
    obtain ⟨i,hi₀,hiM,hgood,hcell⟩ := hT y hy
    obtain ⟨yl,yr⟩ := mem_Ico.mp hcell
    simp only [zero_add] at yl yr
    have hyl : (i : ℝ)*L ≤ y := by exact_mod_cast yl
    have hyr : (y : ℝ) < (i : ℝ)*L+L := by exact_mod_cast yr
    have hiy : (0 : ℝ) ≤ i := by exact_mod_cast hi₀
    have hiu : (i : ℝ)+1 ≤ M := by exact_mod_cast (show i+1 ≤ (M : ℤ) by omega)
    have yl₀ : (0 : ℝ) ≤ y := le_trans (mul_nonneg hiy (Nat.cast_nonneg L)) hyl
    have yrN : (y : ℝ) ≤ N := by
      nlinarith only [hyr, mul_le_mul_of_nonneg_right hiu (Nat.cast_nonneg L), hNdef]
    have hyc : |(y : ℝ)-c| ≤ N := by dsimp [c]; rw [abs_le]; constructor <;> linarith
    have hyG := (hG y hyc).1
    have hycenter : |(y : ℝ)-c| < 23*N/100 := by
      by_contra! hh
      have h₂ := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hh
      rw [sq_abs] at h₂
      nlinarith only [hg,hyG,h₂,sq_pos_of_pos hN]
    obtain ⟨hl,hr⟩ := abs_lt.mp hycenter
    dsimp only [c] at hl hr
    have a : (M : ℤ) ≤ 4*i := by
      by_contra! h
      have h' : 4*(i : ℝ) < M := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_right hpM (Nat.cast_nonneg L)
      nlinarith only [hl,hyr,mul_lt_mul_of_pos_right h' (by positivity : 0 < (L : ℝ)),hm,hNdef]
    have b : 4*i ≤ 3*(M : ℤ) := by
      by_contra! h
      have h' : 3*(M : ℝ) < 4*i := by exact_mod_cast h
      nlinarith only [hr,hyl,mul_lt_mul_of_pos_right h' (by positivity : 0 < (L : ℝ)),hNdef]
    obtain ⟨h,hp,hlo,hhi,ha,hb⟩ := hmove i a b hgood y hy hcell
    have hc := coarse_adjusted_upper yl yr hlo hhi (missing_cells bad i L)
    refine ⟨h,ha,hb,hgap y hy h hp ha hb,?_⟩
    dsimp only [G,U]
    unfold secondDiff at hc ⊢
    push_cast at hc ⊢
    linarith only [hc])
  have hH : 0 ≤ H := (hF start hs).1.trans (hF start hs).2
  have hL2 : (1 : ℝ) ≤ (L : ℝ)^2 := one_le_pow₀ hL'
  have hprod : (M : ℝ)^2*(L : ℝ)^2 ≤ (8000*H)*(L : ℝ)^2 := by
    rw [hNdef] at hosc
    nlinarith only [hosc,mul_le_mul_of_nonneg_right hL2 hH,mul_nonneg hH (sq_nonneg (L : ℝ))]
  exact (le_of_mul_le_mul_right hprod (by positivity : 0 < (L : ℝ)^2))

end Erdos142CoarseHeight
