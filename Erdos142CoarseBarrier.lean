import Erdos142MidpointHoles

/-! The curvature cost of a jump across cells that fail the coarse neighbor condition. -/

open Finset Erdos142MidpointHoles

namespace Erdos142CoarseBarrier

/-- The cell at signed offset `k` from the one whose left endpoint is `left`. -/
def cell (left : ℤ) (L : ℕ) (k : ℤ) : Finset ℤ :=
  Ico (left+k*L) (left+k*L+L)

private theorem cell_disjoint {a b left : ℤ} {L : ℕ} (hab : a ≠ b) :
    Disjoint (cell left L a) (cell left L b) := by
  rw [Finset.disjoint_left]
  intro z ha hb
  obtain ⟨ha1, ha2⟩ := mem_Ico.mp ha
  obtain ⟨hb1, hb2⟩ := mem_Ico.mp hb
  rcases lt_or_gt_of_ne hab with h | h
  · have hh := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) (Int.natCast_nonneg L)
    linarith
  · have hh := mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) (Int.natCast_nonneg L)
    linarith

private theorem triangle_sum (n : ℕ) :
    ∑ i ∈ range n, 2 * ((n : ℝ) - i) = (n : ℝ)*((n : ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub, ih]
    ring

/-- One full missing cell at each of the indicated distances gives the triangular lower
bound on the second difference of the distance potential. -/
theorem coarse_hole_lower {holes : Finset ℤ} {left y : ℤ} {L d h : ℕ}
    (hd : 6 ≤ d) (hy₁ : left ≤ y) (hy₂ : y < left+L)
    (hlo : (d-1)*L ≤ h)
    (hmiss : ∀ k : ℕ, 3 ≤ k → k+3 ≤ d →
      cell left L (-(k : ℤ)) ⊆ holes ∨ cell left L (k : ℤ) ⊆ holes) :
    ((d : ℝ)-5)*((d : ℝ)-4)*(L : ℝ)^2 ≤ secondDiff (holePotential holes) y h := by
  let n := d-5
  have hdn : d = n+5 := by dsimp [n]; omega
  have hdn' : (d : ℝ) = (n : ℝ)+5 := by exact_mod_cast hdn
  let offset (i : ℕ) : ℤ :=
    if cell left L (-((i+3 : ℕ) : ℤ)) ⊆ holes then -((i+3 : ℕ) : ℤ) else ((i+3 : ℕ) : ℤ)
  let T (i : ℕ) := cell left L (offset i)
  let w (z : ℤ) := 2 * max 0 ((h : ℝ) - |(y : ℝ) - z|)
  have hcover : (range n).biUnion T ⊆ holes := by
    apply biUnion_subset.mpr
    intro i hi
    have hn := mem_range.mp hi
    have hm := hmiss (i+3) (by omega) (by omega)
    unfold T offset
    split_ifs with h'
    · exact h'
    · exact hm.resolve_left h'
  have hdis : (range n : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply cell_disjoint
    dsimp [offset]
    split_ifs <;> omega
  have hstep (i : ℕ) (hi : i ∈ range n) :
      2*((n : ℝ)-i)*(L : ℝ)^2 ≤ ∑ z ∈ T i, w z := by
    have hcard : (T i).card = L := by simp [T, cell, Int.card_Ico]
    have hh : ((d : ℝ) - 1) * L ≤ h := by
      have hh' : (((d-1 : ℕ) : ℝ)) * (L : ℝ) ≤ h := by exact_mod_cast hlo
      simpa [Nat.cast_sub (by omega : 1 ≤ d)] using hh'
    have hnear (z : ℤ) (hz : z ∈ T i) :
        |(y : ℝ)-z| ≤ ((i : ℝ)+4)*(L : ℝ) := by
      have hz' : z ∈ cell left L (-((i+3 : ℕ) : ℤ)) ∨ z ∈ cell left L ((i+3 : ℕ) : ℤ) := by
        dsimp [T,offset] at hz
        split_ifs at hz <;> tauto
      have hp := Int.natCast_nonneg (i*L)
      push_cast at hp
      have hInt : -(((i : ℤ)+4)*L) ≤ y-z ∧ y-z ≤ ((i : ℤ)+4)*L := by
        rcases hz' with hz' | hz' <;> obtain ⟨ha,hb⟩ := mem_Ico.mp hz' <;>
          push_cast at ha hb <;> constructor <;> linarith [Int.natCast_nonneg L]
      exact abs_le.mpr (by exact_mod_cast hInt)
    calc
      _ = ∑ _z ∈ T i, 2*((n : ℝ)-i)*(L : ℝ) := by simp [hcard]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        have ha := hnear z hz
        have hb := le_max_right 0 ((h : ℝ) - |(y : ℝ)-z|)
        dsimp [w]
        nlinarith only [hh, ha, hb, congrArg (fun t : ℝ => t * L) hdn']
  rw [holePotential_secondDiff]
  calc
    _ = ((n : ℝ)*((n : ℝ)+1))*(L : ℝ)^2 := by rw [hdn']; ring
    _ = ∑ i ∈ range n, 2*((n : ℝ)-i)*(L : ℝ)^2 := by rw [← sum_mul, triangle_sum]
    _ ≤ ∑ i ∈ range n, ∑ z ∈ T i, w z := sum_le_sum hstep
    _ = ∑ z ∈ (range n).biUnion T, w z := (sum_biUnion hdis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hcover (fun z _ _ => by dsimp [w]; positivity)

/-- Subtracting four times the distance from the thickened holes leaves a second
difference bounded in terms of the cell width alone. -/
theorem coarse_adjusted_upper {holes : Finset ℤ} {left y : ℤ} {L d h : ℕ}
    (hy₁ : left ≤ y) (hy₂ : y < left+L) (hlo : (d-1)*L ≤ h) (hhi : h ≤ (d+1)*L)
    (hmiss : ∀ k : ℕ, 3 ≤ k → k+3 ≤ d →
      cell left L (-(k : ℤ)) ⊆ holes ∨ cell left L (k : ℤ) ⊆ holes) :
    secondDiff (fun x => (x : ℝ)^2 - 4*holePotential holes x) y h ≤ 122*(L : ℝ)^2 := by
  have he : secondDiff (fun x => (x : ℝ)^2 - 4*holePotential holes x) y h =
      2*(h : ℝ)^2 - 4*secondDiff (holePotential holes) y h := by
    simp only [secondDiff, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [he]
  have hh : (h : ℝ) ≤ ((d : ℝ)+1)*L := by exact_mod_cast hhi
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg h) (by positivity)).mpr hh
  by_cases hd : 6 ≤ d
  · have hb := coarse_hole_lower hd hy₁ hy₂ hlo hmiss
    nlinarith only [hsq, hb, sq_nonneg (((d : ℝ)-10)*L)]
  · have h5 : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
    have h6 : (h : ℝ) ≤ 6*(L : ℝ) :=
      hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L))
    have hsq6 := (sq_le_sq₀ (Nat.cast_nonneg h) (by positivity)).mpr h6
    have hb : 0 ≤ secondDiff (holePotential holes) y h := by
      rw [holePotential_secondDiff]
      exact sum_nonneg fun _ _ => by positivity
    nlinarith only [hsq6,hb,sq_nonneg (L : ℝ)]

end Erdos142CoarseBarrier
