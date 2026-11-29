import Mathlib.Tactic

/-! A second-difference bound at the shortest symmetric pair of occupied integer sites. -/

namespace Erdos142MidpointHoles

open Finset

/-- The undivided centered second difference. -/
def secondDiff (f : ℤ → ℝ) (x : ℤ) (h : ℕ) : ℝ :=
  f (x - (h : ℤ)) + f (x + (h : ℤ)) - 2 * f x

/-- The sum of distances from an integer site to all the holes. -/
def holePotential (holes : Finset ℤ) (x : ℤ) : ℝ :=
  ∑ z ∈ holes, |(x : ℝ) - (z : ℝ)|

/-- The first positive radius for which both endpoints belong to the set. -/
def IsMinStep (S : Finset ℤ) (x : ℤ) (h : ℕ) : Prop :=
  0 < h ∧ x - (h : ℤ) ∈ S ∧ x + (h : ℤ) ∈ S ∧
    ∀ j : ℕ, 0 < j → j < h → ¬(x - (j : ℤ) ∈ S ∧ x + (j : ℤ) ∈ S)

/-- A hole at distance less than the radius contributes twice the difference of the two. -/
theorem abs_secondDiff (x z : ℤ) (h : ℕ) :
    secondDiff (fun t => |(t : ℝ) - (z : ℝ)|) x h =
      2 * max 0 ((h : ℝ) - |(x : ℝ) - (z : ℝ)|) := by
  simp only [secondDiff, Int.cast_sub, Int.cast_add, Int.cast_natCast, abs_eq_max_neg, max_def]
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  split_ifs <;> linarith

theorem holePotential_secondDiff (holes : Finset ℤ) (x : ℤ) (h : ℕ) :
    secondDiff (holePotential holes) x h =
      ∑ z ∈ holes, 2 * max 0 ((h : ℝ) - |(x : ℝ) - (z : ℝ)|) := by
  simp only [secondDiff, holePotential, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun z _ => abs_secondDiff x z h)

/-- A shorter candidate radius necessarily encounters a hole on at least one side. -/
theorem minStep_hits_hole {S : Finset ℤ} {x lo hi : ℤ} {j h : ℕ}
    (hm : IsMinStep S x h) (hlo : lo ≤ x - (h : ℤ)) (hhi : x + (h : ℤ) ≤ hi)
    (hj : 0 < j) (hjh : j < h) :
    x - (j : ℤ) ∈ Icc lo hi \ S ∨ x + (j : ℤ) ∈ Icc lo hi \ S := by
  by_cases hl : x - (j : ℤ) ∈ S
  · exact Or.inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      fun hr => hm.2.2.2 j hj hjh ⟨hl, hr⟩⟩)
  · exact Or.inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hl⟩)

private theorem triangle_sum (n : ℕ) :
    ∑ i ∈ range n, 2 * ((n : ℝ) - (i : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, sub_zero,
      add_sub_add_right_eq_sub, ih]
    ring

/-- The tent contributions from one distinct hole at each shorter radius sum to h(h−1). -/
theorem minStep_holePotential_lower {S : Finset ℤ} {x lo hi : ℤ} {h : ℕ}
    (hm : IsMinStep S x h) (hlo : lo ≤ x - (h : ℤ)) (hhi : x + (h : ℤ) ≤ hi) :
    (h : ℝ) * ((h : ℝ) - 1) ≤ secondDiff (holePotential (Icc lo hi \ S)) x h := by
  cases h with
  | zero => exact (Nat.not_lt_zero _ hm.1).elim
  | succ n =>
    let holes := Icc lo hi \ S
    let witness (i : ℕ) : ℤ :=
      if x - (i + 1 : ℕ) ∈ holes then x - (i + 1 : ℕ) else x + (i + 1 : ℕ)
    have hdist (i : ℕ) : |(x : ℝ) - (witness i : ℝ)| = (i : ℝ) + 1 := by
      dsimp [witness]
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      split_ifs <;> push_cast <;> simp only [abs_eq_max_neg, max_def] <;>
        split_ifs <;> linarith
    have hin (i : ℕ) (hi' : i ∈ range n) : witness i ∈ holes := by
      have hp := minStep_hits_hole hm hlo hhi (Nat.succ_pos i)
        (Nat.succ_lt_succ (mem_range.mp hi'))
      dsimp [witness]
      split_ifs with h
      · exact h
      · exact hp.resolve_left h
    rw [holePotential_secondDiff]
    calc
      _ = ∑ i ∈ range n, 2 * ((n : ℝ) - (i : ℝ)) := by rw [triangle_sum]; push_cast; ring
      _ ≤ _ := by
        apply sum_le_sum_of_injOn witness
        · intro i _ j _ heq
          have hd := congrArg (fun z : ℤ => |(x : ℝ) - (z : ℝ)|) heq
          rw [hdist, hdist] at hd
          exact_mod_cast (add_right_cancel hd)
        · rintro _ hz
          obtain ⟨i, hi', rfl⟩ := mem_image.mp hz
          exact hin i hi'
        · intro i hi'
          rw [hdist]
          push_cast
          have h := le_max_right 0 ((n : ℝ) + 1 - ((i : ℝ) + 1))
          linarith
        · intro z _ _
          exact mul_nonneg (by norm_num) (le_max_left _ _)

/-- The comparison quadratic retains the dependence on the minimum legal step. -/
theorem minStep_adjusted_quadratic {S : Finset ℤ} {x lo hi : ℤ} {h : ℕ} {C : ℝ}
    (hm : IsMinStep S x h) (hlo : lo ≤ x - (h : ℤ)) (hhi : x + (h : ℤ) ≤ hi)
    (hC : 0 ≤ C) :
    secondDiff (fun t => (t : ℝ)^2 - C * holePotential (Icc lo hi \ S) t) x h ≤
      2 * (h : ℝ)^2 - C * ((h : ℝ) * ((h : ℝ) - 1)) := by
  let holes := Icc lo hi \ S
  have hl := minStep_holePotential_lower hm hlo hhi
  have hd : secondDiff (fun t => (t : ℝ)^2 - C * holePotential holes t) x h =
      2 * (h : ℝ)^2 - C * secondDiff (holePotential holes) x h := by
    simp only [secondDiff, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hd]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl hC) _

/-- Subtracting more than twice the hole potential gives a step-independent upper bound. -/
theorem minStep_adjusted_upper {S : Finset ℤ} {x lo hi : ℤ} {h : ℕ} {C : ℝ}
    (hm : IsMinStep S x h) (hlo : lo ≤ x - (h : ℤ)) (hhi : x + (h : ℤ) ≤ hi)
    (hC : 2 < C) :
    secondDiff (fun t => (t : ℝ)^2 - C * holePotential (Icc lo hi \ S) t) x h ≤
      C^2 / (4 * (C - 2)) := by
  apply (minStep_adjusted_quadratic hm hlo hhi (by linarith : 0 ≤ C)).trans
  apply (le_div_iff₀ (by linarith : 0 < 4*(C-2))).mpr
  nlinarith [sq_nonneg (2*(C-2)*(h : ℝ)-C)]

/-- For a coefficient of at least three, integrality improves the uniform bound to two. -/
theorem minStep_adjusted_le_two {S : Finset ℤ} {x lo hi : ℤ} {h : ℕ} {C : ℝ}
    (hm : IsMinStep S x h) (hlo : lo ≤ x - (h : ℤ)) (hhi : x + (h : ℤ) ≤ hi)
    (hC : 3 ≤ C) :
    secondDiff (fun t => (t : ℝ)^2 - C * holePotential (Icc lo hi \ S) t) x h ≤ 2 := by
  apply (minStep_adjusted_quadratic hm hlo hhi (by linarith : 0 ≤ C)).trans
  by_cases hh : h = 1
  · simp [hh]
  have hh' : (2 : ℝ) ≤ h := by
    have hp := hm.1
    exact_mod_cast (by omega : 2 ≤ h)
  have hh₁ : 0 ≤ (h : ℝ) - 1 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hC (mul_nonneg (Nat.cast_nonneg h) hh₁)
  nlinarith only [hprod, mul_nonneg hh₁ (sub_nonneg.mpr hh')]

end Erdos142MidpointHoles
