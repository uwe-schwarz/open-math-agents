import Mathlib

/-! # Finite averages of translated indicators -/

namespace Erdos142Bohr

open Finset

/-- The mean of the indicator of `A` on the reflected translate `x - H`. -/
noncomputable def avg {G : Type*} [AddCommGroup G] (A H : Finset G) (x : G) : ℝ := by
  classical
  exact ((H.filter (fun h => x - h ∈ A)).card : ℝ) / H.card

/-- A real-valued indicator on a finite set. -/
noncomputable def ind {G : Type*} (A : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

theorem avg_eq {G : Type*} [AddCommGroup G] (A H : Finset G) (x : G) :
    avg A H x = (∑ h ∈ H, ind A (x-h)) / H.card := by
  classical
  simp [avg, ind, Finset.sum_boole]

theorem avg_nonneg {G : Type*} [AddCommGroup G] (A H : Finset G) (x : G) :
    0 ≤ avg A H x := by
  classical
  dsimp [avg]
  positivity

theorem avg_le_one {G : Type*} [AddCommGroup G] (A H : Finset G) (x : G) :
    avg A H x ≤ 1 := by
  classical
  dsimp [avg]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

theorem avg_mono {G : Type*} [AddCommGroup G] {A B : Finset G} (hAB : A ⊆ B)
    (H : Finset G) (x : G) : avg A H x ≤ avg B H x := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : H.filter (fun h => x-h ∈ A) ⊆ H.filter (fun h => x-h ∈ B) := by
    intro h hh
    obtain ⟨hH,hA⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hH,hAB hA⟩
  exact_mod_cast Finset.card_le_card hsub

theorem avg_sum {G : Type*} [AddCommGroup G] [Fintype G] (A H : Finset G)
    (hH : H.Nonempty) : ∑ x, avg A H x = (A.card : ℝ) := by
  classical
  simp_rw [avg_eq, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hj (h : G) : ∑ x : G, ind A (x-h) = (A.card : ℝ) := by
    calc
      _ = ∑ x : G, ind A x := by simpa using (Equiv.sum_comp (Equiv.subRight h) (ind A))
      _ = _ := by
        simp [ind]
  simp_rw [hj]
  have hc : (H.card : ℝ) ≠ 0 := by exact_mod_cast hH.card_pos.ne'
  simp [nsmul_eq_mul, hc]

end Erdos142Bohr
