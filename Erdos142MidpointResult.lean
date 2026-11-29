import Erdos142UniformHeight
import Erdos142Hunter

/-! Density forces a small signed second difference, a limitation of a possible
digit construction for Erdős problem 142 raised by Zach Hunter in 2023. -/

open Filter Finset Erdos142FourierRegularity Erdos142Hunter Erdos142UniformHeight

namespace Erdos142MidpointResult

private theorem regular_height {δ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hη : 0 ≤ η) (he : η ≤ δ^3/100) :
    UniformHeight (RegularCells δ η) := by
  classical
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  intro A _ h F H hF hgap
  let L := n.sqrt
  have hL : 100 ≤ L := Nat.le_sqrt.mpr hn
  let misses := (range L).filter (fun i => ¬Good A L i δ η)
  let bad := misses.image ((↑) : ℕ → ℤ)
  let X (i : ℤ) := cellMask A L i.toNat
  let carrier := A.image ((↑) : ℕ → ℤ)
  have count : 1000*bad.card ≤ L := by
    exact (Nat.mul_le_mul_left _ card_image_le).trans (show 1000*misses.card ≤ L from h)
  apply uniform_height (M := L) (L := L) (carrier := carrier) X hL (by omega) count
    hδ hδ₁ hη he _ _ _ (bounds_cast (T := carrier) Subset.rfl hF)
    (unitGap_cast (T := carrier) Subset.rfl hgap)
  · exact fun _ => filter_subset _ _
  · intro i hi _ _ u hu
    have hmem := (mem_filter.mp (show u ∈ slice A (i.toNat*L) 1 L from hu)).2
    simp only [Nat.mul_one] at hmem
    exact mem_image.mpr ⟨_,hmem,by push_cast; rw [Int.toNat_of_nonneg hi]⟩
  · intro i hi him hgood
    have hin : i.toNat < L := by omega
    have good : Good A L i.toNat δ η := by
      by_contra hwrong
      exact hgood (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr hin,hwrong⟩,
        Int.toNat_of_nonneg hi⟩)
    exact good

/-- An affirmative answer to Hunter's signed midpoint-gap question for every positive density. -/
theorem polynomial_midpoint_gap {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧
      (∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N:ℝ) ≤ S.card →
        ∀ (F : ℕ → ℝ) (H : ℝ), (∀ x ∈ S, 0 ≤ F x ∧ F x ≤ H) → UnitGap S F →
          (N:ℝ)^θ ≤ 64000*H) ∧
      (∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N:ℝ) ≤ S.card →
        ∀ f : ℕ → ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
          ∃ a d : ℕ, 0 < d ∧ a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧
            f a + f (a+2*d) - 2*f (a+d) ≤ 128000*(N:ℝ)^(-θ)) := by
  let δ := α/2
  let η := δ^3/100
  have hd : 0<δ := half_pos hα
  have hd' : δ≤1 := by dsimp [δ]; linarith
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η ≤ 1 := by
    have := pow_le_pow_left₀ hd.le hd' 3
    dsimp [η]
    norm_num at this
    linarith
  apply of_uniform_cell_height (δ := δ) (η := η) hd hη hη'
  rw [show α-δ=δ by dsimp [δ]; ring]
  exact regular_height hd hd' hη.le le_rfl

end Erdos142MidpointResult
