import Erdos142TorusDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Old endpoints cannot have a midpoint on one of the three new sheets. -/

namespace Erdos142Torus

private theorem old_bounds {p : Point} (hp : Old p) :
    0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ 13/20 < primary p ∧ primary p ≤ 7/5 := by
  rcases hp with h | h | h <;> obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  all_goals exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem old_low {p : Point} (hp : Old p) (hs : primary p < 23/20) : 1 / 2 ≤ p.1 := by
  rcases hp with h | h | h <;> obtain ⟨h₁, _, _, _, h₅, _⟩ := h <;> first | exact h₁ | linarith

private theorem old_high {p : Point} (hp : Old p) (hs : 23/20 < primary p) :
    (1 / 2 ≤ p.1 ∧ p.2 < 1 / 2) ∨ p.1 < 1 / 2 := by
  rcases hp with h | h | h <;> obtain ⟨h₁, h₂, _, h₄, _, h₆⟩ := h
  · linarith
  · exact Or.inl ⟨h₁, h₄⟩
  · exact Or.inr h₂

/-- A point outside the deleted collar in the inward quadrant has large total deficit. -/
private theorem collar_lower {c p : Point} (hc : ¬Collar c p)
    (hu : 0 ≤ u c p) (hv : 0 ≤ v c p) : a + gap ≤ w c p :=
  le_of_not_gt fun hw => hc ⟨hu, hv, hw⟩

/-- Integer carries in the horizontal and primary-sum coordinates of the sumset contact. -/
private theorem contact_carries {x y z c : Point} {ic jc : ℤ}
    (hcx : 2 * c.1 = (ic : ℝ)) (hcs : 2 * primary c = 4/5 + (jc : ℝ))
    (hmid : Mid x y z) :
    ∃ i j : ℤ, x.1 + z.1 + 2 * u c y = i ∧
      primary x + primary z + 2 * v c y = 4/5 + (j : ℝ) := by
  obtain ⟨i, j, h, h'⟩ := hmid
  refine ⟨i + ic, i + j + jc, ?_, ?_⟩
  · push_cast
    dsimp [u]
    linarith
  · push_cast
    dsimp [v, primary] at *
    linarith

private theorem exclude_contact {x y z c : Point}
    (hx : Kept x) (hz : Kept z) (hy : Patch c y)
    (hi : ∃ i j : ℤ, x.1 + z.1 + 2 * u c y = i ∧
      primary x + primary z + 2 * v c y = 4/5 + (j : ℝ)) : False := by
  obtain ⟨hxo, hxA, hxD⟩ := hx
  obtain ⟨hzo, hzA, hzD⟩ := hz
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅⟩ := old_bounds hxo
  obtain ⟨z₀, z₁, z₂, z₃, z₄, z₅⟩ := old_bounds hzo
  obtain ⟨hu, hv, hsum⟩ := hy
  change 5 / 4 * u c y + v c y < 1 / 8 at hsum
  obtain ⟨i, j, hI, hJ⟩ := hi
  have i₀ : (0 : ℝ) < i := by linarith
  have i₃ : (i : ℝ) < 3 := by linarith
  have j₀ : (0 : ℝ) < j := by linarith
  have j₃ : (j : ℝ) < 3 := by linarith
  norm_cast at i₀ i₃ j₀ j₃
  have hi' : i = 1 ∨ i = 2 := by omega
  have hj' : j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl <;> norm_num at hJ
  · have xl := old_low hxo (by linarith : primary x < 23/20)
    have zl := old_low hzo (by linarith : primary z < 23/20)
    rcases hi' with rfl | rfl <;> norm_num at hI
    · linarith
    · dsimp [primary] at hJ
      linarith
  · have sx : 23/20 < primary x := by linarith
    have sz : 23/20 < primary z := by linarith
    rcases hi' with rfl | rfl <;> norm_num at hI
    · -- At horizontal carry one, the high endpoints must both be on the D side.
      have both : x.1 < 1 / 2 ∧ z.1 < 1 / 2 := by
        rcases old_high hxo sx with h | h <;> rcases old_high hzo sz with k | k
        · linarith [h.1, k.1]
        · dsimp [primary] at hJ
          linarith [h.2]
        · dsimp [primary] at hJ
          linarith [k.2]
        · exact ⟨h, k⟩
      have hwx := collar_lower hxD (by dsimp [u, D]; linarith [both.1])
        (by dsimp [v, D, primary] at *; linarith)
      have hwz := collar_lower hzD (by dsimp [u, D]; linarith [both.2])
        (by dsimp [v, D, primary] at *; linarith)
      dsimp [w, u, v, D, primary, a, gap] at hwx hwz hJ
      dsimp [u, v, primary] at hI hsum
      linarith
    · -- At horizontal carry two both endpoints are in the inward quadrant of A.
      have hwx := collar_lower hxA (by dsimp [u, A]; linarith)
        (by dsimp [v, A, primary] at *; linarith)
      have hwz := collar_lower hzA (by dsimp [u, A]; linarith)
        (by dsimp [v, A, primary] at *; linarith)
      dsimp [w, u, v, A, primary, a, gap] at hwx hwz hJ
      dsimp [u, v, primary] at hI hsum
      linarith

theorem no_old_old_new {x y z : Point} (hx : Kept x) (hy : New y) (hz : Kept z) :
    ¬Mid x y z := by
  intro hm
  rcases hy with h | h | h
  · exact exclude_contact hx hz h (contact_carries (ic := 2) (jc := 2)
      (by norm_num [A]) (by norm_num [A, primary]) hm)
  · exact exclude_contact hx hz h (contact_carries (ic := 1) (jc := 2)
      (by norm_num [D]) (by norm_num [D, primary]) hm)
  · exact exclude_contact hx hz h.1 (contact_carries (ic := 2) (jc := 3)
      (by norm_num [C]) (by norm_num [C, primary]) hm)

end Erdos142Torus
