import Erdos142TorusDefs

/-! A modular midpoint in a new triangle with one new and one retained endpoint. -/

namespace Erdos142Torus

private theorem center_offsets {c d : Point} (hc : c = A ∨ c = D ∨ c = C)
    (hd : d = A ∨ d = D ∨ d = C) :
    ∃ i j : ℤ, 2 * d.1 - 2 * c.1 = i ∧ 2 * d.2 - 2 * c.2 = j := by
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  · exact ⟨0, 0, by norm_num [A, D, C]⟩
  · exact ⟨-1, 1, by norm_num [A, D, C]⟩
  · exact ⟨0, 1, by norm_num [A, D, C]⟩
  · exact ⟨1, -1, by norm_num [A, D, C]⟩
  · exact ⟨0, 0, by norm_num [A, D, C]⟩
  · exact ⟨1, 0, by norm_num [A, D, C]⟩
  · exact ⟨0, -1, by norm_num [A, D, C]⟩
  · exact ⟨-1, 0, by norm_num [A, D, C]⟩
  · exact ⟨0, 0, by norm_num [A, D, C]⟩

private theorem cast_zero_of_between {i : ℤ} (lo : (-1 : ℝ) < i) (hi : (i : ℝ) < 1) :
    (i : ℝ) = 0 := by
  have lo' : (-1 : ℤ) < i := by exact_mod_cast lo
  have hi' : i < (1 : ℤ) := by exact_mod_cast hi
  have : i = 0 := by omega
  simp [this]

/-- The retained endpoint lies beyond the original collar, or the C chart crosses the
upper boundary of the square. The second alternative gives the horizontal separation. -/
theorem mixed_geometry {c d p y q : Point} (hc : c = A ∨ c = D ∨ c = C)
    (hd : d = A ∨ d = D ∨ d = C) (hp : Patch c p) (hy : Patch d y)
    (hq : Kept q) (hm : Mid p y q) :
    (u c p+u c q = 2*u d y ∧ v c p+v c q = 2*v d y ∧
      0 ≤ u c q ∧ a+gap ≤ w c q) ∨
      (c=C ∧ 1/10+u c p-v c p ≤ 2*(u d y-v d y)) := by
  by_cases wrap : c=C ∧ 1/10+u c p-v c p ≤ 2*(u d y-v d y)
  · exact Or.inr wrap
  left
  obtain ⟨hold, hA, hD⟩ := hq
  obtain ⟨pu, pv, pw⟩ := hp
  obtain ⟨yu, yv, yw⟩ := hy
  obtain ⟨i, j, hx, hy'⟩ := hm
  obtain ⟨ix, iy, hix, hiy⟩ := center_offsets hc hd
  have bounds : (1 / 4 : ℝ) ≤ q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 < 1 ∧ primary q ≤ 7/5 := by
    rcases hold with h | h | h <;> obtain ⟨_, _, _, _, _, _⟩ := h
    all_goals grind [primary]
  have centers : (1 / 2 : ℝ) ≤ c.1 ∧ c.1 ≤ 1 ∧ 2/5 ≤ c.2 ∧ c.2 ≤ 9/10 := by
    rcases hc with rfl | rfl | rfl <;> norm_num [A, D, C]
  obtain ⟨qx₀, qx₁, qy₀, qy₁, qs⟩ := bounds
  obtain ⟨cx₀, cx₁, cy₀, cy₁⟩ := centers
  dsimp only [w] at pw yw
  have ex : q.1 - c.1 - (u c p - 2 * u d y) = ((ix + i : ℤ) : ℝ) := by
    push_cast
    dsimp only [u]
    linarith
  have ey : q.2 - c.2 - (v c p - u c p - 2 * (v d y - u d y)) =
      ((iy + j : ℤ) : ℝ) := by
    push_cast
    dsimp only [v, u, primary]
    linarith
  have zx : ((ix + i : ℤ) : ℝ) = 0 := by
    apply cast_zero_of_between <;> rw [← ex] <;> dsimp only [a] at pw yw <;> linarith
  rw [zx] at ex
  have zy : ((iy + j : ℤ) : ℝ) = 0 := by
    have lower : (-1:ℝ)<((iy+j:ℤ):ℝ) := by
      push_cast
      rcases hc with rfl | rfl | rfl
      · norm_num [A,a] at ey pw yw pu pv
        linarith
      · have qslo : 13/20 < primary q := by rcases hold with h|h|h <;> grind
        dsimp only [primary] at qslo
        norm_num [D,a] at ex ey pw yw pu pv
        linarith
      · have safe := lt_of_not_ge (fun hz => wrap ⟨rfl,hz⟩)
        norm_num [C,a] at ey pw yw pu pv safe
        linarith
    apply cast_zero_of_between lower
    rw [←ey]
    dsimp only [a] at pw yw
    linarith
  rw [zy] at ey
  have eu : u c p + u c q = 2 * u d y := by dsimp only [u] at *; linarith
  have ev : v c p + v c q = 2 * v d y := by dsimp only [v, u, primary] at *; linarith
  have ew : w c p + w c q = 2 * w d y := by dsimp only [w]; linarith
  have local_bounds : -(4*a/5) < u c q ∧ u c q < 8*a/5 ∧
      -(2 * a) < v c q ∧ v c q < 2 * a := by constructor <;> grind
  have cd : c = A ∨ c = D := by
    rcases hc with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · norm_num [C, v, primary, a] at local_bounds qs
      linarith [local_bounds.2.2.2]
  have positive : 0 ≤ u c q ∧ 0 ≤ v c q := by
    rcases cd with rfl | rfl
    · norm_num [A, u, v, primary] at qs ⊢
      constructor <;> linarith
    · have qlow : q.1 < 1 / 2 := by
        rcases hold with h | h | h
        · obtain ⟨_, _, _, _, _, hs⟩ := h
          norm_num [D, v, primary, a] at local_bounds hs
          linarith [local_bounds.2.2.2]
        · obtain ⟨_, _, _, hb, _, _⟩ := h
          norm_num [D, u, v, primary, a] at local_bounds
          linarith [local_bounds.1, local_bounds.2.2.2]
        · exact h.2.1
      norm_num [D, u, v, primary] at qs ⊢
      constructor <;> linarith
  have far : a + gap ≤ w c q := by
    by_contra! h
    have hit : Collar c q := ⟨positive.1, positive.2, h⟩
    rcases cd with rfl | rfl
    · exact hA hit
    · exact hD hit
  exact ⟨eu,ev,positive.1,far⟩

end Erdos142Torus
