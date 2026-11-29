import Mathlib

/-! Radix separation of a finite orbit in a product of unit circles. -/

namespace Erdos142Torus

/-- Zero-based coordinates: coordinate `t` has denominator `m^(t+1)`. -/
theorem radix_residue_gap {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {e : ℕ}
    (he : 0 < e) (hen : e < m ^ n) :
    ∃ t < n, m ^ t ≤ e % m ^ (t + 1) ∧
      e % m ^ (t + 1) + m ^ t ≤ m ^ (t + 1) := by
  induction n generalizing e with
  | zero => simp at hen; omega
  | succ n ih =>
    by_cases h : m ∣ e
    · obtain ⟨q, rfl⟩ := h
      have hq : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he
      have hqn : q < m ^ n := by
        rw [pow_succ'] at hen
        exact lt_of_mul_lt_mul_left' hen
      obtain ⟨t, ht, hlo, hhi⟩ := ih hq hqn
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · rw [pow_succ' m (t + 1), Nat.mul_mod_mul_left, pow_succ' m t]
        exact Nat.mul_le_mul_left _ (by simpa only [pow_succ' m t] using hlo)
      · rw [pow_succ' m (t + 1), Nat.mul_mod_mul_left, pow_succ' m t, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by simpa only [pow_succ' m t] using hhi)
    · have hnz : e % m ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      have hlt := Nat.mod_lt e (by omega : 0 < m)
      exact ⟨0, by omega, by simpa using (show 1 ≤ e % m by omega),
        by simpa using (show e % m + 1 ≤ m by omega)⟩

/-- The same coordinate works for every starting grid residue, including translated starts. -/
theorem radix_shifted_residue_gap {m n j k : ℕ} (hm : 2 ≤ m) (hjk : j < k)
    (hkn : k < m ^ n) :
    ∃ t < n, ∀ s : ℕ,
      let q := m ^ (t + 1)
      let d := Nat.dist ((s + j) % q) ((s + k) % q)
      m ^ t ≤ d ∧ d + m ^ t ≤ q := by
  obtain ⟨t, ht, hlo, hhi⟩ := radix_residue_gap hm n (e := k - j) (by omega) (by omega)
  refine ⟨t, ht, fun s => ?_⟩
  dsimp only
  have h := Nat.add_mod_add_ite (s + j) (k - j) (m ^ (t + 1))
  rw [show s + j + (k - j) = s + k by omega] at h
  unfold Nat.dist
  split_ifs at h <;> omega

/-- A translated radix orbit coordinate, represented in the half-open unit interval. -/
noncomputable def radixCoord (m t j : ℕ) (a : ℝ) : ℝ :=
  Int.fract (a + (j : ℝ) / (m ^ (t + 1) : ℕ))

/-- For some coordinate, every lift of the translated endpoint difference has magnitude
at least `1 / m`. The integer lift and the real translation can vary by coordinate. -/
theorem radix_orbit_separated {m n j k : ℕ} (hm : 2 ≤ m) (hjk : j < k)
    (hkn : k - j < m ^ n) :
    ∃ t < n, ∀ (a : ℝ) (z : ℤ),
      1 / (m : ℝ) ≤ |radixCoord m t k a - radixCoord m t j a + z| := by
  let e := k - j
  obtain ⟨t, ht, hlo, hhi⟩ := radix_residue_gap hm n (e := e) (by dsimp [e]; omega)
    (by dsimp [e]; omega)
  let q := m ^ (t + 1)
  have hq : 0 < q := pow_pos (by omega) _
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hscale : 1 / (m : ℝ) = (m ^ t : ℕ) / (q : ℝ) := by
    dsimp [q]
    push_cast
    rw [pow_succ]
    field_simp
  have hlow : 1 / (m : ℝ) ≤ (e % q : ℕ) / (q : ℝ) := by
    rw [hscale]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hqr.le
  have hhigh : (e % q : ℕ) / (q : ℝ) + 1 / (m : ℝ) ≤ 1 := by
    rw [hscale, ← add_div, div_le_one hqr]
    exact_mod_cast hhi
  have hjk' : (j : ℝ) + e = k := by exact_mod_cast (show j + e = k by dsimp [e]; omega)
  have hdiv : (k : ℝ) / q - (j : ℝ) / q = (e % q : ℕ) / (q : ℝ) + (e / q : ℕ) := by
    have hpart : ((e % q : ℕ) : ℝ) + (q : ℝ) * (e / q : ℕ) = e := by
      exact_mod_cast Nat.mod_add_div e q
    field_simp
    linarith
  refine ⟨t, ht, fun a z => ?_⟩
  let b : ℤ := (e / q : ℕ) + ⌊a + (j : ℝ) / q⌋ - ⌊a + (k : ℝ) / q⌋ + z
  have heq : radixCoord m t k a - radixCoord m t j a + z =
      (e % q : ℕ) / (q : ℝ) + (b : ℝ) := by
    change Int.fract (a + (k : ℝ) / q) - Int.fract (a + (j : ℝ) / q) + z = _
    simp only [b, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linarith only [Int.floor_add_fract (a + (k : ℝ) / q),
      Int.floor_add_fract (a + (j : ℝ) / q), hdiv]
  rw [heq, le_abs']
  by_cases hb : 0 ≤ b
  · right
    have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  · left
    have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith

/-- Sup-norm witness in canonical fractional coordinates for any translated orbit. -/
theorem radix_fract_separated {m n j k : ℕ} (hm : 2 ≤ m) (hjk : j < k)
    (hkn : k - j < m ^ n) (β : ℕ → ℝ) :
    ∃ i < n, 1 / (m : ℝ) ≤
      |Int.fract (β i + (j : ℝ) / (m : ℝ) ^ (i + 1)) -
       Int.fract (β i + (k : ℝ) / (m : ℝ) ^ (i + 1))| := by
  obtain ⟨i, hi, h⟩ := radix_orbit_separated hm hjk hkn
  refine ⟨i, hi, ?_⟩
  rw [abs_sub_comm]
  simpa only [radixCoord, Nat.cast_pow, Int.cast_zero, add_zero] using h (β i) 0

end Erdos142Torus
