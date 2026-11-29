import Mathlib

/-!
# Eight equal-norm digit vectors

A trajectory annihilated by `(E - 1)^3 (E + 1)`, where `E` shifts the index
forward, can be two-periodic on a sphere. Eight successive points on that
sphere force this to be the only possibility.
-/

namespace Erdos142EightShell

variable {R : Type*} [CommRing R]

/-- The coefficients on the left are those of `(E - 1)^4 (E + 1)^3`. -/
theorem quadratic_certificate (v : ℕ → R)
    (h : ∀ j < 4, v (j + 4) = v j - 2 * v (j + 1) + 2 * v (j + 3)) :
    v 0 ^ 2 - v 1 ^ 2 - 3 * v 2 ^ 2 + 3 * v 3 ^ 2 +
      3 * v 4 ^ 2 - 3 * v 5 ^ 2 - v 6 ^ 2 + v 7 ^ 2 =
      12 * (v 0 - v 1 - v 2 + v 3) ^ 2 := by
  have h4 := h 0 (by decide)
  have h5 := h 1 (by decide)
  have h6 := h 2 (by decide)
  have h7 := h 3 (by decide)
  norm_num at h4 h5 h6 h7
  rw [h7, h6, h5, h4]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R] {ι : Type*} [Fintype ι]

/-- Eight equal squared norms eliminate both quadratic and linear drift.
This works over the integers, reals, or any linearly ordered commutative ring. -/
theorem eight_shell_periodic (x : ℕ → ι → R) {r : R}
    (rec : ∀ j < 4, ∀ i, x (j + 4) i = x j i - 2 * x (j + 1) i + 2 * x (j + 3) i)
    (shell : ∀ j < 8, ∑ i, (x j i)^2 = r) :
    ∀ j < 6, x (j + 2) = x j := by
  classical
  have sqsum : (∑ i, (x 0 i - x 1 i - x 2 i + x 3 i)^2) = 0 := by
    have hcert := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
      quadratic_certificate (fun j => x j i) (fun j hj => rec j hj i))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcert
    rw [shell 0 (by decide), shell 1 (by decide), shell 2 (by decide), shell 3 (by decide),
      shell 4 (by decide), shell 5 (by decide), shell 6 (by decide), shell 7 (by decide)] at hcert
    linarith
  have drift (i : ι) : x 0 i - x 1 i - x 2 i + x 3 i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sqsum i (Finset.mem_univ i)
    simpa [sub_eq_zero] using hi
  have even4 (i : ι) : x 4 i = 2 * x 2 i - x 0 i := by
    have h4 := rec 0 (by decide) i
    norm_num at h4
    linarith [drift i]
  have sqsum' : (∑ i, (x 2 i - x 0 i)^2) = 0 := by
    have second (i : ι) : (x 0 i)^2 - 2 * (x 2 i)^2 + (x 4 i)^2 = 2 * (x 2 i - x 0 i)^2 := by
      rw [even4 i]
      ring
    have hcert := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => second i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcert
    rw [shell 0 (by decide), shell 2 (by decide), shell 4 (by decide)] at hcert
    linarith
  have even2 (i : ι) : x 2 i = x 0 i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sqsum' i (Finset.mem_univ i)
    simpa [sub_eq_zero] using hi
  intro j hj
  funext i
  have h4 := rec 0 (by decide) i
  have h5 := rec 1 (by decide) i
  have h6 := rec 2 (by decide) i
  have h7 := rec 3 (by decide) i
  norm_num at h4 h5 h6 h7
  have h2 := even2 i
  have h3 := drift i
  interval_cases j <;> norm_num <;> linarith

/-- Natural-digit version with balanced sums, avoiding truncated subtraction. -/
theorem sphere_trajectory_periodic {n b r : ℕ} (x : ℕ → Fin n → ℕ)
    (rec : ∀ j < 4, ∀ i, x (j + 4) i + 2*x (j + 1) i = x j i + 2*x (j + 3) i)
    (shell : ∀ j < 8, x j ∈ Behrend.sphere n b r) :
    ∀ j < 6, x (j + 2) = x j := by
  let z (j : ℕ) (i : Fin n) : ℤ := x j i
  have hzrec (j : ℕ) (hj : j < 4) (i : Fin n) :
      z (j + 4) i = z j i - 2*z (j + 1) i + 2*z (j + 3) i := by
    have hh : z (j + 4) i + 2*z (j + 1) i = z j i + 2*z (j + 3) i := by
      dsimp [z]
      exact_mod_cast rec j hj i
    linarith
  have hzshell (j : ℕ) (hj : j < 8) : ∑ i, (z j i)^2 = (r : ℤ) := by
    have hh : ∑ i, (x j i)^2 = r := (Finset.mem_filter.mp (shell j hj)).2
    dsimp [z]
    exact_mod_cast hh
  intro j hj
  funext i
  have hi := congrFun (eight_shell_periodic z hzrec hzshell j hj) i
  exact Int.ofNat_inj.mp hi

/-- Some shell contains at least the average number of digit vectors, while every
eight-step trajectory on it satisfying the balanced digit equation is two-periodic. -/
theorem exists_large_eight_shell (n b : ℕ) :
    ∃ r ∈ Finset.range (n * (b-1)^2 + 1),
      b^n ≤ (n * (b-1)^2 + 1) * (Behrend.sphere n b r).card ∧
      ∀ x : ℕ → Fin n → ℕ,
        (∀ j < 4, ∀ i, x (j+4) i + 2*x (j+1) i = x j i + 2*x (j+3) i) →
        (∀ j < 8, x j ∈ Behrend.sphere n b r) →
        ∀ j < 6, x (j+2) = x j := by
  obtain ⟨r, hr, hcard⟩ := Behrend.exists_large_sphere_aux n b
  refine ⟨r, hr, ?_, fun x => sphere_trajectory_periodic x⟩
  have hp : (0 : ℝ) < (n * (b-1)^2 : ℕ) + 1 := by positivity
  have h := (div_le_iff₀ hp).mp hcard
  rw [mul_comm] at h
  exact_mod_cast h

end Erdos142EightShell
