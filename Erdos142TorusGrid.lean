import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! An equally spaced grid of breakpoints selects a supporting affine score by rounding. -/

noncomputable section
namespace Erdos142Torus.Grid

def radius (n : ℕ) (W : ℝ) (i : Fin n) : ℝ := W*((i.val:ℝ)+1)/n

def slope (n : ℕ) (a W : ℝ) (i : Fin n) : ℝ := a / radius n W i

def scale (n : ℕ) (H : ℝ) (i : Fin n) : ℝ := H^(n-i.val)

private theorem radius_pos {n : ℕ} {W : ℝ} (hW : 0 < W) (i : Fin n) : 0 < radius n W i := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  unfold radius
  positivity

theorem radius_le {n : ℕ} {W : ℝ} (hW : 0 ≤ W) (i : Fin n) : radius n W i ≤ W := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply (div_le_iff₀ hn).mpr
  apply mul_le_mul_of_nonneg_left _ hW
  exact_mod_cast i.isLt

theorem slope_ge {n : ℕ} {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W) (i : Fin n) :
    a/W ≤ slope n a W i := by
  exact div_le_div_of_nonneg_left ha (radius_pos hW i) (radius_le hW.le i)

theorem slope_antitone {n : ℕ} {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W) : Antitone (slope n a W) := by
  intro i j hij
  apply div_le_div_of_nonneg_left ha (radius_pos hW i)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply mul_le_mul_of_nonneg_left _ hW.le
  exact_mod_cast Nat.succ_le_succ hij

theorem scale_bounds {n : ℕ} {H : ℝ} (hH : 1 ≤ H) (i : Fin n) :
    H ≤ scale n H i ∧ scale n H i ≤ H^n := by
  constructor
  · simpa [scale] using (pow_le_pow_right₀ hH (show 1 ≤ n-i.val by omega))
  · exact pow_le_pow_right₀ hH (Nat.sub_le ..)

theorem scale_step {n : ℕ} {H : ℝ} (hH : 1 ≤ H) {i j : Fin n} (hij : j < i) :
    H * scale n H i ≤ scale n H j := by
  unfold scale
  rw [←pow_succ']
  apply pow_le_pow_right₀ hH
  change j.val < i.val at hij
  omega

/-- The first grid point strictly above `lo` is below `hi` when the interval is wider
than one grid spacing. The index is zero-based. -/
theorem select {n : ℕ} (hn : 0 < n) {W lo hi : ℝ} (hW : 0 < W) (hl : 0 ≤ lo)
    (hh : hi ≤ W) (sep : lo+W/n < hi) :
    ∃ i : Fin n, lo < radius n W i ∧ radius n W i < hi := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  let t := lo*n/W
  have tn : 0 ≤ t := by dsimp [t]; positivity
  have idt : t*W=lo*n := by dsimp [t]; field_simp
  have flo := Nat.floor_le tn
  have high := Nat.lt_floor_add_one t
  have bound : (⌊t⌋₊:ℝ)+1 < hi*n/W := by
    apply (lt_div_iff₀ hW).mpr
    have step : lo*n+W < hi*n := by
      have h' := mul_lt_mul_of_pos_right sep npos
      field_simp at h' ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_right flo hW.le]
  have valLt : ⌊t⌋₊ < n := by
    have e : hi*n/W ≤ n := (div_le_iff₀ hW).mpr (by nlinarith [mul_le_mul_of_nonneg_right hh npos.le])
    exact_mod_cast (show (⌊t⌋₊:ℝ) < n by linarith)
  refine ⟨⟨⌊t⌋₊,valLt⟩,?_,?_⟩
  · apply (lt_div_iff₀ npos).mpr
    change lo*n < W*((⌊t⌋₊:ℝ)+1)
    nlinarith [mul_lt_mul_of_pos_right high hW]
  · apply (div_lt_iff₀ npos).mpr
    exact (mul_comm ..).trans_lt ((lt_div_iff₀ hW).mp bound)

/-- A quadratic inequality in the two chart coordinates guarantees a mesh witness. -/
theorem window {n : ℕ} (hn : 0<n) {a W η u v : ℝ} (ha : 0<a) (hW : 0<W)
    (hu : 0≤u) (huW : u-v ≤ W) (head : 0 < a-v-η)
    (inside : u*(a+v+η) < (a-v-η)*(W-v-2*W/n)) :
    ∃ i : Fin n, η < a-slope n a W i*u-v ∧ 2*a < slope n a W i*(W+u-v) := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  let z := a-v-η
  have hz : 0<z := head
  obtain ⟨i,lo,hi⟩ := select hn hW (show 0 ≤ a*u/z by positivity)
    (show (W+u-v)/2 ≤ W by linarith) (show a*u/z+W/n < (W+u-v)/2 by
      apply (lt_sub_iff_add_lt).mp
      apply (div_lt_iff₀ hz).mpr
      dsimp [z]
      linear_combination inside / 2)
  have hr := radius_pos hW i
  have xl := (div_lt_iff₀ hz).mp lo
  dsimp [z] at xl
  refine ⟨i,?_,?_⟩
  · unfold slope
    have e : a/radius n W i*u < a-v-η := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hr).mpr
      nlinarith only [xl]
    linarith
  · unfold slope
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hr).mpr
    nlinarith [mul_lt_mul_of_pos_left hi ha]

/-- A tangent to (A-v)(B-v)/(C+v) is a global lower bound on the positive half-line. -/
def tangentSlope (A B C z : ℝ) := 1-(A+C)*(B+C)/(z+C)^2
def tangentIntercept (A B C z : ℝ) := -(A+B+C)+(A+C)*(B+C)*(2*z+C)/(z+C)^2

theorem tangent {A B C z u v : ℝ} (hK : 0 ≤ (A+C)*(B+C)) (hz : 0 < z+C)
    (hv : 0 < v+C) (hu : u < tangentSlope A B C z*v+tangentIntercept A B C z) :
    u*(v+C) < (A-v)*(B-v) := by
  have id : (A-v)*(B-v)-(tangentSlope A B C z*v+tangentIntercept A B C z)*(v+C) =
      ((A+C)*(B+C)/(z+C)^2)*(v-z)^2 := by
    unfold tangentSlope tangentIntercept
    field_simp [hz.ne']
    ring
  have positive := mul_nonneg (div_nonneg hK (sq_nonneg (z+C))) (sq_nonneg (v-z))
  linarith [mul_lt_mul_of_pos_right hu hv]

end Erdos142Torus.Grid
