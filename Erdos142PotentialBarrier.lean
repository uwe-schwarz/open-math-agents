import Mathlib

/-! A quadratic barrier after subtracting the absolute-value potentials of missing sites. -/

open Finset

namespace Erdos142PotentialBarrier

private def siteSlope (c z : ℤ) : ℝ := if z < c then 1 else -1

private def remainder (x c z : ℤ) : ℝ :=
  |(x : ℝ) - z| - |(c : ℝ) - z| - siteSlope c z * ((x : ℝ) - c)

private lemma remainder_left {x c z : ℤ} (h : z < c) :
    remainder x c z = 2 * max ((z : ℝ) - x) 0 := by
  have h' : (z : ℝ) ≤ c := by exact_mod_cast h.le
  unfold remainder siteSlope
  rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h')]
  rcases le_total (z : ℝ) x with hz | hz <;>
    simp [abs_of_nonneg, abs_of_nonpos, sub_nonneg, hz]
  ring

private lemma remainder_right {x c z : ℤ} (h : c ≤ z) :
    remainder x c z = 2 * max ((x : ℝ) - z) 0 := by
  have h' : (c : ℝ) ≤ z := by exact_mod_cast h
  unfold remainder siteSlope
  rw [ite_eq_right (not_lt.mpr h), abs_of_nonpos (sub_nonpos.mpr h')]
  rcases le_total (z : ℝ) x with hz | hz <;>
    simp [abs_of_nonneg, abs_of_nonpos, sub_nonneg, hz]
  ring

private lemma remainder_nonneg (x c z : ℤ) : 0 ≤ remainder x c z := by
  rcases lt_or_ge z c with h | h
  · rw [remainder_left h]; positivity
  · rw [remainder_right h]; positivity

/-- The upper Riemann sum on one grid cell differs from the integral of a
one-sided linear function by at most twice the squared width. -/
private lemma ramp (y w : ℝ) (hw : 0 ≤ w) :
    w * (2 * max (y + w) 0) ≤ max (y + w) 0 ^ 2 - max y 0 ^ 2 + 2 * w ^ 2 := by
  by_cases h : 0 ≤ y
  · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ y + w)]
    nlinarith [sq_nonneg w]
  · rw [max_eq_right (le_of_not_ge h)]
    by_cases h' : 0 ≤ y + w
    · rw [max_eq_left h']
      nlinarith [sq_nonneg y, sq_nonneg w]
    · rw [max_eq_right (le_of_not_ge h')]
      nlinarith [sq_nonneg w]

private def grid (u : ℤ) (v i : ℕ) : ℤ := u + (i : ℤ) * v

private lemma grid_mono (u : ℤ) (v : ℕ) : Monotone (grid u v) := by
  intro i j h
  unfold grid
  gcongr

private lemma grid_succ (u : ℤ) (v i : ℕ) :
    grid u v (i+1) = grid u v i + v := by simp [grid]; ring

private def primitive (x u : ℤ) (v j i : ℕ) : ℝ :=
  if i ≤ j then max ((grid u v i : ℝ) - x) 0 ^ 2
  else ((x : ℝ) - grid u v j) ^ 2 - max ((x : ℝ) - grid u v i) 0 ^ 2

private lemma square_parts (t : ℝ) : max (-t) 0 ^ 2 = t ^ 2 - max t 0 ^ 2 := by
  rcases le_total 0 t with h | h <;>
    simp [h]

private lemma primitive_right {x u : ℤ} {v j i : ℕ} (h : j ≤ i) :
    primitive x u v j i =
    ((x : ℝ) - grid u v j) ^ 2 - max ((x : ℝ) - grid u v i) 0 ^ 2 := by
  rcases eq_or_lt_of_le h with rfl | h'
  · simp only [primitive, le_refl, ite_true]
    simpa only [neg_sub] using square_parts ((x : ℝ) - grid u v j)
  · simp [primitive, h'.not_ge]

private theorem cell_bound {holes : Finset ℤ} {u x : ℤ} {v j i : ℕ} {β : ℝ}
    (hβ : 0 ≤ β)
    (hm : ((holes ∩ Ico (grid u v i) (grid u v (i+1))).card : ℝ) ≤ β * v) :
    ∑ z ∈ holes ∩ Ico (grid u v i) (grid u v (i+1)), remainder x (grid u v j) z ≤
      β * (primitive x u v j (i+1) - primitive x u v j i + 2 * (v : ℝ)^2) := by
  let l := grid u v i
  let r := grid u v (i+1)
  let cell := holes ∩ Ico l r
  have hr : (r : ℝ) = (l : ℝ) + v := by exact_mod_cast grid_succ u v i
  have compare (T : ℝ) (hT : 0 ≤ T) (h : ∀ z ∈ cell, remainder x (grid u v j) z ≤ T) :
      ∑ z ∈ cell, remainder x (grid u v j) z ≤ β * ((v : ℝ) * T) := calc
    _ ≤ ∑ _z ∈ cell, T := sum_le_sum h
    _ = (cell.card : ℝ) * T := by simp
    _ ≤ (β * v) * T := mul_le_mul_of_nonneg_right hm hT
    _ = _ := by ring
  by_cases hij : i < j
  · have h1 : i+1 ≤ j := hij
    have hp : primitive x u v j (i+1) = max ((r : ℝ) - x) 0 ^ 2 := ite_eq_left h1
    have hp' : primitive x u v j i = max ((l : ℝ) - x) 0 ^ 2 := ite_eq_left hij.le
    rw [hp, hp']
    apply le_trans (compare (2 * max ((r : ℝ) - x) 0) (by positivity) ?_)
    · apply mul_le_mul_of_nonneg_left _ hβ
      convert! ramp ((l : ℝ) - x) v (by positivity) using 1 <;> rw [hr] <;> ring_nf
    · intro z hz
      obtain ⟨_, hz'⟩ := mem_inter.mp hz
      have hzr := (mem_Ico.mp hz').2
      rw [remainder_left (hzr.trans_le (grid_mono u v h1))]
      have : (z : ℝ) ≤ r := by exact_mod_cast hzr.le
      gcongr
  · have hji : j ≤ i := by omega
    rw [primitive_right (hji.trans (Nat.le_succ _)), primitive_right hji]
    apply le_trans (compare (2 * max ((x : ℝ) - l) 0) (by positivity) ?_)
    · apply mul_le_mul_of_nonneg_left _ hβ
      have he : ((x : ℝ) - r) + v = (x : ℝ) - l := by rw [hr]; ring
      have h := ramp ((x : ℝ) - r) v (by positivity)
      rw [he] at h
      change _ ≤ (_ - max ((x : ℝ) - r) 0 ^ 2) - (_ - max ((x : ℝ) - l) 0 ^ 2) + _
      linarith only [h]
    · intro z hz
      obtain ⟨_, hz'⟩ := mem_inter.mp hz
      have hzr := (mem_Ico.mp hz').1
      rw [remainder_right ((grid_mono u v hji).trans hzr)]
      have : (l : ℝ) ≤ z := by exact_mod_cast hzr
      gcongr

private theorem remainder_bound {holes : Finset ℤ} {u x : ℤ} {v j B : ℕ} {β : ℝ}
    (hj : j ≤ B) (hβ : 0 ≤ β)
    (hholes : holes ⊆ Ico u (grid u v B))
    (hm : ∀ i < B, ((holes ∩ Ico (grid u v i) (grid u v (i+1))).card : ℝ) ≤ β * v) :
    ∑ z ∈ holes, remainder x (grid u v j) z ≤
    β * (((x : ℝ) - grid u v j) ^ 2 + 2 * (B : ℝ) * (v : ℝ)^2) := by
  have hsum : ∀ i ≤ B, ∑ z ∈ holes ∩ Ico u (grid u v i), remainder x (grid u v j) z ≤
      β * (primitive x u v j i - primitive x u v j 0 + 2 * (i : ℝ) * (v : ℝ)^2) := by
    intro i
    induction i with
    | zero => simp [grid]
    | succ i ih =>
      intro hib
      have hi : i < B := by omega
      have hl : u ≤ grid u v i := by simp [grid, mul_nonneg]
      have hr : grid u v i ≤ grid u v (i+1) := grid_mono u v (Nat.le_succ i)
      let T := holes ∩ Ico u (grid u v i)
      let U := holes ∩ Ico (grid u v i) (grid u v (i+1))
      have hunion : holes ∩ Ico u (grid u v (i+1)) = T ∪ U := by
        ext z
        simp only [T,U,mem_inter,mem_Ico,mem_union]
        change (_ ∧ u ≤ z ∧ z < grid u v (i+1)) ↔ _
        grind
      have hd : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact (not_lt.mpr (mem_Ico.mp (mem_inter.mp hz').2).1) (mem_Ico.mp (mem_inter.mp hz).2).2
      rw [hunion, sum_union hd]
      have ha := ih hi.le
      have hb := cell_bound (x := x) (j := j) hβ (hm i hi)
      change (∑ z ∈ T, remainder x (grid u v j) z) ≤ _ at ha
      change (∑ z ∈ U, remainder x (grid u v j) z) ≤ _ at hb
      push_cast
      linarith only [ha, hb]
  have h := hsum B le_rfl
  rw [inter_eq_left.mpr hholes, primitive_right hj] at h
  have h0 : 0 ≤ primitive x u v j 0 := by simp [primitive]
  nlinarith only [h, mul_nonneg hβ h0,
    mul_nonneg hβ (sq_nonneg (max ((x : ℝ) - grid u v B) 0))]

/-- Subtracting one affine function gives a quadratic lower and upper barrier,
with an error proportional to the cell width times the total window width. -/
theorem affine_barrier_bounds {holes : Finset ℤ} {u : ℤ} {B v j : ℕ} {β C : ℝ}
    (hj : j ≤ B) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hholes : holes ⊆ Ico u (u+(B : ℤ)*v))
    (hm : ∀ i < B, ((holes ∩ Ico (u+(i : ℤ)*v) (u+((i+1 : ℕ) : ℤ)*v)).card : ℝ) ≤ β*v) :
    ∃ a b : ℝ, ∀ x : ℤ,
      (1-C*β)*((x : ℝ) - (u+(j : ℤ)*v : ℤ))^2 - 2*C*β*(B : ℝ)*(v : ℝ)^2 ≤
        (x : ℝ)^2 - C*(∑ z ∈ holes, |(x : ℝ) - z|) - (a*x+b) ∧
      (x : ℝ)^2 - C*(∑ z ∈ holes, |(x : ℝ) - z|) - (a*x+b) ≤
        ((x : ℝ) - (u+(j : ℤ)*v : ℤ))^2 := by
  let c := grid u v j
  let m := ∑ z ∈ holes, siteSlope c z
  let p := ∑ z ∈ holes, |(c : ℝ) - z|
  refine ⟨2*c-C*m, -(c : ℝ)^2-C*p+C*m*c, fun x => ?_⟩
  have hs : ∑ z ∈ holes, remainder x c z =
      (∑ z ∈ holes, |(x : ℝ) - z|) - p - m*((x : ℝ)-c) := by
    simp [remainder, p, m, sum_sub_distrib, sum_mul]
  have hr := remainder_bound (x := x) hj hβ hholes hm
  change (∑ z ∈ holes, remainder x c z) ≤ β*(((x : ℝ)-c)^2+2*(B : ℝ)*(v : ℝ)^2) at hr
  have hn : 0 ≤ ∑ z ∈ holes, remainder x c z := sum_nonneg fun z _ => remainder_nonneg x c z
  rw [hs] at hr hn
  change _ ≤ (x : ℝ)^2 - C*_ - ((2*(c : ℝ)-C*m)*x+(-(c : ℝ)^2-C*p+C*m*c)) ∧ _ ≤ ((x : ℝ)-c)^2
  change (1-C*β)*((x : ℝ)-c)^2 - 2*C*β*(B : ℝ)*(v : ℝ)^2 ≤ _ ∧ _
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hr hC, mul_nonneg hC hn]

end Erdos142PotentialBarrier
