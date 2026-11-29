import Erdos142TorusBlock
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Counting the integer points in separated level sets of the total block weight. -/

namespace Erdos142Torus
open Finset

def distSq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

theorem shell_count {N d : ℕ} {s : Finset ℕ} (hs : s ⊆ range N)
    (coords : ℕ → ℕ → Point) (scale : ℝ) (hscale : 0 ≤ scale)
    (inside : ∀ j ∈ s, ∀ i < d, coords i j ∈ Block)
    (midpoints : ∀ x y z : ℕ, x+z=y+y → ∀ i, Mid (coords i x) (coords i y) (coords i z))
    (separate : ∀ x ∈ s, ∀ z ∈ s, x ≠ z →
      ∃ i < d, 2 ≤ scale * distSq (coords i x) (coords i z)) :
    s.card ≤ (⌊scale * (d * blockBound)⌋₊ + 1) * rothNumberNat N := by
  classical
  let total (j : ℕ) := ∑ i ∈ range d, blockWeight (coords i j)
  let level (j : ℕ) := ⌊scale * total j⌋₊
  let bins := range (⌊scale * (d * blockBound)⌋₊ + 1)
  have nn {j} (hj : j ∈ s) : 0 ≤ total j :=
    sum_nonneg (fun i hi => (block_bounds (inside j hj i (mem_range.mp hi))).1)
  have maps : ∀ j ∈ s, level j ∈ bins := by
    intro j hj
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_left _ hscale
    calc
      total j ≤ ∑ _i ∈ range d, blockBound :=
        sum_le_sum (fun i hi => (block_bounds (inside j hj i (mem_range.mp hi))).2)
      _ = _ := by simp
  have free (k : ℕ) : ThreeAPFree ((s.filter (fun j => level j = k) : Finset ℕ) : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz heq
    obtain ⟨xs,xk⟩ := mem_filter.mp hx
    obtain ⟨ys,yk⟩ := mem_filter.mp hy
    obtain ⟨zs,zk⟩ := mem_filter.mp hz
    by_contra hne
    obtain ⟨i,hi,hfar⟩ := separate x xs z zs hne
    let delta (i : ℕ) := distSq (coords i x) (coords i z)
    have hd : delta i ≤ ∑ j ∈ range d, delta j :=
      single_le_sum (f := delta) (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr hi)
    have hjensen : 2*total y + ∑ j ∈ range d, delta j ≤ total x + total z := by
      have hb := sum_le_sum (s := range d) (fun j hj =>
        block_gap (inside x xs j (mem_range.mp hj)) (inside y ys j (mem_range.mp hj))
          (inside z zs j (mem_range.mp hj)) (midpoints x y z heq j))
      simpa only [total,delta,distSq,sum_add_distrib,add_assoc,mul_sum] using hb
    have hsum : scale * (2*total y + delta i) ≤ scale * (total x+total z) :=
      mul_le_mul_of_nonneg_left ((by linarith : 2*total y + delta i ≤ total x+total z)) hscale
    change 2 ≤ scale * delta i at hfar
    have hxl := Nat.lt_floor_add_one (scale * total x)
    have hzl := Nat.lt_floor_add_one (scale * total z)
    have hyl := Nat.floor_le (mul_nonneg hscale (nn ys))
    change ⌊scale*total x⌋₊=k at xk
    change ⌊scale*total y⌋₊=k at yk
    change ⌊scale*total z⌋₊=k at zk
    rw [xk] at hxl
    rw [zk] at hzl
    rw [yk] at hyl
    linarith
  calc
    s.card = ∑ k ∈ bins, (s.filter (fun j => level j=k)).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _k ∈ bins, rothNumberNat N := sum_le_sum (fun k _ =>
      (free k).le_rothNumberNat _ (fun _ h => mem_range.mp (hs (mem_filter.mp h).1)) rfl)
    _ = _ := by simp [bins]

end Erdos142Torus
