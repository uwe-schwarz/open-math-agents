import Mathlib.Tactic

/-! # Counting the distinct supporting lengths of the identity-padding density

At successive changes of supporting cap, the integer vertex is
(cardinality, length). Its edge slope belongs to the interval between the
old and new support slopes, strictly above the old one when ties are
resolved by the greatest length. The distinct positive integer edge vectors
then give a bound of order B^(2/3) when the total coordinate increment is B.
-/

namespace Erdos142SupportPolygon
open Finset

/-- Counting short integer vectors and charging Q+1 for each long one. -/
theorem count_vectors (v : ℕ→ℕ×ℕ) (n B Q : ℕ)
    (inj : Set.InjOn v (range n : Finset ℕ))
    (budget : (∑i∈range n,((v i).1+(v i).2))≤B) :
    n≤(Q+1)^2+B/(Q+1) := by
  classical
  let small := (range n).filter (fun i => (v i).1+(v i).2≤Q)
  let large := (range n) \ small
  have small_sub : small ⊆ range n := filter_subset ..
  have large_sub : large ⊆ range n := sdiff_subset
  have box : small.image v ⊆ (range (Q+1)) ×ˢ (range (Q+1)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have lim := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have sparse := card_le_card box
  rw [card_image_of_injOn (inj.mono small_sub),card_product,card_range] at sparse
  have long (i : ℕ) (hi : i∈large) : Q+1≤(v i).1+(v i).2 := by
    obtain ⟨inRange,notSmall⟩ := mem_sdiff.mp hi
    by_contra! bad
    exact notSmall (mem_filter.mpr ⟨inRange,by omega⟩)
  have cost := (sum_le_sum long).trans ((sum_le_sum_of_subset_of_nonneg large_sub
    (fun _ _ _ => Nat.zero_le _)).trans budget)
  rw [sum_const, nsmul_eq_mul] at cost
  have size := (Nat.le_div_iff_mul_le (Nat.succ_pos Q)).mpr cost
  change large.card≤B/(Q+1) at size
  have split : large.card+small.card=n := by
    simpa only [card_range] using card_sdiff_add_card_eq_card small_sub
  rw [pow_two]
  calc
    n = small.card+large.card := by rw [Nat.add_comm]; exact split.symm
    _ ≤ _ := Nat.add_le_add sparse size

private def edge (a m : ℕ→ℕ) (i : ℕ) : ℕ×ℕ := (a (i+1)-a i,m (i+1)-m i)

private theorem telescopes (f : ℕ→ℕ) (n : ℕ) (inc : ∀i<n,f i≤f (i+1)) :
    ∑i∈range n,(f (i+1)-f i)=f n-f 0 := by
  have aux (s : ℕ) (sn : s≤n) : (∑i∈range s,(f (i+1)-f i))+f 0=f s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ]
      have := ih (by omega)
      have := inc s (by omega)
      omega
  have := aux n le_rfl
  omega

/-- The number of changes for a finite ordered list of genuine supporting
vertices. At vertex i the supporting line is y=u(i)x-D(i). The strict
right inequality holds by choosing the longest minimizer in a tie. -/
theorem support_changes (a m : ℕ→ℕ) (u D : ℕ→ℝ) (n Q : ℕ) (slope : Monotone u)
    (aUp : ∀i<n, a i≤a (i+1)) (mUp : ∀i<n, m i≤m (i+1))
    (touch : ∀i≤n, (m i:ℝ)=u i*a i-D i)
    (nextAbove : ∀i<n, u i*a (i+1)-D i<m (i+1))
    (prevAbove : ∀i<n, u (i+1)*a i-D (i+1)≤m i) :
    n≤(Q+1)^2+((a n-a 0)+(m n-m 0))/(Q+1) := by
  have sides (i : ℕ) (hi : i<n) :
      u i*((edge a m i).1:ℝ)<((edge a m i).2:ℝ) ∧
      ((edge a m i).2:ℝ)≤u (i+1)*((edge a m i).1:ℝ) := by
    simp only [edge,Nat.cast_sub (aUp i hi),Nat.cast_sub (mUp i hi)]
    constructor
    · nlinarith only [touch i hi.le,nextAbove i hi]
    · nlinarith only [touch (i+1) hi,prevAbove i hi]
  have ordered {i j : ℕ} (ij : i<j) (jn : j<n) : edge a m i≠edge a m j := by
    intro eq
    have left := (sides i (ij.trans jn)).2
    rw [eq] at left
    have middle := mul_le_mul_of_nonneg_right (slope (show i+1≤j by omega))
      (Nat.cast_nonneg (α:=ℝ) (edge a m j).1)
    exact (not_lt.mpr (left.trans middle)) (sides j jn).1
  apply count_vectors
  · intro i hi j hj eq
    obtain l | equal | g := lt_trichotomy i j
    · exact False.elim (ordered l (mem_range.mp hj) eq)
    · exact equal
    · exact False.elim (ordered g (mem_range.mp hi) eq.symm)
  · dsimp [edge]
    rw [sum_add_distrib,telescopes a n aUp,telescopes m n mUp]

end Erdos142SupportPolygon
