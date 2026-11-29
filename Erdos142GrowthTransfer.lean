import Erdos142Macroscopic

/-! Transfer of a small increment of the Roth number to shorter interval lengths. -/

open Finset

namespace Erdos142Partial

/-- Two progression-free sets of interval lengths u and v can be separated
by a gap of length max u v, which excludes all mixed progressions. -/
theorem roth_two_clusters (u v : ℕ) :
    rothNumberNat u + rothNumberNat v ≤ rothNumberNat (u + v + max u v) := by
  obtain ⟨A,hA,hcardA,hfreeA⟩ := rothNumberNat_spec u
  obtain ⟨B,hB,hcardB,hfreeB⟩ := rothNumberNat_spec v
  let gap := max u v
  let C := B.image (fun b => u+gap+b)
  have hgu : u ≤ gap := le_max_left _ _
  have hgv : v ≤ gap := le_max_right _ _
  have hlow {x} (hx : x ∈ A) : x < u := mem_range.mp (hA hx)
  have hhigh {x} (hx : x ∈ C) : u+gap ≤ x ∧ x < u+gap+v := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have hb' := mem_range.mp (hB hb)
    omega
  have hfreeC : ThreeAPFree (C : Set ℕ) := by
    intro x hx y hy z hz h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have := hfreeB hi hj hk (by omega)
    omega
  have hfree : ThreeAPFree ((A ∪ C : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz h
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
      rcases mem_union.mp hz with hz|hz
    all_goals first
      | exact hfreeA hx hy hz h
      | exact hfreeC hx hy hz h
      | first | have hx' := hlow hx | have hx' := hhigh hx
        first | have hy' := hlow hy | have hy' := hhigh hy
        first | have hz' := hlow hz | have hz' := hhigh hz
        omega
  apply ThreeAPFree.le_rothNumberNat (A ∪ C) hfree
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · have := hlow hx; omega
    · have := hhigh hx; dsimp [gap] at this; omega
  · have hd : Disjoint A C := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have := hlow hx; have := hhigh hy; omega
    have hc : C.card = B.card := card_image_of_injective _ (f := fun b => u+gap+b)
      (fun _ _ h => Nat.add_left_cancel h)
    rw [card_union_of_disjoint hd, hc, hcardA, hcardB]

/-- Bound the increase between Kx and Ky in terms of the increase between Ka and Kb.
The first and last increments cost at most one copy of the small interval each. -/
theorem roth_plateau_transfer (a b x y K n : ℕ) (ha : x+y=a) (hb : a+y=b)
    (hxy : x≤y) (hK : 2≤K) :
    rothNumberNat ((K*y)*n) ≤ rothNumberNat ((K*x)*n) +
      (K*y)*(rothNumberNat ((K*b)*n) - rothNumberNat ((K*a)*n)) + 2*rothNumberNat n := by
  let R (i : ℕ) := rothNumberNat (i*n)
  let D := R (K*b) - R (K*a)
  change R (K*y) ≤ R (K*x) + (K*y)*D + 2*rothNumberNat n
  have hKa : K*x + K*y = K*a := by rw [← ha, Nat.mul_add]
  have hKb : K*a + K*y = K*b := by rw [← hb, Nat.mul_add]
  have hend (i : ℕ) : R (i+1) ≤ R i + rothNumberNat n := by
    simpa only [R, Nat.add_mul, Nat.one_mul] using rothNumberNat_add_le (i*n) n
  have hstep (i : ℕ) (hil : K*x+1 ≤ i) (hir : i+2 ≤ K*y) : R (i+1) ≤ R i + D := by
    have hir' : i ≤ K*a := by omega
    have hcomp : i + (K*a-i) = K*a := by omega
    have hpart : R (K*a) ≤ R i + R (K*a-i) := by
      have hh := rothNumberNat_add_le (i*n) ((K*a-i)*n)
      rwa [← Nat.add_mul,hcomp] at hh
    have hlen : i+1 + (K*a-i) + (K*y-1) = K*b := by omega
    have hmax : max ((i+1)*n) ((K*a-i)*n) ≤ (K*y-1)*n :=
      max_le (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    have hfit : (i+1)*n + (K*a-i)*n + max ((i+1)*n) ((K*a-i)*n) ≤ (K*b)*n := by
      calc
        _ ≤ (i+1)*n + (K*a-i)*n + (K*y-1)*n := Nat.add_le_add_left hmax _
        _ = (K*b)*n := by rw [← Nat.add_mul, ← Nat.add_mul, hlen]
    have hpacked : R (i+1) + R (K*a-i) ≤ R (K*b) :=
      (roth_two_clusters ((i+1)*n) ((K*a-i)*n)).trans (rothNumberNat.monotone hfit)
    dsimp only [D]
    omega
  have htel (j : ℕ) (hj : K*x+1+j+1 ≤ K*y) :
      R (K*x+1+j) ≤ R (K*x+1) + j*D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hstep (K*x+1+j) (by omega) (by omega)
      have hprev := ih (by omega)
      rw [show K*x+1+(j+1)=(K*x+1+j)+1 by omega, Nat.succ_mul]
      omega
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · omega
  · have hlen := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hlen
    let j := K*y-K*x-2
    have hj : K*x+1+j+1 = K*y := by dsimp [j]; omega
    have h₁ := htel j hj.le
    have h₂ := hend (K*x+1+j)
    rw [hj] at h₂
    have h₃ := hend (K*x)
    have h₄ := Nat.mul_le_mul_right D (by dsimp [j]; omega : j ≤ K*y)
    omega

end Erdos142Partial
