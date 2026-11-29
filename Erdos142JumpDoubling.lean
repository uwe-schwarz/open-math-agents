import Erdos142GeneralPacking

/-!
A forbidden arithmetic progression on the boundary points of equal blocks
allows one extra ambient site in interval subadditivity.
-/

namespace Erdos142JumpDoubling

open Finset Erdos142General

theorem r_le_length {k : ℕ} (hk : 0 < k) (n : ℕ) : r k n ≤ n := by
  obtain ⟨S, h, _, size⟩ := r_spec hk n
  simpa [size] using card_le_card h

theorem blocks {k : ℕ} (hk : 0 < k) (n m : ℕ) : r k (m*n) ≤ m*r k n := by
  induction m with
  | zero =>
    simpa only [Nat.zero_mul] using r_le_length hk 0
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le k (m*n) n hk).trans (Nat.add_le_add_right ih _)

/-- A missing boundary point divides the cap into ordinary blocks on both sides. -/
theorem empty_pivot {k l t : ℕ} {A : Finset ℕ} (hA : A ⊆ range (l+1+t))
    (free : APFree k A) (hole : l ∉ A) : A.card ≤ r k l + r k t := by
  classical
  let S := A.filter (· < l)
  let T := (range t).filter (fun x => l+1+x ∈ A)
  have left : S.card ≤ r k l := le_r
    (fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
    (fun a d h => free a d (fun j hj => (mem_filter.mp (h j hj)).1))
  have right : T.card ≤ r k t := le_r (fun _ hx => (mem_filter.mp hx).1) (by
    intro a d h
    apply free (l+1+a) d
    exact fun j hj => by simpa [Nat.add_assoc] using (mem_filter.mp (h j hj)).2)
  have cover : A ⊆ S ∪ T.image (fun x => l+1+x) := by
    intro x hx
    by_cases h : x < l
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · have hn := mem_range.mp (hA hx)
      have ne : x ≠ l := fun he => hole (he ▸ hx)
      have he : l+1+(x-(l+1)) = x := by omega
      exact mem_union_right _ (mem_image.mpr
        ⟨x-(l+1),mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [he]⟩,he⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add left (card_image_le.trans right)))

/-- Any number of at least k−1 equal blocks collectively absorb one extra site. -/
theorem pivot {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hm : k ≤ m+1) :
    r k (m*n+1) ≤ m*r k n := by
  obtain ⟨A, fit, free, size⟩ := r_spec hk (m*n+1)
  obtain ⟨j, hj, hole⟩ : ∃ j < k, j*n ∉ A := by
    by_contra! hall
    have := free 0 n (fun j hj => by simpa using hall j hj)
    omega
  have h : j ≤ m := by omega
  have split : j*n+(m-j)*n=m*n := by
    rw [← Nat.add_mul, Nat.add_sub_of_le h]
  have fit' : A ⊆ range (j*n+1+(m-j)*n) := by
    simpa only [show j*n+1+(m-j)*n=m*n+1 by omega] using fit
  calc
    r k (m*n+1) = A.card := size.symm
    _ ≤ r k (j*n)+r k ((m-j)*n) := empty_pivot fit' free hole
    _ ≤ j*r k n+(m-j)*r k n := Nat.add_le_add (blocks hk n j) (blocks hk n (m-j))
    _ = m*r k n := by rw [← Nat.add_mul, Nat.add_sub_of_le h]

/-- A finite interval of rapid preceding growth forces a strict loss at doubling. -/
theorem previous_window {M u : ℕ} (hu : 0 < u) (hM : u < M) :
    r 3 (2*M) ≤ 2*r 3 (M-u)+r 3 (2*u-1) := by
  have cut := pivot (k:=3) (n:=M-u) (m:=2) (by decide) (by omega) (by decide)
  have split : 2*M = (2*(M-u)+1)+(2*u-1) := by omega
  rw [split]
  exact (r_add_le 3 _ _ (by decide)).trans (Nat.add_le_add_right cut _)

/-- Every jump of r₃ forces at least a unit loss at that doubling. -/
theorem jump {M : ℕ} (hM : 2 ≤ M) : r 3 (2*M) ≤ r 3 M + r 3 (M-1) := by
  have split := previous_window (u:=1) (M:=M) (by decide) (by omega)
  have small := r_le_length (k:=3) (by decide) 1
  have plain := blocks (k:=3) (by decide) M 2
  norm_num at split
  omega

theorem double_jump {M : ℕ} (hM : 3 ≤ M) (jump_two : r 3 (M-2)+2 ≤ r 3 M) :
    r 3 (2*M)+2 ≤ 2*r 3 M := by
  have split := previous_window (u:=2) (M:=M) (by decide) (by omega)
  have three := pivot (k:=3) (n:=1) (m:=2) (by decide) (by decide) (by decide)
  have one := r_le_length (k:=3) (by decide) 1
  norm_num at split three
  omega

end Erdos142JumpDoubling
