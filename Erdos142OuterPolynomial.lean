import Erdos142PolarizedRadii
import Erdos142StackCounting
import Erdos142GeneralPacking

/-! The initial radix-two layer for excluding ordinary arithmetic progressions. -/

namespace Erdos142OuterPolynomial

open Finset Polynomial Erdos142PolarizedRadii Erdos142StackCounting Erdos142General

private theorem lift_midpoints {k n b a d : ℕ} (x : ℕ → Fin n → ℕ)
    (hx : ∀ j < k, x j ∈ Behrend.box n b)
    (hm : ∀ j < k, Behrend.map (2*b) (x j) = a+j*d)
    (j : ℕ) (hj : j+2 < k) (i : Fin n) :
    x j i + x (j+2) i = x (j+1) i+x (j+1) i := by
  have small (l m : ℕ) (hl : l<k) (hm' : m<k) (i : Fin n) :
      (x l+x m) i < 2*b := by
    have h₁ := Behrend.mem_box.mp (hx l hl) i
    have h₂ := Behrend.mem_box.mp (hx m hm') i
    change x l i+x m i < 2*b
    omega
  have he : Behrend.map (2*b) (x j+x (j+2)) =
      Behrend.map (2*b) (x (j+1)+x (j+1)) := by
    rw [map_add,map_add,hm j (by omega),hm (j+1) (by omega),hm (j+2) hj]
    ring
  exact congrFun (Behrend.map_injOn (small j (j+2) (by omega) hj)
    (small (j+1) (j+1) (by omega) (by omega)) he) i

theorem affine_digits {k n : ℕ} (x : ℕ → Fin n → ℕ)
    (h : ∀ j, j+2 < k → ∀ i, x j i+x (j+2) i=x (j+1) i+x (j+1) i)
    (j : ℕ) (hj : j<k) (i : Fin n) :
    (x j i : ℝ) = x 0 i + (j : ℝ)*((x 1 i : ℝ)-x 0 i) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|j
    · simp
    · simp
    · have hrec : (x j i : ℝ)+x (j+2) i = x (j+1) i+x (j+1) i := by
        exact_mod_cast h j hj i
      rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at hrec
      push_cast at hrec ⊢
      linarith

private theorem passes {k : ℕ} (hk : 5 ≤ k) (n b t K : ℕ) (S A : Finset ℕ)
    (hS : Admissible k 2 S)
    (data : ∀ a ∈ A, ∃ x∈Behrend.box n b, ∃ s∈S,
       Behrend.map (2*b) x=a ∧ (∑ i, (x i)^2)+K=t+s) : APFree k A := by
  classical
  intro a d h
  have wit (j : ℕ) : ∃ x : Fin n → ℕ, ∃ v : ℕ, j<k →
      x ∈ Behrend.box n b ∧ v∈S ∧ Behrend.map (2*b) x=a+j*d ∧
        (∑ i, (x i)^2)+K=t+v := by
    by_cases hj : j<k
    · obtain ⟨x,hx,v,hv,he,hf⟩ := data _ (h j hj)
      exact ⟨x,v,fun _ => ⟨hx,hv,he,hf⟩⟩
    · exact ⟨0,0,fun hh => (hj hh).elim⟩
  choose x v hv using wit
  have hx (j) (hj : j<k) := (hv j hj).1
  have hm (j) (hj : j<k) := (hv j hj).2.2.1
  have lin := affine_digits x (lift_midpoints x hx hm)
  let p (i : Fin n) : ℝ[X] := C (x 0 i : ℝ) + X * C ((x 1 i : ℝ)-x 0 i)
  have heval (j) (hj : j<k) (i) : (p i).eval (j:ℝ) = x j i := by
    simpa [p] using (lin j hj i).symm
  have hd (i) : (p i).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le).trans (by rw [natDegree_X,natDegree_C])
  have model : Model k 2 v := by
    refine ⟨(∑ i,(p i)^2)+C ((K:ℝ)-t),0,?_,by simp,?_⟩
    · apply (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact natDegree_pow_le.trans (by have := hd i; omega)
    · intro j hj
      have hshift : (∑ i, (x j i : ℝ)^2)+(K:ℝ) = t+v j := by
        exact_mod_cast (hv j hj).2.2.2
      simp only [eval_add,eval_finsetSum,eval_pow,eval_C,eval_zero,mul_zero,add_zero,
        heval j hj]
      linarith
  have periodic := hS v model (fun j hj => (hv j hj).2.1)
  have h20 := periodic 0 (by omega)
  have h42 := periodic 2 (by omega)
  have level (j : ℕ) (hj : j<k) (he : v j=v 0) :
      x j ∈ Behrend.sphere n b (∑ i,(x 0 i)^2) := by
    apply mem_filter.mpr
    refine ⟨hx j hj,?_⟩
    have hh := (hv j hj).2.2.2
    have hh' := (hv 0 (by omega)).2.2.2
    omega
  have mid : x 0+x 4=x 2+x 2 := by
    ext i
    change x 0 i+x 4 i=x 2 i+x 2 i
    have hh : (x 0 i : ℝ)+x 4 i=x 2 i+x 2 i := by
      rw [lin 4 (by omega) i,lin 2 (by omega) i]
      push_cast
      ring
    exact_mod_cast hh
  have same : x 0=x 2 := Behrend.threeAPFree_sphere
    (level 0 (by omega) rfl) (level 2 (by omega) h20) (level 4 (by omega) (h42.trans h20)) mid
  have h₀ := hm 0 (by omega)
  have h₂ := hm 2 (by omega)
  rw [same] at h₀
  omega

/-- An admissible set of quadratic radii produces a set containing no ordinary
nonconstant progression of length at least five. -/
theorem outer_step {k : ℕ} (hk : 5 ≤ k) :
    Step (APFree k) (Admissible k 2) 2 := by
  apply Erdos142PolynomialRadix.counting_step (by decide)
  · intro a d h
    have hh := h 1 (by omega)
    simp at hh
    omega
  · intro A T t hA hh a d ha
    apply hA (a+t) d
    intro j hj
    simpa [Nat.add_right_comm] using hh _ (ha j hj)
  · exact fun n b t K S A _ hS hdata => passes hk n b t K S A hS hdata

end Erdos142OuterPolynomial
