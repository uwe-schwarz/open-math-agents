import Erdos142PolynomialShell
import Erdos142PolynomialRadix

/-! The squared radius of a vector of ordinary polynomials with an
alternating polynomial component has the same form at twice the degree. -/

open Polynomial Finset Erdos142PolynomialShell

namespace Erdos142PolarizedRadii

/-- Finite samples of an ordinary component of degree at most D and an
alternating component of degree at most D−2. For the initial linear layer
we use ordinary progressions directly. -/
def Model (k D : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ P Q : ℝ[X], P.natDegree ≤ D ∧ Q.natDegree ≤ D-2 ∧
    ∀ j < k, (y j : ℝ) = P.eval (j : ℝ) + (-1:ℝ)^j * Q.eval (j : ℝ)

def PeriodicOn (k : ℕ) (y : ℕ → ℕ) : Prop := ∀ j, j+2 < k → y (j+2)=y j

def Admissible (k D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (y : ℕ → ℕ), Model k D y → (∀ j < k, y j∈S) → PeriodicOn k y

theorem admissible_singleton (k D s : ℕ) : Admissible k D {s} := by
  intro y _ h j hj
  have h₁ := h (j+2) hj
  have h₂ := h j (by omega)
  simpa using (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm

theorem crop_admissible {k D : ℕ} {S T : Finset ℕ} (t : ℕ) (hS : Admissible k D S)
    (hT : ∀ z∈T, z+t∈S) : Admissible k D T := by
  rintro y ⟨P,Q,hP,hQ,h⟩ hy
  have hm : Model k D (fun j => y j+t) := by
    refine ⟨P+C (t:ℝ),Q,(natDegree_add_le _ _).trans (max_le hP (by simp)),hQ,?_⟩
    intro j hj
    push_cast
    rw [h j hj,eval_add,eval_C]
    ring
  intro j hj
  have hp := hS _ hm (fun j hj => hT _ (hy j hj)) j hj
  dsimp at hp
  omega

theorem model_energy {ι : Type*} [Fintype ι] {k D : ℕ} (hD : 2 ≤ D)
    (x : ℕ → ι → ℕ) (P Q : ι → ℝ[X]) (hP : ∀ i, (P i).natDegree ≤ D)
    (hQ : ∀ i, (Q i).natDegree ≤ D-2)
    (hx : ∀ j < k, ∀ i, (x j i : ℝ)=trajectory P Q j i)
    (v : ℕ → ℕ) (t K : ℕ) (shift : ∀ j < k, (∑ i, (x j i)^2)+K=t+v j) :
    Model k (2*D) v := by
  let U := (∑ i, ((P i)^2 + (Q i)^2)) + C ((K : ℝ)-t)
  let V := ∑ i, C (2:ℝ) * (P i*Q i)
  have hu : U.natDegree ≤ 2*D := by
    apply (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hP i))
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((hQ i).trans (by omega)))
  have hv : V.natDegree ≤ 2*D-2 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le 2 _).trans
      (natDegree_mul_le.trans (by have := hP i; have := hQ i; omega))
  refine ⟨U,V,hu,hv,?_⟩
  intro j hj
  have hsign : ((-1:ℝ)^j)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have coord (i : ι) : (x j i : ℝ)^2 =
      (P i).eval (j : ℝ) ^ 2 + (Q i).eval (j : ℝ) ^ 2 +
        (-1:ℝ)^j * (2*((P i).eval (j : ℝ)*(Q i).eval (j : ℝ))) := by
    rw [hx j hj i]
    unfold trajectory
    linear_combination ((Q i).eval (j : ℝ))^2 * hsign
  have hreal : (∑ i, (x j i : ℝ)^2)+(K:ℝ)=t+v j := by exact_mod_cast shift j hj
  simp only [coord, sum_add_distrib, ← mul_sum] at hreal
  simp only [U,V,eval_add,eval_finsetSum,eval_C,eval_pow,eval_mul,sum_add_distrib,← mul_sum]
  linarith

end Erdos142PolarizedRadii
