import Erdos142GridDegree
import Mathlib.FieldTheory.Finite.Basic

/-! Progressions through a specified solution of polynomial digit equations. -/

noncomputable section
namespace Erdos142PolynomialStars
open Finset MvPolynomial Erdos142DigitLines

variable {q D r H J : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q

/-- The common zero set is the support of one polynomial of bounded total degree. -/
theorem support_mask (P : Fin r → MvPolynomial (Fin D) (ZMod q)) :
    ∃ f : MvPolynomial (Fin D) (ZMod q), f.totalDegree ≤ (q-1)*∑ i,(P i).totalDegree ∧
      ∀ x : V, eval x f ≠ 0 ↔ ∀ i, eval x (P i)=0 := by
  classical
  let f := ∏ i, (1-(P i)^(q-1))
  refine ⟨f,?_,?_⟩
  · apply (totalDegree_finsetProd _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_one,Nat.zero_max]
    exact totalDegree_pow _ _
  · intro x
    simp only [f,map_prod,map_sub,map_one,map_pow,prod_ne_zero_iff,mem_univ,true_implies]
    constructor
    · intro h i
      by_contra hn
      exact h i (by rw [ZMod.pow_card_sub_one_eq_one hn,sub_self])
    · intro h i
      have hq := (Fact.out : Nat.Prime q).two_le
      simp [h i,zero_pow (by omega : q-1≠0)]

/-- Every root starts a signed, nonconstant ordinary integer progression of
roots. The dimension requirement uses the sum of the polynomial degrees. -/
theorem through_root (P : Fin r → MvPolynomial (Fin D) (ZMod q)) (x : V)
    (hx : ∀ i, eval x (P i)=0) (hJ : 0<J) (room : 2*(J*H)<q)
    (hd : J*((q-1)*∑ i,(P i).totalDegree)<H*D) :
    ∃ d : ℤ, d≠0 ∧ ∀ j≤J, ∃ y : V, (∀ i,eval y (P i)=0) ∧
      (digit y:ℤ)=(digit x:ℤ)+(j:ℤ)*d := by
  obtain ⟨f,deg,supp⟩ := support_mask P
  obtain ⟨d,hn,points⟩ := Erdos142GridDegree.digit_progression f x ((supp x).mpr hx)
    hJ room ((Nat.mul_le_mul_left _ deg).trans_lt hd)
  refine ⟨d,hn,?_⟩
  intro j hj
  obtain ⟨y,hy,he⟩ := points j hj
  exact ⟨y,(supp y).mp hy,he⟩

end Erdos142PolynomialStars
