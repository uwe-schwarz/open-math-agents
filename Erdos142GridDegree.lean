import Erdos142DigitLines
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Monad

/-! Total degree required to isolate a point in a box of integer directions. -/

noncomputable section
namespace Erdos142GridDegree
open Finset MvPolynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {D H : ℕ}

private def weight (R : Type*) [CommRing R] (H j : ℕ) : R := (-1:R)^(H-j)*H.choose j

omit [Nontrivial R] in
private theorem moment {e H : ℕ} (h : e<H) :
    (∑ j : Fin (H+1), weight R H j.val * (j.val:R)^e)=0 := by
  have z := fwdDiff_iter_eq_sum_shift (1:R) (fun u : R => u^e) H 0
  rw [fwdDiff_iter_pow_eq_zero_of_lt h] at z
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => weight R H j * (j:R)^e)]
  simpa [weight,zsmul_eq_mul] using z.symm

omit [Nontrivial R] in
/-- A polynomial of total degree below the sum of the side lengths cannot be
nonzero only at the origin of the integer grid. This holds in every characteristic. -/
theorem grid_point (P : MvPolynomial (Fin D) R) (h : P.totalDegree < H*D)
    (h0 : eval 0 P ≠ 0) :
    ∃ v : Fin D → Fin (H+1), v≠0 ∧ eval (fun i => ((v i).val:R)) P ≠ 0 := by
  classical
  let w (v : Fin D → Fin (H+1)) := ∏ i, weight R H (v i).val
  have zero : (∑ v : Fin D → Fin (H+1), w v*eval (fun i => ((v i).val:R)) P)=0 := by
    simp only [eval_eq',mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro m hm
    obtain ⟨i,hi⟩ := exists_degree_lt P H (by simpa using h) hm
    calc
      _ = P.coeff m * ∑ v : Fin D → Fin (H+1), ∏ j, weight R H (v j).val * ((v j).val:R)^m j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        rw [prod_mul_distrib]
        dsimp only [w]
        ac_rfl
      _ = 0 := by
        rw [← Fintype.prod_sum (fun (j : Fin D) (u : Fin (H+1)) => weight R H u.val*(u.val:R)^m j), prod_eq_zero (mem_univ i) (moment hi), mul_zero]
  by_contra! hn
  rw [sum_eq_single (0 : Fin D → Fin (H+1))] at zero
  · have hw : IsUnit (w (0 : Fin D → Fin (H+1))) := by
      simpa [w,weight] using ((isUnit_one.neg : IsUnit (-1:R)).pow H).pow D
    apply h0
    exact hw.mul_right_eq_zero.mp (by simpa using zero)
  · intro v _ hv
    rw [hn v hv,mul_zero]
  · simp

omit [Nontrivial R] in
/-- Substituting affine polynomials does not increase total degree. -/
theorem degree_substitute {σ τ : Type*} (P : MvPolynomial σ R)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  classical
  have rep : P=∑ m∈P.support, monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [rep, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa [mul_comm] using Nat.mul_le_mul_left (m i) (hf i))

omit [Nontrivial R] in
/-- Through any point of polynomial support the directed integer box contains
a whole progression if the polynomial costs less degree than this box. -/
theorem support_progression [IsDomain R] (P : MvPolynomial (Fin D) R)
    (x s : Fin D → R) (J : ℕ) (hx : eval x P≠0) (hd : J*P.totalDegree < H*D) :
    ∃ v : Fin D → Fin (H+1), v≠0 ∧
      ∀ j≤J, eval (fun i => x i+(j:R)*s i*((v i).val:R)) P≠0 := by
  classical
  let f (j : ℕ) (i : Fin D) : MvPolynomial (Fin D) R := C (x i)+C ((j:R)*s i)*X i
  let path := ∏ j ∈ range J, bind₁ (f (j+1)) P
  have deg (j i) : (f j i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  have heval (y : Fin D → R) :
      eval y path = ∏ j ∈ range J, eval (fun i => x i + ((j+1:ℕ):R)*s i*y i) P := by
    simp only [path,map_prod]
    apply prod_congr rfl
    intro j _
    change aeval y (bind₁ _ _) = aeval _ _
    rw [aeval_bind₁]
    simp [f]
  have hp0 : eval 0 path≠0 := by
    rw [heval]
    apply prod_ne_zero_iff.mpr
    intro j _
    simpa using hx
  have hpdeg : path.totalDegree < H*D := by
    apply lt_of_le_of_lt (totalDegree_finsetProd _ _) (lt_of_le_of_lt _ hd)
    exact (sum_le_sum (g:=fun _ => P.totalDegree) fun j _ => degree_substitute P _ (deg (j+1))).trans (by simp)
  obtain ⟨v,hv,hn⟩ := grid_point path hpdeg hp0
  refine ⟨v,hv,?_⟩
  rw [heval] at hn
  intro j hj
  cases j with
  | zero => simpa using hx
  | succ j => exact (Finset.prod_ne_zero_iff.mp hn) j (mem_range.mpr (by omega))

open Erdos142DigitLines

/-- A progression starting at a prescribed point of support, read as
ordinary integers. A negative step gives the decreasing orientation. -/
theorem digit_progression {q D J H : ℕ} [Fact q.Prime]
    (P : MvPolynomial (Fin D) (ZMod q)) (x : Fin D → ZMod q) (hx : eval x P≠0)
    (hJ : 0<J) (room : 2*(J*H)<q) (hd : J*P.totalDegree < H*D) :
    ∃ d : ℤ, d≠0 ∧ ∀ j≤J, ∃ y : Fin D → ZMod q,
      eval y P≠0 ∧ (digit y:ℤ) = (digit x:ℤ)+(j:ℤ)*d := by
  classical
  let s (i : Fin D) : ℤ := if (x i).val+J*H<q then 1 else -1
  obtain ⟨u,hu,hits⟩ := support_progression P x (fun i => (s i : ZMod q)) J hx hd
  let v (i : Fin D) : ℤ := s i*(u i).val
  have nz : v≠0 := by
    intro eq
    apply hu
    funext i
    apply Fin.ext
    have h := congrFun eq i
    change s i*(u i).val=0 at h
    have hs : s i≠0 := by dsimp [s]; split <;> decide
    simpa using (mul_eq_zero.mp h).resolve_left hs
  have bounded (i) : |v i| ≤ (H:ℤ) := by
    have hu := (u i).isLt
    dsimp [v,s]
    split <;> simp <;> omega
  have hH : H<q := by
    have := Nat.mul_le_mul_right H hJ
    omega
  refine ⟨slope q v,nonzero_slope hH nz bounded,?_⟩
  intro j hj
  let y (i : Fin D) := x i+(j:ZMod q)*(s i:ZMod q)*((u i).val:ZMod q)
  refine ⟨y,hits j hj,?_⟩
  have coord (i : Fin D) : ((y i).val:ℤ) = ((x i).val:ℤ)+(j:ℤ)*v i := by
    have hxq := (x i).val_lt
    have hju : j*(u i).val ≤ J*H := Nat.mul_le_mul hj (by have := (u i).isLt; omega)
    have ht : (0:ℤ) ≤ (x i).val+(j:ℤ)*v i ∧ (x i).val+(j:ℤ)*v i < q := by
      dsimp [v,s]
      split <;> simp only [one_mul,neg_one_mul,mul_neg] <;> omega
    have cast : ((((x i).val:ℤ)+(j:ℤ)*v i:ℤ):ZMod q)=y i := by simp [v,y,mul_assoc]
    rw [←cast,ZMod.val_intCast, Int.emod_eq_of_lt ht.1 ht.2]
  simp only [digit,Behrend.map_apply,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Erdos142DigitLines.slope,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [coord]
  ring

end Erdos142GridDegree
