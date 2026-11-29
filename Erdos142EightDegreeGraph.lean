import Erdos142PolynomialGraph

/-! A degree-eight modular parabola packing at sixteen samples. -/
noncomputable section
namespace Erdos142EightDegreeGraph
open Polynomial Finset Erdos142FlexibleRadix

private def H (F : Type*) [Field F] : F[X] :=
  X^8-340*X^6+31926*X^4-862580*X^2

private def R (F : Type*) [Field F] : F[X] :=
  4334558*X^8+665345320*X^6-142121564204*X^4+4940831601000*X^2-4108830350625

private def center (F : Type*) [Field F] : F[X] := 2*X-15

private theorem hdegree (F : Type*) [Field F] [NeZero (2:F)] :
    ((H F).comp (center F)).natDegree=8 := by
  rw [natDegree_comp]
  have a : (H F).natDegree=8 := by unfold H; compute_degree!
  have b : (center F).natDegree=1 := by
    unfold center
    compute_degree!
    exact NeZero.ne _
  rw [a,b,mul_one]

private theorem rdegree (F : Type*) [Field F] :
    ((R F).comp (center F)).natDegree≤8 := by
  rw [natDegree_comp]
  have a : (R F).natDegree≤8 := by unfold R; compute_degree!
  have b : (center F).natDegree≤1 := by unfold center; compute_degree!
  exact (Nat.mul_le_mul a b).trans (by decide)

/-- The parameter restrictions on the exceptional shape are the single
convex relation 5x+y=6z and a short input alphabet. -/
theorem sixteen {P k : ℕ} [Fact P.Prime] (hp : 10^7<P) (hk : 16≤k) {U : Finset ℕ}
    (sub : U⊆range (P/64)) (low : Admits 16 4 0 U)
    (free : ∀x∈U, ∀y∈U, ∀z∈U, 5*x+y=6*z → x=z) :
    ∃A : Finset ℕ, A⊆range ((256*P)^2) ∧ Admits k 8 0 A ∧ A.card=U.card := by
  have nz (x : ℕ) (hx : 0<x) (h : x≤10^7) : (x:ZMod P)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hx (by omega)
  let _ : NeZero (2:ZMod P) := ⟨nz 2 (by decide) (by decide)⟩
  let h := (H (ZMod P)).comp (center _)
  let r := (R (ZMod P)).comp (center _)
  apply Erdos142PolynomialGraph.pack (D:=8) (by decide) hk (by omega) h r (hdegree _) (rdegree _)
  · intro i
    fin_cases i <;> simp only [h,r,H,R,center,eval_comp,eval_pow,eval_mul,eval_add,eval_sub,
      eval_ofNat,eval_X,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] <;> norm_num
  · intro x hx
    have e := mem_range.mp (sub hx)
    norm_num
    omega
  · exact low
  · intro a b ha hit
    obtain ⟨x,xU,hx⟩ := hit 10
    obtain ⟨y,yU,hy⟩ := hit 11
    obtain ⟨z,zU,hz⟩ := hit 9
    have val3 : h.eval (9:ZMod P) = -5418513 := by simp [h,H,center]; ring
    have val5 : h.eval (10:ZMod P) = -6532625 := by simp [h,H,center]; ring
    have val7 : h.eval (11:ZMod P) = 152047 := by simp [h,H,center]; ring
    change (x:ZMod P)=a*h.eval 10+b at hx
    change (y:ZMod P)=a*h.eval 11+b at hy
    change (z:ZMod P)=a*h.eval 9+b at hz
    rw [val5] at hx
    rw [val7] at hy
    rw [val3] at hz
    have sx := mem_range.mp (sub xU)
    have sy := mem_range.mp (sub yU)
    have sz := mem_range.mp (sub zU)
    have ee : ((5*x+y:ℕ):ZMod P)=((6*z:ℕ):ZMod P) := by
      push_cast
      linear_combination 5*hx+hy-6*hz
    have natural : 5*x+y=6*z := by
      simpa only [ZMod.val_natCast_of_lt (by omega : 5*x+y<P),
        ZMod.val_natCast_of_lt (by omega : 6*z<P)] using congrArg ZMod.val ee
    have eq := free x xU y yU z zU natural
    rw [eq] at hx
    have impossible : (1114112:ZMod P)*a=0 := by linear_combination hx-hz
    exact ha ((mul_eq_zero.mp impossible).resolve_left (nz 1114112 (by decide) (by decide)))

end Erdos142EightDegreeGraph
