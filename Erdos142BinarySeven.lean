import Erdos142PolynomialGraph

/-! Binary base-seven digits exclude quartics on seven samples. -/
namespace Erdos142BinarySeven
open Finset Polynomial Erdos142FlexibleRadix

def bits : ℕ→Finset ℕ
  | 0 => {0}
  | n+1 => (bits n).image (fun x => 7*x) ∪ (bits n).image (fun x => 7*x+1)

private theorem divide {n v : ℕ} (h : v∈bits (n+1)) : v/7∈bits n ∧ v%7<2 := by
  rcases mem_union.mp h with hl|hr
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    simpa using hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    rwa [show (7*x+1)/7=x by omega,show (7*x+1)%7=1 by omega, and_iff_left (by decide : 1<2)]

theorem card_bits (n : ℕ) : (bits n).card=2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    have dis : Disjoint ((bits n).image (fun x => 7*x)) ((bits n).image (fun x => 7*x+1)) := by
      rw [disjoint_left]
      rintro a ha hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,e⟩ := mem_image.mp hb
      omega
    rw [bits,card_union_of_disjoint dis,
      card_image_of_injective _ (fun x y (h : 7*x=7*y) => by omega),
      card_image_of_injective _ (fun x y (h : 7*x+1=7*y+1) => by omega),ih,pow_succ]
    omega

theorem subset (n : ℕ) : bits n⊆range (7^n) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    intro a h
    obtain ⟨hi,_⟩ := divide h
    have ss := mem_range.mp (ih hi)
    rw [mem_range,pow_succ]
    omega

private theorem sum_quartic (p : (ZMod 7)[X]) (h : p.natDegree≤4) :
    (∑i:Fin 7, p.eval (i.val:ZMod 7))=0 := by
  let c := p.coeff
  have mon (l : ℕ) (hl : l<5) : (∑i:Fin 7, (i.val:ZMod 7)^l)=0 := by
    interval_cases l <;> decide
  simp only [eval_eq_sum_range' (n:=5) (by omega : p.natDegree<5)]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [←mul_sum,mon _ (mem_range.mp hi),mul_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem binary_const :
    ∀r : Fin 7→Fin 2, (∑j, (↑(r j).val:ZMod 7))=0 → ∀i, r i=r 0 := by decide

/-- The quartic input has an unconditional power saving on the whole sequence
of complete radix intervals. -/
theorem admissible (n : ℕ) : Admits 7 4 0 (bits n) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  induction n with
  | zero => exact admits_singleton _ _ _
  | succ n ih =>
    rintro z ⟨p,q,hp,hq,ev⟩ hit
    have q0 : q=0 := by simpa using hq
    simp only [q0,eval_zero,mul_zero,add_zero] at ev
    obtain ⟨f,df,fe⟩ := Erdos142PolynomialGraph.mod_of_real (k:=7) (D:=4) (P:=7)
      (by decide) (by decide) z ⟨p,hp,fun j hj => (ev j hj).symm⟩
    let r (i : Fin 7) : Fin 2 := ⟨z i.val%7,(divide (hit _ i.isLt)).2⟩
    have eq : (∑i, (↑(r i).val:ZMod 7))=0 := by
      simpa only [r,ZMod.natCast_mod,←fe _ (Fin.isLt _)] using sum_quartic f df
    have rems (j : ℕ) (hj : j<7) : z j%7=z 0%7 :=
      congrArg Fin.val (binary_const r eq ⟨j,hj⟩)
    let t (i : ℕ) := z i/7
    let d := z 0%7
    have expand (j : ℕ) (hj : j<7) : d+7*t j=z j := by
      change z 0%7+7*(z j/7)=z j
      rw [←rems j hj]
      exact Nat.mod_add_div _ _
    let f' := (p-C (d:ℝ))*C (1/7:ℝ)
    have df' : f'.natDegree≤4 := by
      apply natDegree_mul_le.trans
      simp only [natDegree_C,add_zero]
      exact (natDegree_sub_le _ _).trans (max_le hp (by simp))
    have tf : Fits 7 4 0 (fun j => (t j:ℝ)) := by
      refine ⟨f',0,df',by simp,?_⟩
      intro j hj
      simp only [f',eval_zero,mul_zero,add_zero,eval_mul,eval_sub,eval_C,←ev j hj]
      have e := congrArg (fun a : ℕ => (a:ℝ)) (expand j hj)
      push_cast at e
      linarith
    have flat := ih t tf (fun j hj => (divide (hit j hj)).1)
    change ∀j<7, t j=t 0 at flat
    change ∀j<7, z j=z 0
    intro j hj
    rw [←expand j hj,flat j hj,expand 0 (by decide)]

theorem exists_large (n : ℕ) : ∃A⊆range (7^n), Admits 7 4 0 A ∧ A.card=2^n :=
  ⟨bits n,subset n,admissible n,card_bits n⟩

end Erdos142BinarySeven
