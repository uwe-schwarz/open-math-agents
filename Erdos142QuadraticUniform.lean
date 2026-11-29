import Erdos142QuadraticSlices
import Erdos142PolynomialFiberMass
import Erdos142GeneralUpper
import Erdos142EightRadix

/-! Uniform relative Szemerédi bounds across all prime digit bases. -/

noncomputable section
namespace Erdos142QuadraticAtoms
open Finset MvPolynomial Erdos142General Erdos142DigitLines

variable {q D r : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q

private def equation (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) : MvPolynomial (Fin D) (ZMod q) :=
  let b := Pi.basisFun (ZMod q) (Fin D)
  diagPoly b B + ∑ i,C (L (b i))*X i - C c

private theorem degree_equation (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) : (equation B L c).totalDegree ≤ 2 := by
  apply (totalDegree_sub_C_le _ _).trans
  apply (totalDegree_add _ _).trans
  apply max_le (diagPoly_degree _ _)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide)

private theorem eval_equation (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) (x : V) :
    eval x (equation B L c)=B x x+L x-c := by
  let b := Pi.basisFun (ZMod q) (Fin D)
  have rep : (∑ i,x i • b i)=x := by simpa [b,Pi.basisFun_repr] using b.sum_repr x
  change eval x (diagPoly b B + (∑ i,C (L (b i))*X i) - C c) = _
  rw [map_sub,map_add,eval_diagPoly,rep,map_sum]
  simp only [map_mul,eval_C,eval_X]
  change B x x+(∑ i,L (b i)*x i)-c = _
  have lin := congrArg L rep
  simpa [map_sum,mul_comm] using congrArg (fun z => B x x+z-c) lin

/-- A nonempty quadratic fiber has positive mass uniformly in the dimension. -/
theorem atom_mass (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q) (hc : (atom B L c).Nonempty) :
    (q-1)*q^D ≤ (q^(2*r+1)-1)*(atom B L c).card := by
  classical
  obtain ⟨x,hx⟩ := hc
  have he (y : V) : (∀ i,eval y (equation (B i) (L i) (c i))=0) ↔ InAtom B L c y := by
    simp only [eval_equation,sub_eq_zero,InAtom]
  have hh := Erdos142PolynomialFiberMass.fiber_mass (fun i => equation (B i) (L i) (c i))
    (b:=2*r+1) (lt_of_le_of_lt (sum_le_sum (g:=fun _ => 2) (fun i _ => degree_equation (B i) (L i) (c i))) (by simp; omega))
    x ((he x).mpr (mem_filter.mp hx).2)
  have ee : univ.filter (fun y : V => ∀ i,eval y (equation (B i) (L i) (c i))=0) = atom B L c := by
    ext y
    simp only [atom,mem_filter,mem_univ,true_and,he]
  rwa [ee] at hh

/-- A subset of digit vectors meeting an integer cap has at most the ambient interval maximum. -/
theorem ambient_bound {k : ℕ} (S : Finset V) {A : Finset ℕ} (hf : APFree k A) :
    (S.filter (fun x => digit x∈A)).card ≤ Erdos142General.r k (q^D) := by
  let T := S.filter (fun x => digit x∈A)
  have inj : Function.Injective (@digit q D) := by
    intro u v h
    have e := Behrend.map_injOn (fun i => (u i).val_lt) (fun i => (v i).val_lt) h
    exact funext fun i => ZMod.val_injective _ (congrFun e i)
  have inc : T.image digit ⊆ A := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hx).2
  change T.card ≤ _
  rw [←card_image_of_injective T inj]
  apply le_r
  · intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Erdos142Eight.map_lt_pow fun i => (x i).val_lt)
  · exact fun a d hits => hf a d (fun j hj => inc (hits j hj))

/-- For fixed rank and length the relative density tends uniformly to zero
as the ambient integer interval grows. Both the digit base and dimension may vary. -/
theorem relative_szemeredi (r k : ℕ) (hk : 3≤k) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ (q D : ℕ) [Fact q.Prime], 4*(r+1)^2≤D → N≤q^D →
      ∀ (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
        (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
        (A : Finset ℕ), APFree k A →
        (((atom B L c).filter (fun x => digit x∈A)).card:ℝ) ≤ ε*((atom B L c).card:ℝ) := by
  let d := 4*(r+1)^2
  let M := ack (4*k+1) (k+⌈1/(ε/2)⌉₊)
  let Q := (2*d*M)^(3*(r+1))
  let C := (Q+1)^(2*r+1)
  have hM : 0<M := ack_pos _ _
  have hC : 0<(C:ℝ) := by dsimp [C]; positivity
  refine ⟨ack (4*k+1) (k+⌈1/(ε/C)⌉₊),?_⟩
  intro q D hprime hd hn B L c A hf
  by_cases big : Q≤q
  · have h := integer_atom_sliced_at_scale (d:=d) 1 B L c le_rfl hd (by simpa [Q] using big) hM (by decide) (by omega) hf
    simp only [one_mul,Nat.reduceAdd] at h
    have hr := density_lt_of_ack hk (show 0<ε/2 by positivity) (N:=M) le_rfl
    have hs : (M:ℝ)*(((atom B L c).filter (fun x => digit x∈A)).card:ℝ) ≤
        2*(Erdos142General.r k M:ℝ)*((atom B L c).card:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (by exact_mod_cast hM)
    nlinarith only [hs,mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) (atom B L c).card)]
  · by_cases ne : (atom B L c).Nonempty
    · have mass := atom_mass B L c ne
      have qq := (Fact.out : Nat.Prime q).two_le
      have scale : q^D ≤ C*(atom B L c).card := calc
        q^D ≤ (q-1)*q^D := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := mass
        _ ≤ C*(atom B L c).card := Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.pow_le_pow_left (by omega : q≤Q+1) _))
      have hr := density_lt_of_ack hk (div_pos hε hC) hn
      have amb := ambient_bound (atom B L c) hf
      have hdens : (((atom B L c).filter (fun x => digit x∈A)).card:ℝ) < ε/C*(q^D:ℕ) :=
        (show _≤(Erdos142General.r k (q^D):ℝ) by exact_mod_cast amb).trans_lt hr
      have hs : ((q^D:ℕ):ℝ) ≤ (C:ℝ)*((atom B L c).card:ℝ) := by exact_mod_cast scale
      calc
        _ ≤ _ := hdens.le
        _ ≤ ε/C*((C:ℝ)*((atom B L c).card:ℝ)) := mul_le_mul_of_nonneg_left hs (div_nonneg hε.le hC.le)
        _ = _ := by field_simp
    · simp [not_nonempty_iff_eq_empty.mp ne]

end Erdos142QuadraticAtoms
