import Erdos142NormTags
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! A global shift of arbitrary extension-field labels leaves few
nonaffine triples compatible with the norm tags. -/
noncomputable section
namespace Erdos142General.ShiftedNorm
open Finset Polynomial
open scoped Classical

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

private def poly (F : Type*) [Field F] [Algebra F K] [FiniteDimensional F K]
    (x : K) : F[X] := (Algebra.lmul F K (-x)).charpoly

private theorem at_point (x : K) (t : F) :
    (poly F x).eval t=Algebra.norm F (algebraMap F K t+x) := by
  rw [poly,LinearMap.eval_charpoly,Algebra.norm_apply,map_add,map_neg,
    (Algebra.lmul F K).commutes]
  simp

private theorem next (x : K) :
    (poly F x).coeff (Module.finrank F K-1)=Algebra.trace F K x := by
  let b := Module.Free.chooseBasis F K
  have tr := Matrix.trace_eq_neg_charpoly_coeff
    (LinearMap.toMatrix b b (Algebra.lmul F K (-x)))
  rw [←Module.finrank_eq_card_chooseBasisIndex,←LinearMap.trace_eq_matrix_trace,
    ←Algebra.trace_apply,map_neg] at tr
  exact neg_inj.mp tr.symm

/-- On every line parallel to the second difference, at most m-1 shifts can
make the triple affine after taking norms, for an extension of degree m. -/
theorem line_count [Fintype F] (degree_unit : (Module.finrank F K : F)≠0)
    (a b c z u : K) (curvature : a+c-b-b=u) (nu : u≠0) :
    (univ.filter (fun t : F =>
      Algebra.norm F (z+algebraMap F K t*u+a) +
      Algebra.norm F (z+algebraMap F K t*u+c) =
      Algebra.norm F (z+algebraMap F K t*u+b) +
      Algebra.norm F (z+algebraMap F K t*u+b))).card ≤ Module.finrank F K-1 := by
  classical
  let m := Module.finrank F K
  have hm : m≠0 := fun eq => degree_unit (by change (m:F)=0; rw [eq]; simp)
  let v (x : K) := (z+x)/u
  let P := (poly F (v a)-poly F (v b)) + (poly F (v c)-poly F (v b))
  have mon (x : K) : IsMonicOfDegree (poly F x) m :=
    ⟨LinearMap.charpoly_natDegree _, LinearMap.charpoly_monic _⟩
  have bound (x : K) : (poly F (v x)-poly F (v b)).natDegree < m :=
    IsMonicOfDegree.natDegree_sub_lt hm (mon _) (mon _)
  have deg : P.natDegree ≤ m-1 := by
    exact (natDegree_add_le ..).trans (max_le (by have := bound a; omega)
      (by have := bound c; omega))
  have eval1 : v a-v b+(v c-v b)=1 := by
    dsimp [v]
    field_simp
    linear_combination curvature
  have evaltr := congrArg (Algebra.trace F K) eval1
  have trone : Algebra.trace F K 1=(m:F) := by
    simpa [m] using Algebra.trace_algebraMap (R:=F) (S:=K) (1:F)
  have nz : P ≠ 0 := by
    intro eq
    have coeff := congrArg (fun Q : F[X] => Q.coeff (m-1)) eq
    simp only [P,coeff_add,coeff_sub,m,next,coeff_zero] at coeff
    simp only [map_add,map_sub,trone] at evaltr
    exact degree_unit (evaltr.symm.trans coeff)
  have val (t : F) (x : K) : Algebra.norm F (z+algebraMap F K t*u+x)=
      Algebra.norm F u*(poly F (v x)).eval t := by
    rw [at_point,←map_mul]
    congr 1
    dsimp [v]
    field_simp
    ring
  refine (card_le_degree_of_subset_roots (p:=P) ?_).trans deg
  intro t ht
  apply (mem_roots nz).mpr
  have hit := (mem_filter.mp ht).2
  rw [val t a,val t b,val t c] at hit
  change P.eval t=0
  simp only [P,eval_add,eval_sub]
  apply mul_left_cancel₀ (Algebra.norm_ne_zero_iff.mpr nu)
  linear_combination hit

/-- Compatibility of one triple after a global translation of the labels. -/
def passes (F : Type*) [Field F] [Algebra F K] (a b c z : K) : Prop :=
  Algebra.norm F (z+a)+Algebra.norm F (z+c) =
    Algebra.norm F (z+b)+Algebra.norm F (z+b)

/-- A fixed nonaffine triple survives in at most the fraction (m-1)/|F|
of all translations of the entire palette. -/
theorem global_count [Fintype F] [Fintype K] (degree_unit : (Module.finrank F K : F)≠0)
    (a b c : K) (ne : a+c-b-b≠0) :
    Fintype.card F*(univ.filter (passes F a b c)).card ≤
      Fintype.card K*(Module.finrank F K-1) := by
  classical
  let u := a+c-b-b
  let weight (z : K) := if passes F a b c z then 1 else (0:ℕ)
  have bound (z : K) : (∑ t : F, weight (z+algebraMap F K t*u)) ≤ Module.finrank F K-1 := by
    have bound := line_count degree_unit a b c z u rfl ne
    rw [card_filter] at bound
    apply le_trans _ bound
    apply sum_le_sum
    intro t _
    by_cases test : passes F a b c (z+algebraMap F K t*u)
    · dsimp [passes] at test
      simp [weight,passes,test]
    · dsimp [passes] at test
      simp [weight,passes,test]
  have shift (t : F) : (∑ z : K, weight (z+algebraMap F K t*u))=∑ z : K, weight z :=
    Equiv.sum_comp (Equiv.addRight _) weight
  calc
    _ = ∑ t : F, ∑ z : K, weight (z+algebraMap F K t*u) := by
      simp only [shift,sum_const,card_univ,nsmul_eq_mul,card_filter,weight,Nat.cast_id]
    _ = ∑ z : K, ∑ t : F, weight (z+algebraMap F K t*u) := sum_comm
    _ ≤ ∑ _ : K, (Module.finrank F K-1) := sum_le_sum (fun z _ => bound z)
    _ = _ := by simp

/-- One common global translation works for a whole finite family.
Rows of a longer progression may each use their own nonaffine consecutive triple. -/
theorem choose_shift [Fintype F] [Fintype K] (degree_unit : (Module.finrank F K : F)≠0)
    {ι : Type*} (E : Finset ι) (a b c : ι → K) (ne : ∀ i∈E, a i+c i-b i-b i≠0) :
    ∃ z : K, Fintype.card F*(E.filter (fun i => passes F (a i) (b i) (c i) z)).card ≤
      E.card*(Module.finrank F K-1) := by
  classical
  have total : (∑ z : K, Fintype.card F*(E.filter
      (fun i => passes F (a i) (b i) (c i) z)).card) ≤
      Fintype.card K*(E.card*(Module.finrank F K-1)) := by
    calc
      _ = ∑ i∈E, Fintype.card F*(univ.filter (passes F (a i) (b i) (c i))).card := by
        simp only [card_filter,mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _∈E, Fintype.card K*(Module.finrank F K-1) :=
        sum_le_sum (fun i hi => global_count degree_unit _ _ _ (ne i hi))
      _ = _ := by simp [mul_left_comm]
  by_contra! all
  have strict := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun z _ => all z)
  exact (not_lt_of_ge total) (by simpa using strict)

end Erdos142General.ShiftedNorm
