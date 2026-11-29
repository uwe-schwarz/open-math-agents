import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Degree discrepancies give explicit Hall deficiency for a finite weighted
relation. On two copies of one type the supported matching extends to a
permutation. -/
noncomputable section
namespace Erdos142BipartiteTransport
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Add virtual right vertices to absorb the Hall deficiency. -/
theorem hall_deficit (allowed : X→Finset Y) (m : ℕ)
    (hall : ∀ U : Finset X,U.card≤(U.biUnion allowed).card+m) :
    ∃ C : Finset X, ∃ f : C ↪ Y, Fintype.card X≤C.card+m ∧ ∀x:C, f x∈allowed x := by
  let aug (x : X) := (allowed x).disjSum (univ : Finset (Fin m))
  have hc (U : Finset X) : U.card≤(U.biUnion aug).card := by
    by_cases e : U.Nonempty
    · have eq : U.biUnion aug=(U.biUnion allowed).disjSum (univ : Finset (Fin m)) := by
        ext (y|i)
        · simp [aug]
        · simpa [aug,Finset.Nonempty] using e
      simpa only [eq,card_disjSum,card_univ,Fintype.card_fin] using hall U
    · simp [not_nonempty_iff_eq_empty.mp e]
  obtain ⟨f,inj,allow⟩ := (all_card_le_biUnion_card_iff_existsInjective' aug).mp hc
  let C := univ.filter (fun x=>∃y:Y,f x=Sum.inl y)
  have good (x:C) : ∃y:Y,f x=Sum.inl y := (mem_filter.mp x.property).2
  let matchF (x:C) := (good x).choose
  have eq (x:C) : f x=Sum.inl (matchF x) := (good x).choose_spec
  have fi : Function.Injective matchF := by
    intro x y same
    apply Subtype.ext
    apply inj
    rw [eq x,eq y,same]
  let B := univ \ C
  have bad (x : B) : ∃j:Fin m,f x=Sum.inr j := by
    cases hx : f x with
    | inl y => exact False.elim ((mem_sdiff.mp x.property).2 (mem_filter.mpr ⟨mem_univ _,y,hx⟩))
    | inr j => exact ⟨j,rfl⟩
  have bi : Function.Injective (fun x:B=>(bad x).choose) := by
    intro x y same
    apply Subtype.ext
    apply inj
    rw [(bad x).choose_spec,(bad y).choose_spec]
    exact congrArg Sum.inr same
  have bc : B.card≤m := by simpa using Fintype.card_le_of_injective _ bi
  have sum : B.card+C.card=Fintype.card X := by
    simpa [B] using card_sdiff_add_card_eq_card (subset_univ C)
  refine ⟨C,⟨matchF,fi⟩,by omega,fun x=>?_⟩
  have h := allow x.val
  rw [eq x] at h
  exact inl_mem_disjSum.mp h

/-- Matching leaves at most m inputs unused if the total absolute variation
of both weighted degree sequences from D is at most mD. -/
theorem matching (w : X→Y→ℝ) (nonneg : ∀x y,0≤w x y) {D : ℝ} (dp : 0<D) {m : ℕ}
    (budget : (∑x,|(∑y,w x y)-D|)+(∑y,|(∑x,w x y)-D|) ≤ (m:ℝ)*D) :
    ∃ C : Finset X, ∃ f : C ↪ Y, Fintype.card X≤C.card+m ∧ ∀x:C, 0<w x (f x) := by
  let edges (x:X) := univ.filter (fun y=>0<w x y)
  have hall (U : Finset X) : U.card≤(U.biUnion edges).card+m := by
    let N := U.biUnion edges
    have flow : ∑x∈U,∑y,w x y ≤ ∑y∈N,∑x,w x y := by
      rw [sum_comm]
      calc
        _ = ∑y∈N,∑x∈U,w x y := by
          symm
          apply sum_subset (subset_univ N)
          intro y _ miss
          apply sum_eq_zero
          intro x hx
          apply le_antisymm _ (nonneg x y)
          apply le_of_not_gt
          exact fun pos=>miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,pos⟩⟩)
        _ ≤ _ := sum_le_sum (fun y _=>sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>nonneg x y))
    have lhs := sum_le_sum (s:=U) (fun x _=>neg_le_abs ((∑y,w x y)-D))
    have rhs := sum_le_sum (s:=N) (fun y _=>le_abs_self ((∑x,w x y)-D))
    have lfull := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _=>abs_nonneg ((∑y,w x y)-D))
    have rfull := sum_le_sum_of_subset_of_nonneg (subset_univ N) (fun y _ _=>abs_nonneg ((∑x,w x y)-D))
    simp only [neg_sub,sum_sub_distrib,sum_const,nsmul_eq_mul] at lhs rhs
    have bound : (U.card:ℝ)*D ≤ ((N.card:ℝ)+m)*D := by linarith
    have cmp := (mul_le_mul_iff_left₀ dp).mp bound
    exact_mod_cast cmp
  obtain ⟨C,f,c,hit⟩ := hall_deficit edges m hall
  exact ⟨C,f,c,fun x=>(mem_filter.mp (hit x)).2⟩

/-- The total squared degree error suffices by Cauchy--Schwarz on the
disjoint union of both sides. -/
theorem matching_sq (w : X→Y→ℝ) (nonneg : ∀x y,0≤w x y) {D : ℝ} (dp : 0<D) {m : ℕ}
    (budget : ((Fintype.card X:ℝ)+Fintype.card Y)*
      ((∑x,((∑y,w x y)-D)^2)+(∑y,((∑x,w x y)-D)^2)) ≤ ((m:ℝ)*D)^2) :
    ∃ C : Finset X, ∃ f : C ↪ Y, Fintype.card X≤C.card+m ∧ ∀x:C, 0<w x (f x) := by
  apply matching w nonneg dp
  let err : X ⊕ Y → ℝ := Sum.elim (fun x=>|(∑y,w x y)-D|) (fun y=>|(∑x,w x y)-D|)
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=err)
  simp [err,Fintype.sum_sum_type] at cs
  have pos : 0≤(m:ℝ)*D := mul_nonneg (Nat.cast_nonneg _) dp.le
  nlinarith only [cs,budget,pos,sq_nonneg ((m:ℝ)*D-((∑x,|(∑y,w x y)-D|)+(∑y,|(∑x,w x y)-D|)))]

/-- On equal sides, complete the partial injection to a permutation. -/
theorem permutation_of_matching (w : X→X→ℝ) (C : Finset X) (f : C ↪ X) {m : ℕ}
    (size : Fintype.card X≤C.card+m) (hit : ∀x:C,0<w x (f x)) :
    ∃σ : Equiv.Perm X, (univ.filter (fun x=>¬0<w x (σ x))).card≤m := by
  let e := Equiv.ofInjective f f.injective
  let σ : Equiv.Perm X := Equiv.extendSubtype e
  have good (x:X) (hx:x∈C) : 0<w x (σ x) := by
    rw [show σ x=(e ⟨x,hx⟩).val from Equiv.extendSubtype_apply_of_mem e x hx]
    exact hit ⟨x,hx⟩
  have sub : univ.filter (fun x=>¬0<w x (σ x)) ⊆ univ \ C := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun cx=>(mem_filter.mp hx).2 (good x cx)⟩
  have cmp := card_le_card sub
  have eq := card_sdiff_add_card_eq_card (subset_univ C)
  simp only [card_univ] at eq
  exact ⟨σ,by omega⟩

theorem permutation_sq (w : X→X→ℝ) (nonneg : ∀x y,0≤w x y) {D : ℝ} (dp : 0<D) {m : ℕ}
    (budget : (2*Fintype.card X:ℝ)*
      ((∑x,((∑y,w x y)-D)^2)+(∑y,((∑x,w x y)-D)^2)) ≤ ((m:ℝ)*D)^2) :
    ∃σ : Equiv.Perm X, (univ.filter (fun x=>¬0<w x (σ x))).card≤m := by
  obtain ⟨C,f,size,good⟩ := matching_sq w nonneg dp (by simpa [two_mul] using budget)
  exact permutation_of_matching w C f size good

end Erdos142BipartiteTransport
