import Erdos142FieldPalette

/-! # Scalar encoders on a near-critical partial field image

A union of m translates of a largest cap, using one color per translate from
a scalar cap, has independence ratio as close to m as the collision estimate
permits. -/
noncomputable section
namespace Erdos142General.CriticalFieldPalette
open Finset
open scoped Classical

private def shift {K : Type*} [AddCommGroup K] [Fintype K] (C : Finset K) (h : K) : Finset K :=
  univ.filter fun x => x+h∈C

private theorem shift_card {K : Type*} [AddCommGroup K] [Fintype K] (C : Finset K) (h : K) :
    (shift C h).card=C.card := by
  calc
    _ = ∑x : K, if x+h∈C then 1 else 0 := card_filter ..
    _ = ∑x : K, if x∈C then 1 else 0 := Equiv.sum_comp (Equiv.addRight h) (fun y : K=>if y∈C then (1:ℕ) else 0)
    _ = C.card := by simp

private theorem low_overlap {K : Type*} [AddCommGroup K] [Fintype K] (C U : Finset K) :
    ∃h : K,Fintype.card K*(U∩shift C h).card≤U.card*C.card := by
  have mass (x : K) : (univ.filter fun h : K=>x+h∈C).card=C.card := by
    calc
      _ = ∑h : K, if x+h∈C then 1 else 0 := card_filter ..
      _ = ∑h : K, if h∈C then 1 else 0 := Equiv.sum_comp (Equiv.addLeft x) (fun y : K=>if y∈C then (1:ℕ) else 0)
      _ = C.card := by simp
  have sizes (h : K) : (U∩shift C h).card=(U.filter fun x=>x+h∈C).card := by
    congr 1
    ext x; simp [shift]
  have total : (∑h : K,(U∩shift C h).card)=U.card*C.card := by
    simp_rw [sizes,card_filter]
    rw [sum_comm]
    simp [mass]
  obtain ⟨h,_,least⟩ := (univ : Finset K).exists_min_image (fun h=>(U∩shift C h).card) univ_nonempty
  refine ⟨h,?_⟩
  calc
    _ = ∑_h : K,(U∩shift C h).card := by simp
    _ ≤ ∑j : K,(U∩shift C j).card := sum_le_sum least
    _ = _ := total

private theorem choose_shifts {K I : Type*} [AddCommGroup K] [Fintype K] (C : Finset K)
    (T : Finset I) : ∃h : I→K,
      let U := T.biUnion (fun i=>shift C (h i))
      Fintype.card K*T.card*C.card ≤ Fintype.card K*U.card+(T.card.choose 2)*C.card^2 := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert a T out ih =>
    obtain ⟨h,old⟩ := ih
    let U := T.biUnion fun i=>shift C (h i)
    have size : U.card≤T.card*C.card := card_biUnion_le.trans_eq (by simp [shift_card])
    obtain ⟨t,low⟩ := low_overlap C U
    let h' := Function.update h a t
    have e : (insert a T).biUnion (fun i=>shift C (h' i))=shift C t∪U := by
      rw [biUnion_insert]
      apply congrArg₂ (fun x y : Finset K=>x ∪ y)
      · simp [h']
      · apply biUnion_congr rfl
        intro i hi
        simp [h',ne_of_mem_of_not_mem hi out]
    refine ⟨h',?_⟩
    dsimp only
    rw [e,card_insert_of_notMem out,Nat.choose_succ_succ,Nat.choose_one_right]
    change Fintype.card K*T.card*C.card≤Fintype.card K*U.card+(T.card.choose 2)*C.card^2 at old
    have newSize := card_union_add_card_inter U (shift C t)
    rw [shift_card,union_comm] at newSize
    have eq := congrArg (Fintype.card K * ·) newSize
    have cap := Nat.mul_le_mul_right C.card size
    nlinarith only [old,low,cap,eq]

/-- All field lines in the partial image whose scalar labels are affine have
zero direction. -/
def PartialEncoder {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (k : ℕ) (U : Finset K) (g : K→ZMod p) : Prop :=
  ∀u v : K, ∀a s : ZMod p, (∀i<k,u+(i:K)*v∈U) →
    (∀i<k,g (u+(i:K)*v)=a+(i:ZMod p)*s) → v=0

/-- The loss from m times the size of a maximal cap is at most a pair-overlap
term. The inequality holds without any asymptotic or dimension assumptions. -/
theorem exists_partial {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    (T : Finset (ZMod p))
    (palette : Folds.Free k T) (C : Finset K)
    (cap : ∀u v : K,(∀i<k,u+(i:K)*v∈C) → v=0) :
    ∃ U : Finset K, ∃g : K→ZMod p, PartialEncoder k U g ∧
      (∀x∈U,g x∈T) ∧
      Fintype.card K*T.card*C.card≤Fintype.card K*U.card+(T.card.choose 2)*C.card^2 := by
  classical
  obtain ⟨h,sz⟩ := choose_shifts C T
  let U := T.biUnion fun j=>shift C (h j)
  have witness (x : K) (hx : x∈U) : ∃j∈T,x+h j∈C := by
    obtain ⟨j,hj,inside⟩ := mem_biUnion.mp hx
    exact ⟨j,hj,(mem_filter.mp inside).2⟩
  let g (x : K) := if hx : x∈U then (witness x hx).choose else 0
  have covers (x : K) (hx : x∈U) : g x∈T ∧ x+h (g x)∈C := by
    simpa [g,hx] using (witness x hx).choose_spec
  refine ⟨U,g,?_,fun x hx=>(covers x hx).1,sz⟩
  intro u v a s inside eq
  have step := palette a s (fun i hi => eq i hi ▸ (covers _ (inside i hi)).1)
  apply cap (u+h a) v
  intro i hi
  have mem := (covers _ (inside i hi)).2
  rw [eq i hi,step,mul_zero,add_zero] at mem
  convert mem using 1; ring

end Erdos142General.CriticalFieldPalette
