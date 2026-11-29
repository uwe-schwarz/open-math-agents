import Erdos142GeneralPacking
import Erdos142BipartiteTransport

/-! Matching between two unrestricted interval caps by pairs chosen separately
on each progression in their union. -/
noncomputable section
namespace Erdos142DesignatedPairs
open Finset Erdos142General
open scoped Classical

/-- Every genuine progression in the union contains a pair of marked sites,
with the first site in X and the second in Y. -/
def Marks (k : ℕ) (X Y : Finset ℕ) (R : ℕ→ℕ→Prop) : Prop :=
  ∀a d, 0<d → (∀j<k,a+j*d∈X∪Y) → ∃i<k,∃j<k,
    a+i*d∈X ∧ a+j*d∈Y ∧ R (a+i*d) (a+j*d)

/-- The unmatched part is bounded by the capacity deficit of the opposite
cap. The marked pair in each progression may be chosen adversarially. -/
theorem matching {k N : ℕ} (X Y : Finset ℕ) (apart : Disjoint X Y)
    (xfit : X⊆range N) (yfit : Y⊆range N) (ycap : APFree k Y)
    (R : ℕ→ℕ→Prop) (hit : Marks k X Y R) :
    ∃C : Finset X, ∃f : C ↪ Y, X.card+Y.card≤r k N+C.card ∧
      ∀x:C,R x.val.val (f x).val := by
  let : DecidableEq Y := Classical.decEq _
  let allowed (x:X) := (univ : Finset Y).filter (fun y => R x.val y.val)
  have yr := le_r yfit ycap
  have hall (S : Finset X) : S.card≤(S.biUnion allowed).card+(r k N-Y.card) := by
    let T : Finset Y := univ \ S.biUnion allowed
    let P := S.map (Function.Embedding.subtype _)
    let Q := T.map (Function.Embedding.subtype _)
    have px : P⊆X := by
      rintro n hn
      obtain ⟨v,_,rfl⟩ := mem_map.mp hn
      exact v.property
    have qy : Q⊆Y := by
      rintro n hn
      obtain ⟨v,_,rfl⟩ := mem_map.mp hn
      exact v.property
    have sep := apart.mono px qy
    have safe : APFree k (P∪Q) := by
      intro a d seq
      by_contra step
      obtain ⟨i,hi,j,hj,xi,yj,edge⟩ := hit a d (by omega) (fun l hl => union_subset_union px qy (seq l hl))
      have hp : a+i*d∈P := (mem_union.mp (seq i hi)).resolve_right (fun q => disjoint_left.mp apart xi (qy q))
      have hq : a+j*d∈Q := (mem_union.mp (seq j hj)).resolve_left (fun p => disjoint_left.mp apart (px p) yj)
      obtain ⟨u,us,ue⟩ := mem_map.mp hp
      obtain ⟨v,vt,ve⟩ := mem_map.mp hq
      change u.val=a+i*d at ue
      change v.val=a+j*d at ve
      exact (mem_sdiff.mp vt).2 (mem_biUnion.mpr ⟨u,us,mem_filter.mpr ⟨mem_univ _,by simpa [ue,ve] using edge⟩⟩)
    have bound := le_r (union_subset (px.trans xfit) (qy.trans yfit)) safe
    rw [card_union_of_disjoint sep] at bound
    change (S.map _).card+(T.map _).card≤_ at bound
    simp only [card_map] at bound
    have total := card_sdiff_add_card_eq_card (subset_univ (S.biUnion allowed))
    change T.card+(S.biUnion allowed).card=(univ : Finset Y).card at total
    simp only [card_univ,Fintype.card_coe] at total
    omega
  obtain ⟨C,f,size,edge⟩ := Erdos142BipartiteTransport.hall_deficit allowed (r k N-Y.card) hall
  simp only [Fintype.card_coe] at size
  exact ⟨C,f,by omega,fun x => (mem_filter.mp (edge x)).2⟩

end Erdos142DesignatedPairs
