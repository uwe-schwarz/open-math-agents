import Erdos142NormTags
import Mathlib.Data.Fintype.BigOperators

/-! A small cyclic palette can encode affine coordinates in a much larger field. -/
noncomputable section
namespace Erdos142General.FieldPalette
open Finset NormTags

variable {p k : ℕ} {K : Type*} [Field K] [Fintype K]

/-- Cover the field by a specified number of translates from a single set. -/
theorem cover {I : Type*} [Fintype I] (C : Finset K)
    (enough : Fintype.card K*(Fintype.card K-C.card)^Fintype.card I <
      (Fintype.card K)^Fintype.card I) :
    ∃ h : I → K, ∀ x : K, ∃ i, x+h i∈C := by
  classical
  let gap (h : I → K) := univ.filter (fun x : K => ∀ i, x+h i∉C)
  let avoid (x : K) := univ.filter (fun t : K => x+t∉C)
  have avoid_count (x : K) : (avoid x).card=Fintype.card K-C.card := by
    have equ := Equiv.sum_comp (Equiv.addLeft x) (fun y : K => if y∉C then (1:ℕ) else 0)
    calc
      _ = ∑ t : K, if x+t∉C then 1 else 0 := card_filter ..
      _ = ∑ t : K, if t∉C then 1 else 0 := equ
      _ = Cᶜ.card := by rw [← card_filter]; congr 1; ext; simp
      _ = _ := card_compl _
  have per (x : K) : (univ.filter (fun h : I → K => ∀ i, x+h i∉C)).card=
      (Fintype.card K-C.card)^Fintype.card I := by
    have eq : univ.filter (fun h : I → K => ∀ i, x+h i∉C)=
        Fintype.piFinset (fun _ : I => avoid x) := by
      ext h
      simp [Fintype.mem_piFinset,avoid]
    rw [eq,Fintype.card_piFinset]
    simp [avoid_count]
  have mass : (∑ h : I → K, (gap h).card)=
      Fintype.card K*(Fintype.card K-C.card)^Fintype.card I := by
    calc
      _ = ∑ x : K, (univ.filter (fun h : I → K => ∀ i, x+h i∉C)).card := by
        simp only [gap,card_filter]; exact sum_comm
      _ = _ := by simp [per]
  by_contra! fail
  have one (h : I → K) : 1≤(gap h).card := by
    obtain ⟨x,hx⟩ := fail h
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  apply (not_le_of_gt enough)
  calc
    _ = ∑ _ : I → K, (1:ℕ) := by simp
    _ ≤ ∑ h : I → K, (gap h).card := sum_le_sum (fun h _ => one h)
    _ = _ := mass

/-- One tag from T identifies a translate containing the point. If its tags
are affine on a line, the palette forces them all to coincide, so the line
lies in one translate of the field cap and has zero direction. -/
theorem exists_encoder [Fact p.Prime] (T : Finset (ZMod p)) (C : Finset K)
    (palette : Folds.Free k T)
    (cap : ∀ u v : K, (∀ i<k, u+(i:K)*v∈C) → v=0)
    (enough : Fintype.card K*(Fintype.card K-C.card)^T.card < (Fintype.card K)^T.card) :
    ∃ g : K → ZMod p, Encoder k g := by
  classical
  obtain ⟨h,all⟩ := cover (I:=↥T) C (by simpa using enough)
  choose tag hit using all
  refine ⟨fun x => (tag x).val,?_⟩
  intro u v a s affine
  have zs := palette a s (fun i hi => (affine i hi) ▸ (tag (u+(i:K)*v)).property)
  by_cases positive : 0<k
  · have first := affine 0 positive
    simp at first
    apply cap (u+h (tag u)) v
    intro i hi
    have same : tag (u+(i:K)*v)=tag u := Subtype.ext (by simpa [zs,←first] using affine i hi)
    have mem := hit (u+(i:K)*v)
    rw [same] at mem
    convert mem using 1; ring
  · exact cap u v (fun i hi => by omega)

end Erdos142General.FieldPalette
