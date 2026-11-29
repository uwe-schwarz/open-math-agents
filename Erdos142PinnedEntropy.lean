module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The exact weighted trace decomposition for finite families and its
lower bound from compatible sets outside a prescribed trace. -/
@[expose] public section

namespace Erdos142PinnedEntropy
open Finset
variable {ι : Type*} [DecidableEq ι]

def weight (H : Finset (Finset ι)) (w : ℝ) : ℝ := ∑ B ∈ H, w ^ B.card

def residual (H : Finset (Finset ι)) (T S : Finset ι) : Finset (Finset ι) :=
  (H.filter (fun B => B ∩ T = S)).image (fun B => B \ T)

/-- Partitioning a family by its exact trace on T preserves the weighted count. -/
theorem trace_weight (H : Finset (Finset ι)) (T : Finset ι) (w : ℝ) :
    weight H w = ∑ S ∈ T.powerset, w ^ S.card * weight (residual H T S) w := by
  unfold weight
  rw [←sum_fiberwise_of_maps_to
    (g := fun B => B ∩ T) (t := T.powerset)
    (fun B (_ : B ∈ H) => mem_powerset.mpr inter_subset_right)]
  apply sum_congr rfl
  intro S _
  have inj : Set.InjOn (fun B : Finset ι => B \ T)
      (↑(H.filter (fun B => B ∩ T = S)) : Set (Finset ι)) := by
    intro B hB C hC eq
    change B \ T = C \ T at eq
    calc
      B = B \ T ∪ B ∩ T := (sdiff_union_inter B T).symm
      _ = C \ T ∪ C ∩ T := by rw [eq,(mem_filter.mp hB).2,(mem_filter.mp hC).2]
      _ = C := sdiff_union_inter C T
  rw [residual, sum_image inj, mul_sum]
  apply sum_congr rfl
  intro B hB
  have card := card_sdiff_add_card_inter B T
  rw [(mem_filter.mp hB).2] at card
  rw [← pow_add, Nat.add_comm, card]

omit [DecidableEq ι] in
theorem powerset_weight (T : Finset ι) (w : ℝ) :
    weight T.powerset w = (1+w)^T.card := by
  simpa [weight] using (prod_one_add (f:=fun _ : ι => w) T).symm

/-- A separate exterior cap may be selected after seeing each trace. -/
theorem compatible_weight (H : Finset (Finset ι)) (T : Finset ι) (w : ℝ)
    (nonneg : 0 ≤ w) (U : Finset ι → Finset ι)
    (away : ∀ S ∈ T.powerset, Disjoint (U S) T)
    (legal : ∀ S ∈ T.powerset, ∀ B ∈ (U S).powerset, S ∪ B ∈ H) :
    (∑ S ∈ T.powerset, w^S.card * (1+w)^(U S).card) ≤ weight H w := by
  rw [trace_weight H T w]
  apply sum_le_sum
  intro S hS
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg nonneg _)
  rw [←powerset_weight]
  apply sum_le_sum_of_subset_of_nonneg
  · intro B hB
    have sub := mem_powerset.mp hB
    have st := mem_powerset.mp hS
    have bt := (away S hS).mono_left sub
    apply mem_image.mpr
    refine ⟨S ∪ B, mem_filter.mpr ⟨legal S hS B hB, ?_⟩, ?_⟩
    · ext x
      simp only [mem_inter,mem_union]
      have sep : x ∈ B → x ∉ T := fun h => disjoint_left.mp bt h
      exact ⟨fun h => h.1.elim id (fun xB => False.elim (sep xB h.2)),
        fun xS => ⟨Or.inl xS,st xS⟩⟩
    · ext x
      simp only [mem_sdiff,mem_union]
      have sep : x ∈ B → x ∉ T := fun h => disjoint_left.mp bt h
      exact ⟨fun h => h.1.elim (fun xS => False.elim (h.2 (st xS))) id,
        fun xB => ⟨Or.inr xB,sep xB⟩⟩
  · intro B _ _
    exact pow_nonneg nonneg _

/-- Passing a robust translate count through erasures of the original cap.
This allows the shifted cap to overlap the original cap. -/
theorem shifted_loss (T Y Z : Finset ι) (g : ι → ι) (inj : Function.Injective g)
    (score : Finset ι → ℕ) (mono : Monotone score) (K B : ℕ)
    (robust : ∀ X ⊆ T, (T \ X).card ≤ B → K < score (X ∪ X.image g))
    (thin : score ((T \ Z) ∪ (Y \ T)) ≤ K) :
    B < 2 * Z.card + (T.image g \ Y).card := by
  classical
  by_contra! small
  let P := T.filter (fun x => g x ∈ Z)
  let Q := T.filter (fun x => g x ∉ Y)
  let X := T \ (Z ∪ P ∪ Q)
  have pcard : P.card ≤ Z.card := by
    rw [←card_image_of_injective P inj]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have qcard : Q.card ≤ (T.image g \ Y).card := by
    rw [←card_image_of_injective Q inj]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hy⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem g ht,hy⟩
  have removed : T \ X ⊆ Z ∪ P ∪ Q := by
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    exact by_contra (fun h => hn (mem_sdiff.mpr ⟨ht,h⟩))
  have losses : (T \ X).card ≤ B := by
    have h₀ := card_le_card removed
    have h₁ := card_union_le (Z ∪ P) Q
    have h₂ := card_union_le Z P
    omega
  have stick (x : ι) (hx : x ∈ X) :
      x ∈ T \ Z ∧ g x ∈ Y ∧ g x ∉ Z := by
    obtain ⟨ht,hno⟩ := mem_sdiff.mp hx
    have hz : x ∉ Z := fun h => hno (mem_union_left _ (mem_union_left _ h))
    have hp : x ∉ P := fun h => hno (mem_union_left _ (mem_union_right _ h))
    have hq : x ∉ Q := fun h => hno (mem_union_right _ h)
    exact ⟨mem_sdiff.mpr ⟨ht,hz⟩,
      by_contra (fun h => hq (mem_filter.mpr ⟨ht,h⟩)),
      fun h => hp (mem_filter.mpr ⟨ht,h⟩)⟩
  have fit : X ∪ X.image g ⊆ (T \ Z) ∪ (Y \ T) := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_union_left _ (stick y h).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      by_cases ht : g x ∈ T
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,(stick x hx).2.2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(stick x hx).2.1,ht⟩)
  exact (not_lt_of_ge ((mono fit).trans thin))
    (robust X sdiff_subset losses)

end Erdos142PinnedEntropy
