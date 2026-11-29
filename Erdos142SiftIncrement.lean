import Erdos142Sifting
import Erdos142AlmostPeriods

/-! Density increment after sifting and almost-periodicity. -/

noncomputable section
namespace Erdos142SiftIncrement

open Finset Erdos142Sifting Erdos142Bohr Erdos142AlmostPeriods
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Fraction of pairs whose translated difference lies in L. -/
def fraction (Y Z L : Finset G) (t : G) : ℝ :=
  pairs Y Z (fun d => ind L (t+d)) / ((Y.card:ℝ)*Z.card)

/-- Restrict the upper level set to differences that occur in the input pair. -/
def levelSet (A Y Z : Finset G) (T : ℝ) : Finset G :=
  (Y-Z).filter (fun d => T < (diffCount A d:ℝ))

theorem levelSet_subset (A Y Z : Finset G) (T : ℝ) : levelSet A Y Z T ⊆ Y-Z :=
  filter_subset _ _

theorem levelSet_high {A Y Z : Finset G} {T : ℝ} {d : G} (hd : d∈levelSet A Y Z T) :
    T < (diffCount A d:ℝ) := (mem_filter.mp hd).2

theorem levelSet_card_le {A Y Z V W : Finset G} (T : ℝ) (hY : Y⊆V) (hZ : Z⊆W) :
    (levelSet A Y Z T).card ≤ (V-W).card :=
  card_le_card ((levelSet_subset ..).trans (Finset.sub_subset_sub hY hZ))

theorem fraction_average (Y Z L : Finset G) (t : G) :
    fraction Y Z L t = average (-Y) (avg L Z) t := by
  simp only [fraction,pairs,sum_product,average,avg_eq,Finset.sum_neg_index,
    Finset.card_neg,sub_neg_eq_add,←sum_div,div_div,add_sub_assoc]
  rw [mul_comm (Y.card:ℝ)]

theorem fraction_average_swap (Y Z L : Finset G) (t : G) :
    fraction Y Z L t = average Z (avg L (-Y)) t := by
  simp only [fraction,pairs,sum_product,average,avg_eq,Finset.sum_neg_index,
    Finset.card_neg,sub_neg_eq_add,←sum_div,div_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  congr 1
  abel

/-- The exceptional-pair estimate from sifting gives the required density at
translation zero, with the level set already restricted to Y−Z. -/
theorem fraction_levelSet (A Y Z : Finset G) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    {T δ : ℝ} (bad : pairs Y Z (fun d => if (diffCount A d:ℝ)≤T then 1 else 0) ≤
      δ*(Y.card:ℝ)*Z.card) :
    1-δ ≤ fraction Y Z (levelSet A Y Z T) 0 := by
  let L := levelSet A Y Z T
  have part : pairs Y Z (fun d => ind L d) +
      pairs Y Z (fun d => if (diffCount A d:ℝ) ≤ T then 1 else 0) = (Y.card:ℝ)*Z.card := by
    rw [←pairs_one Y Z]
    simp only [pairs,←sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    obtain ⟨hy,hz⟩ := mem_product.mp hw
    have hw' := Finset.sub_mem_sub hy hz
    by_cases e : T < (diffCount A (w.1-w.2):ℝ)
    · simp [ind,L,levelSet,hw',e,not_le.mpr e]
    · simp [ind,L,levelSet,e,le_of_not_gt e]
  have hY' : (0:ℝ)<Y.card := by exact_mod_cast hY.card_pos
  have hZ' : (0:ℝ)<Z.card := by exact_mod_cast hZ.card_pos
  simp only [fraction,zero_add]
  apply (le_div_iff₀ (mul_pos hY' hZ')).mpr
  change (1-δ)*_ ≤ pairs Y Z (fun d => ind L d)
  linarith

private theorem diffCount_sum (A : Finset G) (d : G) :
    (diffCount A d:ℝ)=∑ a∈A, ind A (a-d) := by
  classical
  have e : (∑ a∈A, ind A (a-d)) = ((A.filter (fun a => a-d∈A)).card:ℝ) := by
    calc
      _ = ∑ a∈A, if a-d∈A then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro a _; by_cases h : a-d∈A <;> simp [ind,h]
      _ = _ := Finset.sum_boole _ _
  rw [e]
  apply Nat.cast_inj.mpr
  apply card_bij' (fun b _ => b+d) (fun a _ => a-d)
  · intro b hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hs,by simpa using hb⟩
  · intro a ha
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hs,by simpa using ha⟩
  · intro b _; simp
  · intro a _; simp

/-- One translation of A has high density on the averaging set C. Symmetry
of C is unnecessary because the second endpoint of each pair is counted. -/
theorem increment_of_fraction [Fintype G] (A C Y Z L : Finset G)
    (hA : A.Nonempty) (hC : C.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    {T η : ℝ} (hT : 0≤T) (high : ∀ d∈L, T≤(diffCount A d:ℝ))
    (hit : ∀ t∈C, η≤fraction Y Z L t) :
    ∃ x : G, η*T/A.card ≤ avg A C x := by
  classical
  obtain ⟨x,_,maximal⟩ := (univ : Finset G).exists_max_image (avg A C) univ_nonempty
  let M := avg A C x
  have ha : (0:ℝ)<A.card := by exact_mod_cast hA.card_pos
  have hc : (0:ℝ)<C.card := by exact_mod_cast hC.card_pos
  have hy : (0:ℝ)<Y.card := by exact_mod_cast hY.card_pos
  have hz : (0:ℝ)<Z.card := by exact_mod_cast hZ.card_pos
  let m : ℝ := (Y.card:ℝ)*Z.card
  have hm : 0 < m := mul_pos hy hz
  have point (g : G) : T*ind L g ≤ (diffCount A g:ℝ) := by
    by_cases hg : g∈L
    · simpa [ind,hg] using high g hg
    · simp [ind,hg]
  have line (d : G) : ∑ t∈C,(diffCount A (t+d):ℝ) ≤ (A.card:ℝ)*(M*C.card) := by
    simp only [diffCount_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _a∈A,M*C.card := by
        apply sum_le_sum
        intro a _
        have bnd := maximal (a-d) (mem_univ _)
        rw [avg_eq,div_le_iff₀ hc] at bnd
        simpa only [show ∀ t : G, a-(t+d)=a-d-t by intro t; abel] using bnd
      _ = _ := by simp
  have lower (t) (ht : t∈C) : η*m*T ≤ ∑ w∈Y ×ˢ Z, T*ind L (t+(w.1-w.2)) := by
    have h := (le_div_iff₀ hm).mp (hit t ht)
    rw [←mul_sum]
    change η*m*T ≤ T*pairs Y Z (fun d => ind L (t+d))
    linarith [mul_le_mul_of_nonneg_right h hT]
  have total : (C.card:ℝ)*(η*m*T) ≤ ((Y.card:ℝ)*Z.card)*((A.card:ℝ)*(M*C.card)) := by
    calc
      _ = ∑ _t∈C,η*m*T := by simp
      _ ≤ ∑ t∈C, ∑ w∈Y ×ˢ Z, T*ind L (t+(w.1-w.2)) := sum_le_sum lower
      _ = ∑ w∈Y ×ˢ Z, ∑ t∈C, T*ind L (t+(w.1-w.2)) := sum_comm
      _ ≤ ∑ w∈Y ×ˢ Z, (A.card:ℝ)*(M*C.card) := by
        apply sum_le_sum
        intro w _
        exact (sum_le_sum fun t _ => point (t+(w.1-w.2))).trans (line _)
      _ = _ := by simp
  refine ⟨x,(div_le_iff₀ ha).mpr ?_⟩
  apply (mul_le_mul_iff_left₀ (mul_pos hc hm)).mp
  change η*T*((C.card:ℝ)*m) ≤ M*A.card*((C.card:ℝ)*m)
  change (C.card:ℝ)*(η*m*T) ≤ m*((A.card:ℝ)*(M*C.card)) at total
  linarith

theorem density_increment [Fintype G] (A C Y Z L : Finset G)
    (hA : A.Nonempty) (hC : C.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    {T δ e : ℝ} (hT : 0≤T) (high : ∀ d∈L, T≤(diffCount A d:ℝ))
    (hit : 1-δ≤fraction Y Z L 0)
    (periods : ∀t∈C, |fraction Y Z L t - fraction Y Z L 0|≤e) :
    ∃ x : G, (1-δ-e)*T/A.card ≤ avg A C x := by
  apply increment_of_fraction A C Y Z L hA hC hY hZ hT high
  intro t ht
  have h := (abs_le.mp (periods t ht)).1
  linarith

end Erdos142SiftIncrement
