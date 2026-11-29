import Erdos142TorusCap
import Erdos142FourResult

/-! Finite translations and the curvature inequalities used to select a
narrow Euclidean energy shell in a translated prime grid. -/

namespace Erdos142PlanarSlab

open Finset Erdos142Torus Erdos142General MeasureTheory

/-- Averaging all translates of any selected subset of a finite group. -/
theorem translate_interval {G : Type*} [Fintype G] [AddCommGroup G]
    (φ : ℕ → G) (Y : Finset G) (N : ℕ) :
    ∃ c : G, ∃ A : Finset ℕ, A⊆range N ∧ (∀ j∈A, c+φ j∈Y) ∧
      N*Y.card≤Fintype.card G*A.card := by
  classical
  let A (t : G) := (range N).filter (fun j => t+φ j∈Y)
  have per (j : ℕ) : (∑ t : G, if t+φ j∈Y then 1 else 0)=Y.card := by
    have h := Equiv.sum_comp (Equiv.addRight (φ j)) (fun v => if v∈Y then 1 else (0:ℕ))
    exact h.trans (by simp only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id])
  have total : N*Y.card=∑ t : G, (A t).card := calc
    _ = ∑ j ∈ range N, ∑ t : G, if t+φ j∈Y then 1 else 0 := by simp [per]
    _ = _ := by rw [sum_comm]; simp only [A,sum_boole,Nat.cast_id]
  obtain ⟨t,_,ht⟩ := univ.exists_max_image (fun t : G => (A t).card) univ_nonempty
  refine ⟨t,A t,filter_subset _ _,fun j hj => (mem_filter.mp hj).2,?_⟩
  calc
    _ = _ := total
    _ ≤ ∑ _ : G, (A t).card := sum_le_sum (fun i _ => ht i (mem_univ i))
    _ = _ := by simp

/-- The centered residue length measures the shortest lift on the unit circle. -/
theorem centered_le_lift {P : ℕ} [NeZero P] (off : ℝ) (v w : ZMod P) :
    ((min (v-w).val (P-(v-w).val) : ℕ):ℝ)/P ≤ |embedDigit off v-embedDigit off w| := by
  have hnorm (x : ZMod P) : ‖ZMod.toAddCircle x‖ =
      ((min x.val (P-x.val) : ℕ):ℝ)/P := by
    rw [ZMod.toAddCircle_apply,UnitAddCircle.norm_eq,abs_sub_round_div_natCast_eq,
      Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [← hnorm]
  have he : ((embedDigit off v-embedDigit off w : ℝ) : UnitAddCircle)=ZMod.toAddCircle (v-w) := by
    rw [AddCircle.coe_sub,embedDigit_coe,embedDigit_coe,map_sub]
    abel
  rw [← he,UnitAddCircle.norm_eq]
  simpa using round_le (embedDigit off v-embedDigit off w) 0

/-- An affine orbit of grid points expressed as pairs of unit-interval representatives. -/
noncomputable def position {P : ℕ} [NeZero P] (off : Point) (v : ZMod P × ZMod P) : Point :=
  (embedDigit off.1 v.1,embedDigit off.2 v.2)

theorem position_mid {P : ℕ} [NeZero P] (off : Point) {u v w : ZMod P × ZMod P}
    (h : u+w=v+v) : Mid (position off u) (position off v) (position off w) := by
  obtain ⟨i,hi⟩ := embedDigit_mid off.1 (show u.1+w.1=v.1+v.1 from congrArg Prod.fst h)
  obtain ⟨j,hj⟩ := embedDigit_mid off.2 (show u.2+w.2=v.2+v.2 from congrArg Prod.snd h)
  exact ⟨i,j,hi,hj⟩

theorem grid_alphabet {P : ℕ} [NeZero P] {T : Set Point} (hm : MeasurableSet T)
    (hu : T⊆Set.Ico 0 1 ×ˢ Set.Ico 0 1) :
    ∃ off : Point, ∃ X : Finset (ZMod P × ZMod P),
      (∀ v∈X,position off v∈T) ∧ volume.real T*(P:ℝ)^2≤X.card := by
  classical
  let grid (v : ZMod P × ZMod P) : Point := ((v.1.val:ℝ)/P,(v.2.val:ℝ)/P)
  obtain ⟨b,hb⟩ := exists_offset (univ : Finset (ZMod P × ZMod P)) grid hm hu
  exact ⟨b,hitIndices univ grid T b,fun v hv => (mem_filter.mp hv).2,by
    simpa only [card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using hb⟩

/-- A signed zero-sum combination of numbers in a slab has a one-sided
bound given by its absolute coefficient mass times the width. -/
theorem signed_slab {ι : Type*} [Fintype ι] (c x : ι → ℝ) (a Δ : ℝ)
    (hc : ∑ i, c i=0) (hx : ∀ i, a≤x i ∧ x i<a+Δ) :
    ∑ i, c i*x i ≤ (∑ i, |c i|)*Δ := by
  have zero : ∑ i, c i*a=0 := by rw [← sum_mul,hc,zero_mul]
  calc
    _ = ∑ i, c i*(x i-a) := by simp_rw [mul_sub]; rw [sum_sub_distrib,zero,sub_zero]
    _ ≤ ∑ i, |c i| * Δ := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul (le_abs_self _) (by linarith [(hx i).2])
        (sub_nonneg.mpr (hx i).1) (abs_nonneg _)
    _ = _ := by rw [sum_mul]

/-- The planar mask converts a modular trajectory into a local energy inequality. -/
structure Certificate (k : ℕ) where
  length_gt_two : 2<k
  mask : Set Point
  measurable : MeasurableSet mask
  unit : mask⊆Set.Ico 0 1 ×ˢ Set.Ico 0 1
  energy : Point → ℝ
  H : ℝ
  height_pos : 0<H
  bounds : ∀ z∈mask, 0≤energy z ∧ energy z≤H
  coeff : Fin k → ℝ
  sum_zero : ∑ j, coeff j=0
  gap : ∀ z : Fin k → Point, (∀ j, z j∈mask) →
    (∀ j : ℕ, ∀ hj : j+2<k, Mid (z ⟨j,by omega⟩) (z ⟨j+1,by omega⟩) (z ⟨j+2,hj⟩)) →
    distSq (z ⟨0,by omega⟩) (z ⟨2,length_gt_two⟩) ≤ ∑ j, coeff j*energy (z j)

noncomputable def three : Certificate 3 where
  length_gt_two := by decide
  mask := Block
  measurable := measurable_block
  unit := block_unit
  energy := blockWeight
  H := blockBound+1
  height_pos := by unfold blockBound oldBound; positivity
  bounds := fun z hz => ⟨(block_bounds hz).1,(block_bounds hz).2.trans (by linarith)⟩
  coeff := ![1,-2,1]
  sum_zero := by norm_num [Fin.sum_univ_succ]
  gap := by
    intro z hz hm
    have h := block_gap (hz 0) (hz 1) (hz 2) (hm 0 (by decide))
    simp [Fin.sum_univ_succ,distSq]
    linarith

noncomputable def four : Certificate 4 where
  length_gt_two := by decide
  mask := Erdos142FourMask.square
  measurable := Erdos142FourMask.measurable_square
  unit := Erdos142FourMask.unit_square
  energy := Erdos142FourMask.score
  H := 6
  height_pos := by norm_num
  bounds := fun _ hz => Erdos142FourMask.score_bounds hz
  coeff := ![1,-1,-1,1]
  sum_zero := by norm_num [Fin.sum_univ_succ]
  gap := by
    intro z hz hm
    have h := Erdos142FourMask.score_gap (hz 0) (hz 1) (hz 2) (hz 3)
      (hm 0 (by decide)) (hm 1 (by decide))
    simp [Fin.sum_univ_succ]
    linarith

end Erdos142PlanarSlab
