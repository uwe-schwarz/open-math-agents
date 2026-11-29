import Erdos142TorusRadix
import Erdos142TorusTranslate

namespace Erdos142Torus
open Finset MeasureTheory

/-- Successive translations select the average share of sites of any measurable block. -/
theorem select_torus_blocks (T : Set Point) {ρ : ℝ} (hρ : 0 ≤ ρ) (harea : ρ ≤ volume.real T)
    (meas : MeasurableSet T) (unit : T ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1)
    (m N d : ℕ) :
    ∃ (b : ℕ → Point) (s : Finset ℕ), s ⊆ range N ∧ ρ^d*N ≤ (s.card:ℝ) ∧
      ∀ j ∈ s, ∀ i < d, position m b i j ∈ T := by
  classical
  induction d with
  | zero =>
    refine ⟨fun _ => 0, range N, Subset.rfl, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨b,s,hs,hsize,hin⟩ := ih
    obtain ⟨off,hoff⟩ := exists_offset s (raw m d) meas unit
    let s' := hitIndices s (raw m d) T off
    refine ⟨Function.update b d off, s', ?_, ?_, ?_⟩
    · exact fun j hj => hs (mem_filter.mp hj).1
    · calc
        ρ^(d+1)*N = ρ*(ρ^d*N) := by ring
        _ ≤ ρ*s.card := mul_le_mul_of_nonneg_left hsize hρ
        _ ≤ volume.real T * s.card := mul_le_mul_of_nonneg_right harea (by positivity)
        _ ≤ _ := hoff
    · intro j hj i hi
      have hpair := mem_filter.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · simpa [position,Function.update_of_ne h.ne] using hin j hpair.1 i h
      · simpa [position,wrapAdd] using hpair.2

theorem finite_lower_of_area {ρ : ℝ} (hρ : 0 ≤ ρ) (harea : ρ ≤ volume.real Block)
    (meas : MeasurableSet Block) (unit : Block ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1)
    {m : ℕ} (hm : 2 ≤ m) {d N : ℕ} (hN : N ≤ m^(2*d)) :
    ρ^d*N ≤ (4*(m:ℝ)^2*(d*blockBound)+1)*rothNumberNat N := by
  obtain ⟨b,s,hs,size,inside⟩ := select_torus_blocks Block hρ harea meas unit m N d
  have count := shell_count hs (position m b) (4*(m:ℝ)^2) (by positivity) inside
    (fun _ _ _ h i => position_mid h m b i) (fun _ hx _ hz h =>
      position_far hm h ((mem_range.mp (hs hx)).trans_le hN) ((mem_range.mp (hs hz)).trans_le hN) b)
  have hr : (s.card:ℝ) ≤ ((⌊4*(m:ℝ)^2*(d*blockBound)⌋₊:ℝ)+1)*rothNumberNat N := by
    exact_mod_cast count
  have hb : (0:ℝ) ≤ blockBound := by unfold blockBound oldBound; positivity
  exact size.trans (hr.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (show 0 ≤ 4*(m:ℝ)^2*(d*blockBound) by positivity)) _) (by positivity)))

end Erdos142Torus
