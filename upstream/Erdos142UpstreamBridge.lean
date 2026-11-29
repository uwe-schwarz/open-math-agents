import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Erdos142Result
import Erdos142EightResult

/-!
# Three- and eight-term lower bounds for the upstream Erdős extremum

This module imports the progression definitions from the Formal Conjectures checkout
at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Erdos142Torus

private theorem forbids_ordered_of_free {S : Set ℕ} (hS : S.IsAPOfLengthFree 3)
    {a d : ℕ} (hd : 0 < d) (ha : a ∈ S) (hb : a + d ∈ S) (hc : a + 2*d ∈ S) : False := by
  let T := (Finset.range 3).image (fun i : ℕ => a + i*d)
  have hi : Function.Injective (fun i : ℕ => a + i*d) := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hi]
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hil := Finset.mem_range.mp hi
    interval_cases i <;> simpa using ‹_›
  have hAP : (T : Set ℕ).IsAPOfLength 3 := by
    refine ⟨a, d, ?_, ?_⟩
    · simp [hcard]
    · ext x
      simp [T]
  have hbad := hS _ hsub hAP
  norm_num at hbad

theorem isAPOfLengthFree_three_iff {S : Set ℕ} :
    S.IsAPOfLengthFree 3 ↔ ThreeAPFree S := by
  constructor
  · intro hS a ha b hb c hc heq
    by_contra hab
    rcases lt_or_gt_of_ne hab with hab | hab
    · have : a + (b-a) ∈ S := by simpa [show a + (b-a) = b by omega] using hb
      exact forbids_ordered_of_free hS (by omega : 0 < b-a) ha this
        (by simpa [show a+2*(b-a)=c by omega] using hc)
    · have : c + (b-c) ∈ S := by simpa [show c + (b-c) = b by omega] using hb
      exact forbids_ordered_of_free hS (by omega : 0 < b-c) hc this
        (by simpa [show c+2*(b-c)=a by omega] using ha)
  · rintro h T hsub ⟨a,d,hcard,hT⟩
    have hmem (i : ℕ) (hi : i < 3) : a+i*d ∈ T := by
      rw [hT]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha : a ∈ S := hsub (by simpa using hmem 0 (by decide))
    have hb : a+d ∈ S := hsub (by simpa using hmem 1 (by decide))
    have hc : a+2*d ∈ S := hsub (hmem 2 (by decide))
    have := h ha hb hc (by omega)
    have hd : d = 0 := by omega
    have ht : T = {a} := by
      ext x
      rw [hT, hd]
      constructor
      · rintro ⟨i, _, hi⟩
        simpa [eq_comm] using hi
      · intro hx
        exact ⟨0, by norm_num, by simpa [eq_comm] using hx⟩
    simp [ht] at hcard

/-- The two extrema agree for every interval length, including the empty interval. -/
theorem upstream_maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  let I := Finset.Icc 1 N
  have hI : addRothNumber I = rothNumberNat N := by
    have hset : I = Finset.Ico 1 (N+1) := by ext x; simp [I]
    rw [hset, addRothNumber_Ico]
    simp
  rw [← hI, Set.IsAPOfLengthFree.maxCard]
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S,hS,hfree,rfl⟩
    exact (isAPOfLengthFree_three_iff.mp hfree).le_addRothNumber hS
  · obtain ⟨S,hS,hcard,hfree⟩ := addRothNumber_spec I
    apply le_csSup
    · refine ⟨I.card, ?_⟩
      rintro _ ⟨U,hU,_,rfl⟩
      exact Finset.card_le_card hU
    · exact ⟨S,hS,isAPOfLengthFree_three_iff.mpr hfree,hcard⟩

/-- The planar construction gives this lower bound for the upstream three-term extremum. -/
theorem upstream_three_lower {c : ℝ} (hc : 2 * Real.sqrt (Real.log (1/certifiedArea)) < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log N)) ≤
        Set.IsAPOfLengthFree.maxCard 3 N := by
  simpa only [upstream_maxCard_three_eq_rothNumberNat] using roth_improved_lower hc

end Erdos142Torus

namespace Erdos142Eight

private theorem upstream_free_of_eight_free {S : Finset ℕ} (hS : APFree S) :
    (S : Set ℕ).IsAPOfLengthFree 8 := by
  rintro T hsub ⟨a,d,hcard,hT⟩
  have hd : d = 0 := hS a d (by
    intro j hj
    apply hsub
    rw [hT]
    exact ⟨j, by exact_mod_cast hj, by simp⟩)
  have hsingle : T = {a} := by
    ext x
    rw [hT, hd]
    constructor
    · rintro ⟨j, _, heq⟩
      simpa [eq_comm] using heq
    · intro hx
      exact ⟨0, by norm_num, by simpa [eq_comm] using hx⟩
  simp [hsingle] at hcard

/-- The quadratic shell construction gives this lower bound for the upstream eight-term extremum. -/
theorem upstream_eight_lower {c : ℝ} (hc : 3*(4*Real.log 2*Real.log 3)^(1/3 : ℝ) < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.exp (-c*(Real.log N)^(1/3 : ℝ)) ≤
        Set.IsAPOfLengthFree.maxCard 8 N := by
  filter_upwards [eight_lower_interval hc] with N hN
  obtain ⟨S,hS,hfree,hcard⟩ := hN
  have hle : S.card ≤ Set.IsAPOfLengthFree.maxCard 8 N := by
    apply le_csSup
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro _ ⟨U,hU,_,rfl⟩
      exact Finset.card_le_card hU
    · exact ⟨S,hS,upstream_free_of_eight_free hfree,rfl⟩
  exact hcard.trans (by exact_mod_cast hle)

end Erdos142Eight
