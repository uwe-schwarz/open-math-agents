import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import OAI.Combinatorics.Progressions.Results.Basic

/-! The positive-step extremum of OpenAI/math family 159 and the extremum in
the Formal Conjectures statement of Erdős problem 142 coincide on [1,N]. -/

namespace Erdos142Family159

open Finset

theorem free_iff {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree k ↔ OAI.Erdos3.APFree (S : Set ℕ) k := by
  constructor
  · intro h
    rintro ⟨a,d,hd,hall⟩
    let T := (range k).image (fun j : ℕ => a+j*d)
    have inj : Function.Injective (fun j : ℕ => a+j*d) := fun _ _ he =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
    have hcard : T.card = k := by simp [T,card_image_of_injective _ inj]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact hall j (mem_range.mp hj)
    have hAP : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a,d,?_,?_⟩
      · simp [hcard]
      · ext x
        simp [T]
    have : k ≤ 1 := by exact_mod_cast h T hsub hAP
    omega
  · rintro hf T hsub ⟨a,d,hcard,hT⟩
    have hd : d = 0 := by
      by_contra h
      apply hf
      refine ⟨a,d,Nat.pos_of_ne_zero h,?_⟩
      intro j hj
      apply hsub
      rw [hT]
      exact ⟨j,by exact_mod_cast hj,by simp⟩
    have hsingleton : T = {a} := by
      ext x
      rw [hT,hd]
      constructor
      · rintro ⟨j,_,hj⟩
        simpa [eq_comm] using hj
      · intro hx
        exact ⟨0,by exact_mod_cast (show 0 < k by omega),by simpa [eq_comm] using hx⟩
    rw [hsingleton] at hcard
    simpa using hcard.ge

theorem maxCard_eq {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = OAI.Erdos3.extremalNumber k N := by
  rw [Set.IsAPOfLengthFree.maxCard]
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S,hS,hfree,rfl⟩
    exact OAI.Erdos3.card_le_extremalNumber hS ((free_iff hk S).mp hfree)
  · obtain ⟨S,hS,hfree,hcard⟩ := OAI.Erdos3.exists_extremalSet (by omega : 0<k) N
    apply le_csSup
    · refine ⟨(Icc 1 N).card,?_⟩
      rintro _ ⟨U,hU,_,rfl⟩
      exact card_le_card hU
    · exact ⟨S,hS,(free_iff hk S).mpr hfree,hcard⟩

theorem quantitative_transfer (h : OAI.Erdos3.QuantitativeDensityTheorem) {k : ℕ} (hk : 3 ≤ k) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) := by
  simpa only [OAI.Erdos3.QuantitativeDensityBound,maxCard_eq (show 2 ≤ k by omega)] using h k hk


open Filter

/-- A superlogarithmic power in the density bound forces recurrent losses
under doubling. The lower bound is on the logarithm of the doubling deficit. -/
theorem dyadic_drop_transfer (h : OAI.Erdos3.QuantitativeDensityTheorem) {k : ℕ} (hk : 3 ≤ k) :
    ∃ b η : ℝ, 0 < b ∧ 0 < η ∧ ∀ J : ℕ, ∃ j ≥ J,
      b * (Real.log ((j:ℝ)*Real.log 2)) ^ η / ((j:ℝ)+1) ≤
        Real.log (2 * (Set.IsAPOfLengthFree.maxCard k (2^j):ℝ) /
          Set.IsAPOfLengthFree.maxCard k (2^(j+1))) := by
  obtain ⟨C,c,η,hC,hc,hη,cap⟩ := quantitative_transfer h hk
  let R (j : ℕ) : ℝ := Set.IsAPOfLengthFree.maxCard k (2^j)
  let L (j : ℕ) := Real.log ((j:ℝ)*Real.log 2)
  let F (j : ℕ) := (j:ℝ)*Real.log 2 - Real.log (R j) - (c/2)*(L j)^(1+η)
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rp (j : ℕ) : 0 < R j := by
    have f : OAI.Erdos3.APFree (({1}:Finset ℕ):Set ℕ) k := by
      rintro ⟨a,d,hd,hall⟩
      have h₀ : a=1 := by simpa using hall 0 (by omega)
      have h₁ : a+d=1 := by simpa using hall 1 (by omega)
      omega
    have bound := OAI.Erdos3.card_le_extremalNumber (N := 2^j)
      (S := {1}) (by simp [Nat.one_le_two_pow]) f
    simp only [card_singleton] at bound
    dsimp [R]
    rw [maxCard_eq (by omega : 2≤k)]
    exact_mod_cast (show 0 < OAI.Erdos3.extremalNumber k (2^j) by omega)
  have llim : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const two)
  have fit : ∀ᶠ j : ℕ in atTop, (c/2)*(L j)^(1+η)-Real.log C ≤ F j := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with j hj
    have hsize : 3 ≤ 2^j := (by norm_num : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) hj)
    have hlog := Real.log_le_log (rp j) (cap (2^j) hsize)
    push_cast at hlog
    rw [Real.log_mul (mul_pos hC (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' (by positivity), Real.log_pow,Real.log_exp] at hlog
    dsimp [F,L,R] at *
    linarith only [hlog]
  have flimit : Tendsto F atTop atTop := by
    apply tendsto_atTop_mono' _ fit
    simp only [sub_eq_add_neg]
    apply tendsto_atTop_add_const_right
    exact ((tendsto_rpow_atTop (by linarith : (0:ℝ)<1+η)).comp llim).const_mul_atTop (by positivity)
  refine ⟨c/2,η,by positivity,hη,?_⟩
  intro J
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (llim.eventually_ge_atTop 0)
  let M := max (max 1 J) J₀
  have inc : ∃ j ≥ M, F j < F (j+1) := by
    by_contra! dec
    have hb (i : ℕ) : F (M+i) ≤ F M := by
      induction i with
      | zero => simp
      | succ i ih => exact (dec (M+i) (Nat.le_add_right ..)).trans ih
    obtain ⟨n,hn⟩ := eventually_atTop.mp (flimit.eventually_ge_atTop (F M+1))
    have high := hn (M+n) (Nat.le_add_left ..)
    linarith only [hb n,high]
  obtain ⟨j,hj,hinc⟩ := inc
  have jpos : (0:ℝ)<j := by exact_mod_cast (show 0<j by dsimp [M] at hj; omega)
  have lpos : 0 ≤ L j := hJ₀ j ((Nat.le_max_right ..).trans hj)
  have jstep : 1/((j:ℝ)+1) ≤ L (j+1)-L j := by
    have jp : 0<(j:ℝ)+1 := by positivity
    have lo := Real.one_sub_inv_le_log_of_pos (div_pos jp jpos)
    have eq : 1-(((j:ℝ)+1)/j)⁻¹ = 1/((j:ℝ)+1) := by field_simp; ring
    rw [eq,Real.log_div jp.ne' jpos.ne'] at lo
    dsimp [L]
    push_cast
    rw [Real.log_mul jp.ne' two.ne',Real.log_mul jpos.ne' two.ne']
    linarith only [lo]
  have lm : L j ≤ L (j+1) := by
    linarith only [jstep,show 0 ≤ 1/((j:ℝ)+1) by positivity]
  have dg : (L j)^η / ((j:ℝ)+1) ≤ (L (j+1))^(1+η)-(L j)^(1+η) := by
    rw [Real.rpow_add' (lpos.trans lm) (by linarith : (0:ℝ)<1+η).ne',
      Real.rpow_add' lpos (by linarith : (0:ℝ)<1+η).ne',Real.rpow_one,Real.rpow_one]
    have prod := mul_le_mul_of_nonneg_left jstep (Real.rpow_nonneg lpos η)
    rw [mul_one_div] at prod
    linarith only [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lpos lm hη.le) (lpos.trans lm),prod]
  refine ⟨j,(show J ≤ M by dsimp [M]; omega).trans hj,?_⟩
  change _ ≤ Real.log (2*R j/R (j+1))
  rw [Real.log_div (mul_pos (by norm_num) (rp j)).ne' (rp _).ne',
    Real.log_mul (by norm_num) (rp j).ne']
  change (c/2)*(L j)^η/((j:ℝ)+1) ≤ _
  dsimp only [F] at hinc
  push_cast at hinc
  have bound := mul_le_mul_of_nonneg_left dg (by positivity : 0≤c/2)
  rw [← mul_div_assoc] at bound
  linarith only [hinc,bound]

end Erdos142Family159
