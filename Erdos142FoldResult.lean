import Erdos142FoldBridge
import Erdos142ExtendRectification
import Erdos142ThinResult

/-! Lower bounds for integer progression-free sets obtained from the certified
two-band masks, with the thin-shell prefactor retained through every layer. -/

noncomputable section
namespace Erdos142FoldResult

open Real Filter Finset MeasureTheory Erdos142General Erdos142FoldBridge
  Erdos142FlexibleRadix Erdos142FlexibleResult Erdos142MultiAsymptotic
open Erdos142RealLayers (Transfer)
open Erdos142SignedScale (Slab)
open Erdos142SlabResult (Bound bound_of_scale)

/-- Reciprocal of the selected outer mask's measure for each length at least five. -/
def factor (k : ℕ) : ℝ :=
  if k=5 then 12/7 else if k=6 then 5/3 else if k=7 then 14/9
  else if k=8 then 48/31 else 3/2

theorem factor_nine {k : ℕ} (hk : 9≤k) : factor k=3/2 := by
  simp [factor,show k≠5 by omega,show k≠6 by omega,show k≠7 by omega,show k≠8 by omega]

theorem one_lt_factor (k : ℕ) : 1 < factor k := by
  unfold factor
  split_ifs <;> norm_num

/-- Any verified mask transfers at cost B for every length extending its certificate. -/
theorem transfer_of_certificate {L k q a b c : ℕ} {B : ℝ} (hL : 3≤L) (hk : L≤k)
    (cert : Erdos142FoldGrid.Certificate L q a b c) (G : Geometry q a b c) (hB : 0≤B)
    (hvol : 1 ≤ B*(((a:ℝ)+c-b)/q)) :
    Transfer (APFree k) (Admits k 2 0) B 4 0 := by
  apply Erdos142QuadraticResult.synchronized_transfer (by omega)
  apply Erdos142SyncPacking.eventually_rectified (by omega) (M:=2) (by decide)
    (bands q a b c) (measurable_bands _ _ _ _) (bands_subset G)
    (Erdos142ExtendRectification.extend hL hk (rectifies (by omega) G cert)) _ hB
  rwa [volume_bands G]

theorem transfer {k : ℕ} (hk : 5≤k) :
    Transfer (APFree k) (Admits k 2 0) (factor k) 4 0 := by
  by_cases h9 : 9≤k
  · rw [factor_nine h9]
    apply transfer_of_certificate (by decide) h9 Erdos142FoldGrid.nine
    · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
    all_goals norm_num
  · have : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · apply transfer_of_certificate (by decide) le_rfl Erdos142FoldGrid.five
      · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
      all_goals norm_num [factor]
    · apply transfer_of_certificate (by decide) le_rfl Erdos142FoldGrid.six
      · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
      all_goals norm_num [factor]
    · apply transfer_of_certificate (by decide) le_rfl Erdos142FoldGrid.seven
      · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
      all_goals norm_num [factor]
    · apply transfer_of_certificate (by decide) le_rfl Erdos142FoldGrid.eight
      · exact ⟨by decide,by decide,by decide,by decide,by decide⟩
      all_goals norm_num [factor]

theorem nine_transfer {k : ℕ} (hk : 9≤k) :
    Transfer (APFree k) (Admits k 2 0) (3/2) 4 0 := by
  simpa only [factor_nine hk] using transfer (by omega : 5≤k)

/-- The ordinary middle and terminal layers give the Rankin exponent at all
lengths, with a length-dependent outer factor and a positive half-power of t. -/
theorem every_length {k : ℕ} (hk : 5≤k) :
    let n := Nat.clog 2 k-2
    Bound k (n+2) (1/2:ℝ) (2*log (factor k)*weight (radices (fun _ => 0) 1 n)) := by
  simpa only [Nat.cast_zero,sub_zero] using
    Erdos142SlabResult.ordinary_every_length hk (one_lt_factor k) (transfer hk)

/-- A terminal slab preceded by any tag-free outer transfer. -/
theorem two_layers {k H : ℕ} {B C : ℝ} {P : Finset ℕ → Prop}
    (hB : 1<B) (hC : 1<C) (outer : Transfer (APFree k) P B H 0)
    (last : Slab P C) : Bound k 3 (1/2:ℝ) (4*log B*log C) := by
  have full := Erdos142SignedScale.lift (by decide) hB outer (Erdos142SignedScale.terminal hC last)
  have h₁ := log_pos hB
  have h₂ := log_pos hC
  have wp : 0 < 2*log B*(2*log C) := by positivity
  convert bound_of_scale (by decide) wp full using 1 <;> norm_num
  ring

/-- Two tag-free transfers followed by a terminal slab. -/
theorem three_layers {k H I : ℕ} {B C D : ℝ} {P Q : Finset ℕ → Prop}
    (hB : 1<B) (hC : 1<C) (hD : 1<D) (outer : Transfer (APFree k) P B H 0)
    (middle : Transfer P Q C I 0) (last : Slab Q D) :
    Bound k 4 (1/2:ℝ) (8*log B*log C*log D) := by
  have tail := Erdos142SignedScale.lift (by decide) hC middle (Erdos142SignedScale.terminal hD last)
  have full := Erdos142SignedScale.lift (by decide) hB outer tail
  have h₁ := log_pos hB
  have h₂ := log_pos hC
  have h₃ := log_pos hD
  have wp : 0 < 2*log B*(2*log C*(2*log D)) := by positivity
  convert bound_of_scale (by decide) wp full using 1 <;> norm_num
  ring

/-- At length eight the inner alternating quadratic layer has radix three. -/
theorem eight_endpoint {k : ℕ} (hk : 8≤k) :
    Bound k 3 (1/2:ℝ) (4*log (factor k)*log 3) := by
  apply two_layers (one_lt_factor k) (by norm_num) (transfer (by omega))
  simpa only [radix_two_one,Nat.cast_ofNat] using
    Erdos142AlternatingTerminal.alternating (k:=k) (D:=2) (a:=0) (s:=1)
      (by decide) hk (by decide) (by decide)

/-- At length eleven the quadratic two-band middle replaces the radix-four middle. -/
theorem eleven_endpoint {k : ℕ} (hk : 11≤k) :
    Bound k 4 (1/2:ℝ) (8*log (3/2)*log (3000/751)*log 16) := by
  apply three_layers (by norm_num) (by norm_num) (by norm_num)
    (nine_transfer (by omega : 9≤k)) (Erdos142QuadraticResult.quadratic_transfer hk)
  exact Erdos142PolynomialTerminal.ordinary (by decide : 0<4) (by omega)

/-- The alternating quadratic and quartic layers at length sixteen have radices 3 and 11. -/
theorem sixteen_of_outer {k H : ℕ} {B : ℝ} (hk : 16≤k) (hB : 1<B)
    (outer : Transfer (APFree k) (Admits k 2 0) B H 0) :
    Bound k 4 (1/2:ℝ) (8*log B*log 3*log 11) := by
  have step : Erdos142StackCounting.Step (Admits k 2 0) (Admits k 4 3) 3 := by
    simpa [nextAlt,radix_two_one] using packing_step (k:=k) (D:=2) (a:=0) (s:=1)
      (by decide) (by decide) (by simpa [samples] using (show 8≤k by omega))
  apply three_layers hB (by norm_num) (by norm_num)
    outer
    (Erdos142RealLayers.integer_transfer (by decide : 1<3) step)
  simpa only [radix_four_three,Nat.cast_ofNat] using
    Erdos142AlternatingTerminal.alternating (k:=k) (D:=4) (a:=3) (s:=3)
      (by decide) hk (by decide) (by decide)

theorem sixteen_endpoint {k : ℕ} (hk : 16≤k) :
    Bound k 4 (1/2:ℝ) (8*log (3/2)*log 3*log 11) :=
  sixteen_of_outer hk (by norm_num) (nine_transfer (by omega))

end Erdos142FoldResult
