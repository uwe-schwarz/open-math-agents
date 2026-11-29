import Erdos142SixteenLift
import Erdos142SixteenBands
import Erdos142CellAffine
import Erdos142FoldResult

/-! Integer lower bounds from a bounded lift of a circle character. -/

noncomputable section
namespace Erdos142LiftResult
open Finset Erdos142General Erdos142RealLayers Erdos142FlexibleRadix Erdos142SlabResult
open Erdos142SixteenLift Erdos142CellRectifier

theorem of_certificate {L k M K q : ℕ} {J : Finset ℕ} {b : ℕ→ℕ} {B : ℝ}
    (hL : 3≤L) (hk : L≤k) (hq : 0<q) (hM : 0<M) (sub : J⊆range q)
    (cap : ∀i∈J, b i≤K) (cert : Erdos142LiftGrid.Certificate L q M J b)
    (hB : 0≤B) (hv : 1≤B*((J.card:ℝ)/q)) :
    Transfer (APFree k) (Admits k 2 0) B (4*(M+K)^2) 0 := by
  have base := Erdos142CellAffine.lift b (by omega : 2≤L) hq sub cap cert
  have lifted := base.extend hL hk
  have t := Erdos142LiftPacking.transfer (by omega : 3≤k) hM (measurable q J)
    (subset_unit hq sub) lifted hB (by rwa [volume_real hq J])
  simpa only [←Nat.cast_add,Nat.ceil_natCast] using t

theorem sixteen_seven_tenths {k : ℕ} (hk : 16≤k) :
    Bound k 4 (1/2:ℝ) (8*Real.log (10/7)*Real.log 3*Real.log 11) := by
  apply Erdos142FoldResult.sixteen_of_outer hk (by norm_num)
  apply of_certificate (K:=5) (by decide) hk (by decide) (by decide) (by decide)
    (by decide) certified (by norm_num)
  have card : cells.card=28 := by decide
  norm_num [card]

theorem band_transfer {k : ℕ} (hk : 16≤k) :
    Transfer (APFree k) (Admits k 2 0) (700/503) (4*(6+5)^2) 0 := by
  apply of_certificate (K:=5) (by decide) hk (by decide) (by decide)
    Erdos142SixteenBands.subset_cells (fun i _ => Erdos142SixteenBands.tag_bound i)
    Erdos142SixteenBands.certified (by norm_num)
  norm_num [Erdos142SixteenBands.card_cells]

theorem sixteen_bands {k : ℕ} (hk : 16≤k) :
    Bound k 4 (1/2:ℝ) (8*Real.log (700/503)*Real.log 3*Real.log 11) :=
  Erdos142FoldResult.sixteen_of_outer hk (by norm_num) (band_transfer hk)

theorem every_length_above_sixteen {k : ℕ} (hk : 16≤k) :
    let n := Nat.clog 2 k-2
    Bound k (n+2) (1/2:ℝ) (2*Real.log (700/503)*Erdos142MultiAsymptotic.weight
      (Erdos142FlexibleResult.radices (fun _ => 0) 1 n)) := by
  simpa only [Nat.cast_zero,sub_zero] using
    ordinary_every_length (by omega : 5≤k) (by norm_num) (band_transfer hk)

end Erdos142LiftResult
