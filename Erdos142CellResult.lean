import Erdos142CellRectifier
import Erdos142SixteenGrid
import Erdos142FoldResult

/-! Integer progression bounds obtained by folding a finite union of circle cells. -/

noncomputable section
namespace Erdos142CellResult
open Finset Erdos142General Erdos142RealLayers Erdos142FlexibleRadix Erdos142FlexibleResult
open Erdos142FoldResult Erdos142CellRectifier Erdos142SlabResult

theorem transfer {L k M t : ℕ} {J : Finset ℕ} {B : ℝ}
    (hL : 3≤L) (hk : L≤k) (hM : 0<M) (ht : 0<t) (sub : J⊆range (M*t))
    (cert : Erdos142FlexGrid.Certificate L M t J) (hB : 0≤B)
    (hv : 1≤B*((J.card:ℝ)/(M*t:ℕ))) :
    Transfer (APFree k) (Admits k 2 0) B 4 0 := by
  have hq := Nat.mul_pos hM ht
  apply Erdos142QuadraticResult.synchronized_transfer (by omega)
  apply Erdos142SyncPacking.eventually_rectified (by omega) hM
    (mask (M*t) J) (measurable _ _) (subset_unit hq sub)
    (Erdos142ExtendRectification.extend hL hk (rectifies (by omega) hM ht sub cert)) B hB
  rwa [volume_real hq J]

theorem sixteen_transfer {k : ℕ} (hk : 16≤k) :
    Transfer (APFree k) (Admits k 2 0) (42/29) 4 0 := by
  apply transfer (by decide) hk (by decide) (by decide) (by decide)
    Erdos142FlexGrid.sixteen (by norm_num)
  have card : Erdos142FlexGrid.sixteenCells.toFinset.card=29 := by decide
  norm_num [card]

theorem sixteen_endpoint {k : ℕ} (hk : 16≤k) :
    Bound k 4 (1/2:ℝ) (8*Real.log (42/29)*Real.log 3*Real.log 11) :=
  sixteen_of_outer hk (by norm_num) (sixteen_transfer hk)

end Erdos142CellResult
