import Erdos142TorusExtension
import Erdos142TorusOld

namespace Erdos142Torus

noncomputable def oldBound : ℝ := 100 / eps^2
noncomputable def blockWeight : Point → ℝ := extendWeight fOld oldBound
def Block : Set Point := {p | Enlarged OldE p}
noncomputable def blockBound : ℝ := (2*oldBound+16)*(1+1000000^meshSize/8)+4

theorem block_gap {x y z : Point} (hx : x ∈ Block) (hy : y ∈ Block) (hz : z ∈ Block)
    (hm : Mid x y z) :
    2*blockWeight y + (x.1-z.1)^2 + (x.2-z.2)^2 ≤ blockWeight x + blockWeight z := by
  exact extended_gap (by positivity)
    (fun _ h => fOld_bounds h) (fun _ _ _ => fOld_gap) hx hy hz hm

private theorem patch_bounds {p c : Point} (h : Patch c p) :
    0 ≤ weight oldBound c p ∧ weight oldBound c p ≤ blockBound := by
  have hb : 0 ≤ oldBound := by unfold oldBound; positivity
  have hhigh := weight_high hb h
  have upper := score_upper h
  have bound := mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ 2*oldBound+16)
  obtain ⟨hu,hv,hw⟩ := h
  unfold w a at hw
  have hu2 : (u c p)^2 ≤ 1 := by nlinarith [mul_nonneg hu.le (show 0 ≤ 1-u c p by linarith)]
  have hv2 : (v c p-u c p)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + (v c p-u c p) by linarith)
      (show 0 ≤ 1 - (v c p-u c p) by linarith)]
  constructor
  · linarith
  · unfold weight energy blockBound
    unfold a at bound
    nlinarith only [bound,hu2,hv2]

theorem block_bounds {p : Point} (h : p ∈ Block) :
    0 ≤ blockWeight p ∧ blockWeight p ≤ blockBound := by
  classical
  unfold blockWeight extendWeight
  split_ifs with ha hd hc
  · exact patch_bounds ha
  · exact patch_bounds hd
  · exact patch_bounds hc.1
  · obtain ⟨hp,_⟩ := h.resolve_right (fun v => v.elim ha (fun q => q.elim hd hc))
    obtain ⟨lo,hi⟩ := fOld_bounds hp
    refine ⟨lo,hi.trans ?_⟩
    change oldBound ≤ blockBound
    have hb : 0 ≤ oldBound := by unfold oldBound; positivity
    unfold blockBound
    have big : (0:ℝ) ≤ 1000000^meshSize/8 := by positivity
    nlinarith only [hb,mul_nonneg (show 0 ≤ 2*oldBound+16 by linarith) big]

end Erdos142Torus
