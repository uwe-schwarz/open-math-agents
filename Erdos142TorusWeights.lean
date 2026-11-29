import Erdos142TorusDefs
import Erdos142TorusLayers
import Mathlib.Tactic

/-! The convex potential associated to an ordered family of weighted affine scores. -/

namespace Erdos142Torus

attribute [local irreducible] Layers.envelope

def Center (p : Point) : Prop := p = A ∨ p = D ∨ p = C

noncomputable def chartScore (c p : Point) : ℝ :=
  Layers.envelope layerSlope layerScale a (u c p) (v c p)

noncomputable def energy (B : ℝ) (c p : Point) : ℝ :=
  (2*B+16)*(1+chartScore c p)

noncomputable def weight (B : ℝ) (c p : Point) : ℝ :=
  energy B c p + 2*((u c p)^2+(v c p-u c p)^2)

private theorem layer_facts (i : Fin meshSize) :
    5/4 ≤ layerSlope i ∧ 1000000 ≤ layerScale i ∧ layerScale i ≤ 1000000^meshSize := by
  refine ⟨?_,Grid.scale_bounds (by norm_num) i⟩
  have h := Grid.slope_ge (a:=a) (by norm_num [a]) (W:=1/10) (by norm_num) i
  norm_num [a] at h
  exact h

private theorem score_positive {c p : Point} (h : Patch c p) : 0 < chartScore c p := by
  let last : Fin meshSize := ⟨9999,by decide⟩
  have term := Layers.term_le layerSlope layerScale a (u c p) (v c p) last
  have exactSlope : layerSlope last = 5/4 := by norm_num [layerSlope,Grid.slope,Grid.radius,last,meshSize,a]
  have bound := h.2.2
  simp only [Layers.value,exactSlope] at term
  unfold w at bound
  have positive := mul_pos (show 0 < layerScale last by linarith [(layer_facts last).2.1])
    (show 0 < a-(5/4)*u c p-v c p by linarith)
  change 0 < Layers.envelope layerSlope layerScale a (u c p) (v c p)
  exact positive.trans_le term

theorem score_upper {c p : Point} (h : Patch c p) : chartScore c p ≤ 1000000^meshSize*a := by
  unfold chartScore Layers.envelope
  apply max_le (by unfold a; positivity)
  apply Finset.sup'_le
  intro i _
  obtain ⟨hs,hm,hi⟩ := layer_facts i
  have lo : 0 ≤ layerSlope i*u c p := mul_nonneg (by linarith) h.1.le
  exact (mul_le_mul_of_nonneg_left (show a-layerSlope i*u c p-v c p ≤ a by linarith [h.2.1])
    (by linarith : 0 ≤ layerScale i)).trans (mul_le_mul_of_nonneg_right hi (by norm_num [a]))

theorem weight_high {B : ℝ} (hB : 0 ≤ B) {c p : Point} (hp : Patch c p) :
    2*B+16 ≤ weight B c p := by
  unfold weight energy
  nlinarith [mul_nonneg (show 0 ≤ 2*B+16 by linarith) (score_positive hp).le,
    sq_nonneg (u c p),sq_nonneg (v c p-u c p)]

theorem score_collar {c d p y q : Point} (hy : Patch d y)
    (hu : u c p+u c q=2*u d y) (hv : v c p+v c q=2*v d y)
    (hq : 0 ≤ u c q) (far : a+gap ≤ w c q) :
    2*chartScore d y+3 ≤ chartScore c p := by
  change 2*Layers.envelope layerSlope layerScale a (u d y) (v d y)+3 ≤ _
  apply Layers.collar layerSlope layerScale (a:=a) hu hv (score_positive hy)
  intro i
  obtain ⟨hs,hm,_⟩ := layer_facts i
  unfold w at far
  have h := mul_le_mul_of_nonneg_right hs hq
  have score := mul_le_mul_of_nonneg_left (show a-layerSlope i*u c q-v c q ≤ -gap by linarith)
    (by linarith : 0 ≤ layerScale i)
  unfold Layers.value
  norm_num [a,gap] at score hm ⊢
  linarith

theorem score_seam {c d p y : Point} (hy : Patch d y) (hx : Window c p)
    (wrap : 1/10+u c p-v c p ≤ 2*(u d y-v d y)) :
    2*chartScore d y+3 ≤ chartScore c p := by
  obtain ⟨j,interior,crossing⟩ := hx
  have sn (i) : 0 ≤ layerSlope i := by linarith [(layer_facts i).1]
  have mn (i) : 0 ≤ layerScale i := by linarith [(layer_facts i).2.1]
  apply Layers.seam layerSlope layerScale j _ sn mn hy.1.le hy.2.1.le interior.le
  · have h := mul_le_mul_of_nonneg_left wrap (sn j)
    nlinarith [mul_nonneg (sn j) hy.2.1.le]
  · norm_num [layerMargin]; linarith [(layer_facts j).2.1]
  · intro i hi
    have step := Grid.scale_step (H:=(1000000:ℝ)) (by norm_num) hi
    change 1000000*layerScale i ≤ layerScale j at step
    norm_num [a,layerMargin]
    linarith [(layer_facts i).2.1]
  · exact Grid.slope_antitone (by norm_num [a]) (by norm_num)

private theorem square_bounds {c p : Point} (h : Patch c p) :
    (u c p)^2 ≤ 1 ∧ (v c p-u c p)^2 ≤ 1 := by
  obtain ⟨hu,hv,hw⟩ := h
  unfold w a at hw
  constructor
  · nlinarith [mul_nonneg hu.le (show 0 ≤ 1-u c p by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1+v c p-u c p by linarith)
      (show 0 ≤ 1-(v c p-u c p) by linarith)]

theorem mixed_weight {B : ℝ} (hB : 0 ≤ B) {p y cp cy : Point}
    (hy : Patch cy y) (h : 2*chartScore cy y+3 ≤ chartScore cp p) :
    2*weight B cy y+2 ≤ weight B cp p := by
  have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2*B+16)
  obtain ⟨hu,hv⟩ := square_bounds hy
  unfold weight energy
  nlinarith [sq_nonneg (u cp p),sq_nonneg (v cp p-u cp p)]

theorem same_chart_weight {B : ℝ} (hB : 0 ≤ B) {c d x y z : Point}
    (hu : u c x+u c z=2*u d y) (hv : v c x+v c z=2*v d y) :
    2*weight B d y+(x.1-z.1)^2+(x.2-z.2)^2 ≤ weight B c x+weight B c z := by
  have he : 2*chartScore d y ≤ chartScore c x+chartScore c z := Layers.midpoint layerSlope layerScale hu hv
  have hh := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2*B+16)
  have hq : 2*((u c x)^2+(v c x-u c x)^2) + 2*((u c z)^2+(v c z-u c z)^2)
      = 4*((u d y)^2+(v d y-u d y)^2)+(x.1-z.1)^2+(x.2-z.2)^2 := by
    have h1 : u d y = (u c x+u c z)/2 := by linarith
    have h2 : v d y = (v c x+v c z)/2 := by linarith
    rw [h1,h2]
    unfold u v primary
    ring
  unfold weight energy
  nlinarith

end Erdos142Torus
