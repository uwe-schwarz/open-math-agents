import Erdos142TorusBlock
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Area estimates for the polygonal torus block, using ordinary Lebesgue measure. -/

noncomputable section

namespace Erdos142Torus

open MeasureTheory Set

/-- The open trapezoid between two affine graphs. -/
def trapezoid (l r m b n c : ℝ) : Set Point :=
  regionBetween (fun x => m*x + b) (fun x => n*x + c) (Ioo l r)

theorem measurableSet_trapezoid (l r m b n c : ℝ) :
    MeasurableSet (trapezoid l r m b n c) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

theorem volume_trapezoid (l r m b n c : ℝ) (hlr : l ≤ r)
    (hord : ∀ x ∈ Ioo l r, m*x + b ≤ n*x + c) :
    volume (trapezoid l r m b n c) =
      ENNReal.ofReal (((n-m)*(r+l)/2 + (c-b))*(r-l)) := by
  have hcont (k t : ℝ) : Continuous (fun x : ℝ => k*x + t) := by fun_prop
  have hint (k t : ℝ) : IntegrableOn (fun x : ℝ => k*x + t) (Ioo l r) volume :=
    ((hcont k t).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [trapezoid, Measure.volume_eq_prod, volume_regionBetween_eq_integral (hint _ _) (hint _ _)
    measurableSet_Ioo hord, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlr]
  congr 1
  calc
    _ = ∫ x in l..r, ((n-m)*x + (c-b)) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous (fun x : ℝ => (n-m)*x)).intervalIntegrable ..)
        (by exact continuous_const.intervalIntegrable ..), intervalIntegral.integral_const_mul,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem volume_triangle (c : Point) (r : ℝ) (hr : 0 ≤ r) :
    volume {p | 0 < u c p ∧ 0 < v c p ∧ w c p < r} = ENNReal.ofReal (2*r^2/5) := by
  have crop : {p | 0 < u c p ∧ 0 < v c p ∧ w c p < r} =
      trapezoid (c.1-4*r/5) c.1 (-(9/4)) ((9/4)*c.1+c.2-r) (-1) (c.1+c.2) := by
    ext p
    change (0 < u c p ∧ 0 < v c p ∧ w c p < r) ↔ _
    simp only [u, v, w, primary, trapezoid, regionBetween, mem_ofPred_eq, mem_Ioo]
    constructor <;> intro h <;> grind [u, v, primary]
  rw [crop, volume_trapezoid]
  · congr 1
    ring
  · linarith
  · intro x hx
    obtain ⟨h, _⟩ := hx
    linarith

/-- Every new triangle has area exactly two fifths of the squared chart radius. -/
theorem volume_patch (c : Point) :
    volume {p | Patch c p} = ENNReal.ofReal (2*a^2/5) :=
  volume_triangle c a (by norm_num [a])

private theorem volume_vertical (x : ℝ) : volume {p : Point | p.1 = x} = 0 := by
  rw [show {p : Point | p.1 = x} = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) by ext p; simp]
  simp [Measure.volume_eq_prod ℝ ℝ]

private theorem volume_diagonal (s : ℝ) : volume {p : Point | p.1 + p.2 = s} = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have fiber (x : ℝ) : Prod.mk x ⁻¹' {p : Point | p.1 + p.2 = s} = {s - x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp [fiber]

theorem volume_collar_le (c : Point) :
    volume {p | Collar c p} ≤ ENNReal.ofReal (2*(a+gap)^2/5) := by
  let interior := {p | 0 < u c p ∧ 0 < v c p ∧ w c p < a+gap}
  have cover : {p | Collar c p} ⊆ (interior ∪ {p | p.1 = c.1}) ∪ {p | p.1+p.2 = primary c} := by
    intro p hp
    obtain ⟨hu,hv,hw⟩ := hp
    by_cases hx : 0 < u c p
    · by_cases hy : 0 < v c p
      · exact Or.inl (Or.inl ⟨hx,hy,hw⟩)
      · right
        dsimp [v,primary] at hv hy ⊢
        linarith
    · left; right
      dsimp [u] at hu hx ⊢
      linarith
  calc
    _ ≤ _ := measure_mono cover
    _ ≤ (volume interior + volume {p : Point | p.1 = c.1}) +
        volume {p : Point | p.1+p.2 = primary c} :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = _ := by rw [volume_vertical, volume_diagonal, add_zero, add_zero]
                exact volume_triangle c (a+gap) (by norm_num [a,gap])

private structure Cell where
  l : ℝ
  r : ℝ
  m : ℝ
  b : ℝ
  n : ℝ
  c : ℝ

private def Cell.region (s : Cell) := trapezoid s.l s.r s.m s.b s.n s.c
private def Cell.area (s : Cell) := ((s.n-s.m)*(s.r+s.l)/2 + (s.c-s.b))*(s.r-s.l)

/-- Vertical cuts through the three polygons, in order from left to right within each. -/
private def oldCells : Fin 7 → Cell := ![
  ⟨1/2, 13/20, -1, 13/20, -1, 23/20⟩,
  ⟨13/20, 1, 0, 0, -1, 23/20⟩,
  ⟨13/20+eps, 9/10, -1, 23/20+eps, 0, 1/2⟩,
  ⟨9/10, 1, -1, 23/20+eps, -1, 7/5⟩,
  ⟨1/4+eps/2, 7/20, -2, 3/2+eps, 0, 1⟩,
  ⟨7/20, 2/5, -1, 23/20+eps, 0, 1⟩,
  ⟨2/5, 1/2, -1, 23/20+eps, -1, 7/5⟩]

private theorem oldCells_volume (i : Fin 7) :
    volume (oldCells i).region = ENNReal.ofReal (oldCells i).area := by
  apply volume_trapezoid
  · fin_cases i <;> norm_num [oldCells, eps]
  · intro x hx
    obtain ⟨hl, hr⟩ := hx
    fin_cases i <;> norm_num [oldCells, eps] at * <;> linarith

private theorem oldCells_disjoint :
    Pairwise (fun i j => Disjoint (oldCells i).region (oldCells j).region) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨⟨hl, hr⟩, hb, ht⟩ := hi
  obtain ⟨⟨hl', hr'⟩, hb', ht'⟩ := hj
  fin_cases i <;> fin_cases j <;>
    norm_num [oldCells, eps] at * <;> linarith

private theorem oldCells_in (i : Fin 7) : (oldCells i).region ⊆ {p | OldE p} := by
  intro p hp
  obtain ⟨⟨hl, hr⟩, hb, ht⟩ := hp
  change OldE p
  unfold OldE
  fin_cases i
  all_goals norm_num [oldCells, primary, eps] at hl hr hb ht ⊢
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The source polygon still has the required area at the chosen positive separation. -/
theorem volume_oldE_lower : ENNReal.ofReal (7/24 - 1/2400 - eps) ≤ volume {p | OldE p} := by
  calc
    _ ≤ ENNReal.ofReal (∑ i, (oldCells i).area) := by
      apply ENNReal.ofReal_le_ofReal
      norm_num [Fin.sum_univ_succ, oldCells, Cell.area, eps]
    _ = ∑ i, ENNReal.ofReal (oldCells i).area := by
      apply ENNReal.ofReal_sum_of_nonneg
      intro i _
      fin_cases i <;> norm_num [oldCells, Cell.area, eps]
    _ = volume (⋃ i, (oldCells i).region) := by
      rw [measure_iUnion oldCells_disjoint (fun _ => measurableSet_trapezoid ..), tsum_fintype]
      simp only [oldCells_volume]
    _ ≤ _ := measure_mono (iUnion_subset oldCells_in)

theorem measurable_patch (c : Point) : MeasurableSet {p | Patch c p} := by
  have hcontU : Continuous (u c) := by unfold u; fun_prop
  have hcontV : Continuous (v c) := by unfold v primary; fun_prop
  have hcontW : Continuous (w c) := by unfold w; fun_prop
  change MeasurableSet ({p | 0 < u c p} ∩ ({p | 0 < v c p} ∩ {p | w c p < a}))
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) hcontU).measurableSet.inter
    ((isOpen_lt (continuous_const (y := (0:ℝ))) hcontV).measurableSet.inter
    (isOpen_lt hcontW (continuous_const (y := a))).measurableSet)

private theorem patch_separate {c d : Point}
    (hx : a ≤ |c.1-d.1| ∨ 2*a ≤ |primary c-primary d|) :
    Disjoint {p | Patch c p} {p | Patch d p} := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨hu,hv,hw⟩ := hp
  obtain ⟨hu',hv',hw'⟩ := hq
  dsimp [w, u, v] at *
  rcases hx with hx|hx <;> rw [le_abs] at hx <;> rcases hx with hx|hx <;> linarith

private theorem measurable_trimmed : MeasurableSet {p | Trimmed p} := by
  change MeasurableSet ({p | Patch C p} ∩ {p | Window C p})
  apply (measurable_patch C).inter
  have rewriteWindow : {p | Window C p} = ⋃ j : Fin meshSize,
      {p | layerMargin < a-layerSlope j*u C p-v C p ∧ 2*a < layerSlope j*(1/10+u C p-v C p)} := by
    ext p
    simp [Window]
  rw [rewriteWindow]
  apply MeasurableSet.iUnion
  intro j
  change MeasurableSet ({p | layerMargin < a-layerSlope j*u C p-v C p} ∩
    {p | 2*a < layerSlope j*(1/10+u C p-v C p)})
  apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> first | fun_prop | (unfold u v primary; fun_prop)

/-- Parameters of the quadratic sufficient condition for the mesh witness. -/
private def curveA : ℝ := a-layerMargin
private def curveB : ℝ := 1/10-2*(1/10)/meshSize
private def curveC : ℝ := a+layerMargin

/-- The tangency points, in the primary deficit coordinate, for successive horizontal strips. -/
private def tangencies : Fin 16 → ℝ := ![17/200,7/100,3/50,1/20,9/200,7/200,3/100,1/40,
  1/40,1/50,3/200,1/100,1/100,1/200,1/200,0]

private def tangentCell (i : Fin 16) : Cell :=
  let m := Grid.tangentSlope curveA curveB curveC (tangencies i)
  let b := Grid.tangentIntercept curveA curveB curveC (tangencies i)
  let right := min (((i.val:ℝ)+1)/160) (999/10000)
  ⟨1-right,1-i.val/160,1/m-1,9/10+1-1/m+b/m,-1,1+9/10⟩

set_option maxHeartbeats 1500000 in
private theorem tangentCell_in (i : Fin 16) : (tangentCell i).region ⊆ {p | Trimmed p} := by
  intro p hp
  obtain ⟨⟨lo,hi⟩,hb,ht⟩ := hp
  have data : 0 < u C p ∧ 0 < v C p ∧ w C p < a ∧ u C p-v C p ≤ 1/10 ∧
      0 < a-v C p-layerMargin ∧ u C p <
        Grid.tangentSlope curveA curveB curveC (tangencies i)*v C p+
        Grid.tangentIntercept curveA curveB curveC (tangencies i) := by
    fin_cases i <;>
      norm_num [tangentCell,tangencies,Grid.tangentSlope,Grid.tangentIntercept,curveA,curveB,curveC,
        layerMargin,a,meshSize,C,w,u,v,primary] at * <;> exact ⟨by linarith,by linarith,by linarith,
          by linarith,by linarith,by linarith⟩
  obtain ⟨hu,hv,hw,huW,head,linear⟩ := data
  have nonneg_z : 0 ≤ tangencies i := by fin_cases i <;> norm_num [tangencies]
  have curvature := Grid.tangent (A:=curveA) (B:=curveB) (C:=curveC)
    (by norm_num [curveA,curveB,curveC,a,layerMargin,meshSize])
    (by dsimp [curveC,a,layerMargin]; linarith : 0 < tangencies i+curveC)
    (by dsimp [curveC,a,layerMargin]; linarith : 0 < v C p+curveC) linear
  refine ⟨⟨hu,hv,hw⟩,Grid.window (n:=meshSize) (by decide) (by norm_num [a])
    (by norm_num) hu.le huW head ?_⟩
  dsimp [curveA,curveB,curveC] at curvature
  linarith only [curvature]

private theorem tangentCells_disjoint : Pairwise (fun i j => Disjoint (tangentCell i).region (tangentCell j).region) := by
  intro i j hne
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨⟨il,ir⟩,_,_⟩ := hi
  obtain ⟨⟨jl,jr⟩,_,_⟩ := hj
  dsimp [tangentCell] at il ir jl jr
  rcases lt_or_gt_of_ne hne with h|h
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith [min_le_left (((i.val:ℝ)+1)/160) (999/10000)]
  · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith [min_le_left (((j.val:ℝ)+1)/160) (999/10000)]

private theorem tangentCells_volume (i : Fin 16) : volume (tangentCell i).region = ENNReal.ofReal (tangentCell i).area := by
  apply volume_trapezoid
  · fin_cases i <;> norm_num [tangentCell]
  · intro x hx
    obtain ⟨hl,hr⟩ := hx
    fin_cases i <;> norm_num [tangentCell,tangencies,Grid.tangentSlope,Grid.tangentIntercept,
      curveA,curveB,curveC,meshSize,a,layerMargin] at * <;> linarith

private theorem trimmed_area : ENNReal.ofReal (3048/1000000:ℝ) ≤ volume {p | Trimmed p} := by
  calc
    _ ≤ ENNReal.ofReal (∑ i, (tangentCell i).area) := by
      apply ENNReal.ofReal_le_ofReal
      norm_num [Fin.sum_univ_succ,tangentCell,tangencies,Cell.area,Grid.tangentSlope,
        Grid.tangentIntercept,curveA,curveB,curveC,meshSize,a,layerMargin]
    _ = ∑ i, ENNReal.ofReal (tangentCell i).area := by
      apply ENNReal.ofReal_sum_of_nonneg
      intro i _
      fin_cases i <;> norm_num [tangentCell,tangencies,Cell.area,Grid.tangentSlope,
        Grid.tangentIntercept,curveA,curveB,curveC,meshSize,a,layerMargin]
    _ = volume (⋃ i, (tangentCell i).region) := by
      rw [measure_iUnion tangentCells_disjoint (fun _ => measurableSet_trapezoid ..),tsum_fintype]
      simp only [tangentCells_volume]
    _ ≤ _ := measure_mono (iUnion_subset tangentCell_in)

theorem volume_new :
    ENNReal.ofReal (4*a^2/5+3048/1000000) ≤ volume {p | New p} := by
  have hAD : Disjoint {p | Patch A p} {p | Patch D p} :=
    patch_separate (Or.inl (by norm_num [A,D,a]))
  have hAC : Disjoint {p | Patch A p} {p | Patch C p} :=
    patch_separate (Or.inr (by norm_num [A,C,primary,a]))
  have hDC : Disjoint {p | Patch D p} {p | Patch C p} :=
    patch_separate (Or.inl (by norm_num [D,C,a]))
  have sub : {p | Trimmed p} ⊆ {p | Patch C p} := fun _ h => h.1
  change _ ≤ volume ({p | Patch A p} ∪ ({p | Patch D p} ∪ {p | Trimmed p}))
  rw [measure_union (disjoint_union_right.mpr ⟨hAD,hAC.mono_right sub⟩)
      ((measurable_patch D).union measurable_trimmed),
    measure_union (hDC.mono_right sub) measurable_trimmed, volume_patch, volume_patch]
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl trimmed_area))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

private theorem retained_separate :
    Disjoint {p | OldE p ∧ Kept p} {p | New p} := by
  apply disjoint_left.mpr
  intro p hp hn
  obtain ⟨_, hOld, ha, hd⟩ := hp
  rcases hn with ⟨hu,hv,hw⟩ | ⟨hu,hv,hw⟩ | ⟨⟨hu,hv,hw⟩,_⟩
  · exact ha ⟨hu.le,hv.le, hw.trans_le (by norm_num [a,gap])⟩
  · exact hd ⟨hu.le,hv.le, hw.trans_le (by norm_num [a,gap])⟩
  · have hs : primary p ≤ 7/5 := by
      rcases hOld with o|o|o <;> grind
    dsimp [w,u,v,primary,C,a] at *
    linarith

/-- Certified improvement at the fixed numerical parameters, including the separation margins. -/
theorem volume_block_lower :
    ENNReal.ofReal (7/24 + 2628/1000000) ≤ volume Block := by
  let retained := {p | OldE p ∧ Kept p}
  have cover : {p | OldE p} ⊆ (retained ∪ {p | Collar A p}) ∪ {p | Collar D p} := by
    intro p hp
    by_cases ha : Collar A p
    · exact Or.inl (Or.inr ha)
    by_cases hd : Collar D p
    · exact Or.inr hd
    exact Or.inl (Or.inl ⟨hp,oldE_old hp,ha,hd⟩)
  let loss := 4*(a+gap)^2/5
  have cover_bound : volume {p | OldE p} ≤ volume retained + ENNReal.ofReal loss := by
    calc
      _ ≤ _ := measure_mono cover
      _ ≤ (volume retained + volume {p | Collar A p}) + volume {p | Collar D p} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (volume retained + ENNReal.ofReal (loss/2)) + ENNReal.ofReal (loss/2) :=
        by rw [show loss/2=2*(a+gap)^2/5 by dsimp [loss]; ring]
           exact
          add_le_add (add_le_add (le_refl (volume retained)) (volume_collar_le A)) (volume_collar_le D)
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by dsimp [loss]; positivity) (by dsimp [loss]; positivity)]
                  congr 2
                  ring
  have hret : ENNReal.ofReal (7/24 - 1/2400 - eps - loss) ≤ volume retained := by
    apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal loss) ENNReal.ofReal_ne_top).mp
    calc
      _ = ENNReal.ofReal (7/24 - 1/2400 - eps) := by
        rw [← ENNReal.ofReal_add (by norm_num [eps,loss,a,gap]) (by dsimp [loss]; positivity)]
        congr 1
        ring
      _ ≤ _ := volume_oldE_lower.trans cover_bound
  have meas : MeasurableSet {p | New p} :=
    (measurable_patch A).union ((measurable_patch D).union measurable_trimmed)
  change _ ≤ volume (retained ∪ {p | New p})
  rw [measure_union retained_separate meas]
  calc
    _ ≤ ENNReal.ofReal (7/24 - 1/2400 - eps-loss) + ENNReal.ofReal (4*a^2/5+3048/1000000) := by
      rw [← ENNReal.ofReal_add (by norm_num [eps,loss,a,gap]) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      norm_num [eps,loss,a,gap]
    _ ≤ _ := add_le_add hret volume_new

theorem measurable_block : MeasurableSet Block := by
  unfold Block Enlarged OldE Kept Old New Collar Patch w u v primary
  have negSet (P : Point → Prop) : {x | ¬ P x} = {x | P x}ᶜ := rfl
  simp only [ofPred_or, ofPred_and, negSet]
  repeat' first | apply MeasurableSet.union | apply MeasurableSet.inter | apply MeasurableSet.compl
  all_goals first | exact measurable_trimmed | apply measurableSet_lt <;> fun_prop | apply measurableSet_le <;> fun_prop

theorem block_unit : Block ⊆ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
  intro p hp
  change (0 ≤ p.1 ∧ p.1 < 1) ∧ 0 ≤ p.2 ∧ p.2 < 1
  rcases hp with ⟨_,held⟩ | hp
  · rcases held.1 with ⟨_,_,_,_,_⟩ | ⟨_,_,_,_,_⟩ | ⟨_,_,_,_,_⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rcases hp with hp|hp|⟨hp,_⟩ <;> obtain ⟨hu,hv,hw⟩ := hp <;>
      norm_num [A,D,C,w,u,v,primary,a] at * <;>
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem block_volume_real_lower : 7/24 + 2628/1000000 ≤ volume.real Block := by
  have hfin : volume Block ≠ ⊤ := by
    apply lt_top_iff_ne_top.mp
    exact (measure_mono block_unit).trans_lt (by simp [Measure.volume_eq_prod ℝ ℝ])
  simpa only [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7/24 + 2628/1000000)] using
    ENNReal.toReal_mono hfin volume_block_lower

end Erdos142Torus
