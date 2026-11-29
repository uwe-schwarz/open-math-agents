import Erdos142TorusContact
import Erdos142TorusMixed
import Erdos142TorusNew

/-! Extending a bounded potential across the three new patches. -/

namespace Erdos142Torus

noncomputable def extendWeight (f : Point → ℝ) (B : ℝ) (p : Point) : ℝ := by
  classical
  exact if Patch A p then weight B A p else if Patch D p then weight B D p
    else if Trimmed p then weight B C p else f p

def Enlarged (base : Point → Prop) (p : Point) : Prop := (base p ∧ Kept p) ∨ New p

private def Cases (f : Point → ℝ) (B : ℝ) (base : Point → Prop) (p : Point) :=
  (base p ∧ Kept p ∧ extendWeight f B p = f p) ∨
    ∃ c, Center c ∧ Patch c p ∧ (c=C → Window c p) ∧ extendWeight f B p = weight B c p

private theorem cases_of_mem {f : Point → ℝ} {B : ℝ} {base : Point → Prop} {p : Point}
    (hp : Enlarged base p) : Cases f B base p := by
  classical
  unfold Cases extendWeight
  split_ifs with ha hd hc
  · exact Or.inr ⟨A, Or.inl rfl, ha, by norm_num [A,C], rfl⟩
  · exact Or.inr ⟨D, Or.inr (Or.inl rfl), hd, by norm_num [D,C], rfl⟩
  · exact Or.inr ⟨C, Or.inr (Or.inr rfl), hc.1, fun _ => hc.2, rfl⟩
  · rcases hp with h|h
    · exact Or.inl ⟨h.1,h.2,rfl⟩
    · exact (h.elim ha (fun v => v.elim hd hc)).elim

private theorem new_of_patch {c p : Point} (hc : Center c) (hp : Patch c p) (cut : c=C → Window c p) : New p := by
  rcases hc with rfl|rfl|rfl
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr ⟨hp,cut rfl⟩)

private theorem box_of_kept {p : Point} (hp : Kept p) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp.1 with h|h|h <;> grind

private theorem box_of_chart {c p : Point} (hc : Center c) (hp : Patch c p) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp with ⟨hu,hv,hw⟩
  rcases hc with h|h|h <;> subst c <;>
    norm_num [A,D,C,w,u,v,primary,a] at * <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem distance_le_two {x z : Point}
    (hx : 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1)
    (hz : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) :
    (x.1-z.1)^2+(x.2-z.2)^2 ≤ 2 := by
  have h1 := mul_nonneg (show 0 ≤ 1+(x.1-z.1) by grind) (show 0 ≤ 1-(x.1-z.1) by grind)
  have h2 := mul_nonneg (show 0 ≤ 1+(x.2-z.2) by grind) (show 0 ≤ 1-(x.2-z.2) by grind)
  nlinarith

private theorem mid_swap {x y z : Point} (hm : Mid x y z) : Mid z y x := by
  simpa [Mid, add_comm z.1 x.1, add_comm z.2 x.2] using hm

private theorem mixed_score {c d p y q : Point} (hc : Center c) (hd : Center d)
    (hp : Patch c p) (hy : Patch d y) (cut : c=C → Window c p) (hq : Kept q)
    (hm : Mid p y q) : 2*chartScore d y+3 ≤ chartScore c p := by
  rcases mixed_geometry hc hd hp hy hq hm with ⟨hu,hv,uq,far⟩|⟨cx,wrap⟩
  · exact score_collar hy hu hv uq far
  · exact score_seam hy (cut cx) wrap

theorem extended_gap {B : ℝ} (Bpos : 0 ≤ B) {f : Point → ℝ} {base : Point → Prop}
    (bound : ∀ p, base p → 0 ≤ f p ∧ f p ≤ B)
    (old_gap : ∀ x y z, base x → base y → base z → Mid x y z →
      2*f y+(x.1-z.1)^2+(x.2-z.2)^2 ≤ f x+f z)
    {x y z : Point} (hx : Enlarged base x) (hy : Enlarged base y)
    (hz : Enlarged base z) (hm : Mid x y z) :
    2*extendWeight f B y+(x.1-z.1)^2+(x.2-z.2)^2 ≤ extendWeight f B x+extendWeight f B z := by
  rcases cases_of_mem (f := f) (B := B) hx with ⟨bx,kx,ex⟩|⟨X,cx,px,sx,ex⟩ <;>
    rcases cases_of_mem (f := f) (B := B) hy with ⟨by',ky,ey⟩|⟨Y,cy,py,sy,ey⟩ <;>
    rcases cases_of_mem (f := f) (B := B) hz with ⟨bz,kz,ez⟩|⟨Z,cz,pz,sz,ez⟩ <;>
    rw [ex,ey,ez]
  · exact old_gap _ _ _ bx by' bz hm
  · linarith [(bound x bx).1,(bound y by').2,weight_high Bpos pz,
      distance_le_two (box_of_kept kx) (box_of_chart cz pz)]
  · exact (no_old_old_new kx (new_of_patch cy py sy) kz hm).elim
  · have h := mixed_score cz cy pz py sz kx (mid_swap hm)
    linarith [mixed_weight Bpos py h,
      (bound x bx).1,distance_le_two (box_of_kept kx) (box_of_chart cz pz)]
  · linarith [(bound z bz).1,(bound y by').2,weight_high Bpos px,
      distance_le_two (box_of_chart cx px) (box_of_kept kz)]
  · linarith [(bound y by').2,weight_high Bpos px,weight_high Bpos pz,
      distance_le_two (box_of_chart cx px) (box_of_chart cz pz)]
  · have h := mixed_score cx cy px py sx kz hm
    linarith [mixed_weight Bpos py h,
      (bound z bz).1,distance_le_two (box_of_chart cx px) (box_of_kept kz)]
  · obtain ⟨rfl,hu,hv⟩ := new_charts cx cy cz px py pz hm
    exact same_chart_weight Bpos hu hv

end Erdos142Torus
