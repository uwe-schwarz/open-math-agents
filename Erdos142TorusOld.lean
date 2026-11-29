import Erdos142TorusDefs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The potential on the shifted torus polygons

This verifies the midpoint inequality for the shifted polygonal parameters used in
the patch, following Proposition 2.2 and Section 4 of *Improving Behrend's
construction* by Elsholtz, Hunter, Proske and Sauermann.
-/

noncomputable section
namespace Erdos142Torus

def foldHalf (t : ℝ) : ℝ := if t < 1 / 2 then t else t - 1 / 2
def fOld (p : Point) : ℝ := 24 / eps ^ 2 * primary p ^ 2 + 6 * foldHalf p.1 ^ 2

theorem measurable_fOld : Measurable fOld := by
  have hf : Measurable foldHalf :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_id (measurable_id.sub measurable_const)
  unfold fOld primary
  fun_prop

theorem oldE_old {p : Point} (hp : OldE p) : Old p := by
  rcases hp with h | h | h
  · exact Or.inl h
  · obtain ⟨a,b,c,d,e,f⟩ := h
    exact Or.inr (Or.inl ⟨a,b,c,d,by dsimp [eps] at e; linarith,f⟩)
  · obtain ⟨a,b,c,d,e,f,g⟩ := h
    exact Or.inr (Or.inr ⟨a,b,c,d,by dsimp [eps] at e; linarith,f,by dsimp [eps] at g; linarith⟩)

private theorem boundsE {p : Point} (hp : OldE p) :
    0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
    13/20 < primary p ∧ primary p ≤ 7/5 ∧ 1 / 4 ≤ p.1 := by
  rcases oldE_old hp with h | h | h
  all_goals obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  all_goals exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem foldHalf_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    0 ≤ foldHalf t ∧ foldHalf t ≤ 1 / 2 := by
  unfold foldHalf
  split <;> constructor <;> linarith

theorem fOld_bounds {p : Point} (hp : OldE p) : 0 ≤ fOld p ∧ fOld p ≤ 100 / eps ^ 2 := by
  obtain ⟨h₀,h₁,_,_,hs,hs',_⟩ := boundsE hp
  obtain ⟨h,h'⟩ := foldHalf_bounds h₀ h₁
  have hs₂ : primary p ^ 2 ≤ (7/5 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 7/5 - primary p) (by linarith : 0 ≤ 7/5 + primary p)]
  have hg₂ : foldHalf p.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2 - foldHalf p.1) (by linarith : 0 ≤ 1/2 + foldHalf p.1)]
  norm_num [fOld,eps]
  constructor
  · positivity
  · linarith

private theorem horizontal_of_low {p : Point} (hp : OldE p) (hs : primary p ≤ 23/20) :
    1/2 ≤ p.1 := by
  rcases hp with h | h | h <;> obtain ⟨h₁, _, _, _, h₅, _⟩ := h
  all_goals first | exact h₁ | dsimp [eps] at h₅; linarith

private theorem primary_of_quadrant {p : Point} (hp : OldE p)
    (hh : 1/2 ≤ p.1) (hv : 1/2 ≤ p.2) : primary p ≤ 23/20 := by
  rcases hp with h | h | h <;> obtain ⟨h₁, h₂, _, h₄, _, h₆⟩ := h <;> linarith

private theorem carry_cases {a b d : ℝ} {i : ℤ}
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hd : 0 ≤ d) (hd' : d < 1) (h : a + d = 2*b + i) : i = -1 ∨ i = 0 ∨ i = 1 := by
  have h₁ : (-2 : ℝ) < i := by linarith
  have h₂ : (i : ℝ) < 2 := by linarith
  norm_cast at h₁ h₂
  omega

private theorem primary_mid {x y z : Point} (hx : OldE x) (hy : OldE y)
    (hz : OldE z) (hm : Mid x y z) :
    primary x + primary z = 2 * primary y ∨ primary x + primary z = 2 * primary y + 1 := by
  obtain ⟨xa,xb,xc,xd,xs,xs',_⟩ := boundsE hx
  obtain ⟨ya,yb,yc,yd,ys,ys',_⟩ := boundsE hy
  obtain ⟨za,zb,zc,zd,zs,zs',_⟩ := boundsE hz
  obtain ⟨i,j,hi,hj⟩ := hm
  have hsum : primary x + primary z = 2 * primary y + ((i+j : ℤ):ℝ) := by
    dsimp [primary]; push_cast; linarith
  have lo : (-2:ℝ) < ((i+j : ℤ):ℝ) := by linarith
  have upper : ((i+j : ℤ):ℝ) < 2 := by linarith
  norm_cast at lo upper
  have cases : i+j = -1 ∨ i+j = 0 ∨ i+j = 1 := by omega
  rcases cases with h | h | h <;> rw [h] at hsum <;> norm_num at hsum
  · have xl := horizontal_of_low hx (by linarith)
    have zl := horizontal_of_low hz (by linarith)
    have ic := carry_cases xa xb ya yb za zb hi
    have jc := carry_cases xc xd yc yd zc zd hj
    have iz : i = 0 := by
      have iNN : (0:ℝ) ≤ i := by
        rcases ic with rfl | rfl | rfl <;> norm_num at *; linarith
      norm_cast at iNN
      omega
    have jm : j = -1 := by omega
    subst i; subst j
    norm_num at hi hj
    have ys₁ := primary_of_quadrant hy (by linarith) (by linarith)
    linarith
  · exact Or.inl hsum
  · exact Or.inr hsum

private theorem same_side {x z : Point} (hx : OldE x) (hz : OldE z)
    (lo : -eps < primary x - primary z) (hi : primary x - primary z < eps) :
    (x.1 < 1/2 ∧ z.1 < 1/2) ∨ 1 ≤ x.1 + z.1 := by
  by_cases h : x.1 < 1/2 ∧ z.1 < 1/2
  · exact Or.inl h
  · right
    push Not at h
    rcases hx with hx | hx | hx <;> rcases hz with hz | hz | hz
    all_goals obtain ⟨x₁,x₂,x₃,x₄,x₅,x₆⟩ := hx; obtain ⟨z₁,z₂,z₃,z₄,z₅,z₆⟩ := hz
    all_goals dsimp [primary] at *
    all_goals first | linarith | exact (not_le_of_gt z₂ (h x₂)).elim

private theorem fold_mid {t y : ℝ} {i : ℤ} (ht : 0 ≤ t) (ht' : t < 1)
    (hy : 0 ≤ y) (hy' : y < 1) (h : 2*t = 2*y+i) : foldHalf t = foldHalf y := by
  have hc := carry_cases ht ht' hy hy' ht ht' (by linarith : t+t = 2*y+i)
  rcases hc with rfl | rfl | rfl <;> norm_num at h
  all_goals unfold foldHalf; split <;> split <;> linarith

private theorem fold_square {p : Point} (hp : OldE p) : (p.1 - 1/2)^2 ≤ foldHalf p.1 ^ 2 := by
  have hp' := (boundsE hp).2.2.2.2.2.2
  unfold foldHalf
  split <;> nlinarith

private theorem fold_control {x y z : Point} (hx : OldE x) (hy : OldE y)
    (hz : OldE z) (hm : Mid x y z) (lo : -eps < primary x - primary z)
    (hi : primary x - primary z < eps) :
    2 * foldHalf y.1 ^ 2 + (x.1 - z.1)^2 / 2 ≤ foldHalf x.1 ^ 2 + foldHalf z.1 ^ 2 := by
  obtain ⟨xa,xb,_,_,_,_,_⟩ := boundsE hx
  obtain ⟨ya,yb,_,_,_,_,_⟩ := boundsE hy
  obtain ⟨za,zb,_,_,_,_,_⟩ := boundsE hz
  obtain ⟨i,j,hh,_⟩ := hm
  have fm := fold_mid (by linarith : 0 ≤ (x.1+z.1)/2) (by linarith) ya yb
    (by linarith : 2*((x.1+z.1)/2) = 2*y.1+i)
  rw [← fm]
  rcases same_side hx hz lo hi with ⟨h₁,h₂⟩ | h
  · simp only [foldHalf, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (show (x.1+z.1)/2 < 1/2 by linarith)]
    nlinarith
  · rw [foldHalf, ite_eq_right (by linarith)]
    nlinarith only [fold_square hx, fold_square hz]

private theorem dist_bound {x z : Point} (hx : OldE x) (hz : OldE z) :
    (x.1-z.1)^2 + (x.2-z.2)^2 ≤ 2 := by
  obtain ⟨xa,xb,xc,xd,_,_,_⟩ := boundsE hx
  obtain ⟨za,zb,zc,zd,_,_,_⟩ := boundsE hz
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(x.1-z.1)) (by linarith : 0 ≤ 1+(x.1-z.1)),
    mul_nonneg (by linarith : 0 ≤ 1-(x.2-z.2)) (by linarith : 0 ≤ 1+(x.2-z.2))]

theorem fOld_gap {x y z : Point} (hx : OldE x) (hy : OldE y) (hz : OldE z)
    (hm : Mid x y z) :
    2*fOld y + (x.1-z.1)^2 + (x.2-z.2)^2 ≤ fOld x + fOld z := by
  have large (h : eps^2 / 2 ≤ primary x ^ 2 + primary z ^ 2 - 2*primary y ^ 2) :
      2*fOld y + (x.1-z.1)^2 + (x.2-z.2)^2 ≤ fOld x + fOld z := by
    obtain ⟨ya,yb,_,_,_,_,_⟩ := boundsE hy
    obtain ⟨g,g'⟩ := foldHalf_bounds ya yb
    have hg : foldHalf y.1 ^ 2 ≤ (1/2 : ℝ)^2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2 - foldHalf y.1) (by linarith : 0 ≤ 1/2 + foldHalf y.1)]
    norm_num [fOld,eps] at h ⊢
    linarith only [h,hg,dist_bound hx hz,sq_nonneg (foldHalf x.1),sq_nonneg (foldHalf z.1)]
  rcases primary_mid hx hy hz hm with hn | hn
  · have hy' : primary y = (primary x + primary z) / 2 := by linarith
    have hid : primary x ^ 2 + primary z ^ 2 - 2*primary y ^ 2 =
        (primary x-primary z)^2 / 2 := by rw [hy']; ring
    by_cases h : -eps < primary x-primary z ∧ primary x-primary z < eps
    · have hg := fold_control hx hy hz hm h.1 h.2
      have diff : x.2-z.2 = (primary x-primary z) - (x.1-z.1) := by dsimp [primary]; ring
      rw [diff]
      norm_num [fOld,eps]
      nlinarith only [hid, hg,
        sq_nonneg ((primary x-primary z)+(x.1-z.1)),sq_nonneg (primary x-primary z)]
    · apply large
      rw [hid]
      push Not at h
      by_cases hh : -eps < primary x-primary z
      · have hh' := h hh
        have he : 0 ≤ eps := by norm_num [eps]
        nlinarith [mul_nonneg (by linarith : 0 ≤ (primary x-primary z)-eps)
          (by linarith : 0 ≤ (primary x-primary z)+eps)]
      · have he : 0 ≤ eps := by norm_num [eps]
        nlinarith [mul_nonneg (by linarith : 0 ≤ -(primary x-primary z)-eps)
          (by linarith : 0 ≤ -(primary x-primary z)+eps)]
  · apply large
    have hy' : primary y = (primary x + primary z - 1) / 2 := by linarith
    have ypos := (boundsE hy).2.2.2.2.1
    rw [hy'] at ypos ⊢
    norm_num [eps]
    nlinarith [sq_nonneg (primary x-primary z)]

end Erdos142Torus
