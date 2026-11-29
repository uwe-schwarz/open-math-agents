import Mathlib

/-! A two-interval mask and a four-term progression potential on the circle. -/

namespace Erdos142FourMask

def Low (x : ℝ) : Prop := 0 ≤ x ∧ x < 1/3
def High (x : ℝ) : Prop := 5/9 ≤ x ∧ x < 7/9
def Mem (x : ℝ) : Prop := Low x ∨ High x

noncomputable def tag (x : ℝ) : ℝ := if x < 1/3 then 0 else 1
noncomputable def fold (x : ℝ) : ℝ := x - tag x / 2
noncomputable def weight (x : ℝ) : ℝ := (fold x)^2 + 2*tag x

private theorem describe {x : ℝ} (hx : Mem x) :
    (0 ≤ x ∧ x < 1/3 ∧ tag x = 0) ∨ (5/9 ≤ x ∧ x < 7/9 ∧ tag x = 1) := by
  rcases hx with h | h
  · exact Or.inl ⟨h.1,h.2,by unfold tag; exact ite_eq_left h.2⟩
  · exact Or.inr ⟨h.1,h.2,by unfold tag; exact ite_eq_right (by linarith [h.1])⟩

theorem bounds {x : ℝ} (hx : Mem x) : 0 ≤ weight x ∧ weight x ≤ 3 := by
  rcases describe hx with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
    simp only [weight,fold,h₃] <;>
    constructor <;> nlinarith [sq_nonneg (x-1/2), sq_nonneg x, mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ 1-x)]

private theorem unit {x : ℝ} (hx : Mem x) : 0 ≤ x ∧ x < 1 := by
  rcases describe hx with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ <;> constructor <;> linarith

private theorem carry_bound {x y z : ℝ} {u : ℤ} (hx : Mem x) (hy : Mem y) (hz : Mem z)
    (hu : x+z-2*y=u) : -1 ≤ u ∧ u ≤ 1 := by
  obtain ⟨hx₁,hx₂⟩ := unit hx
  obtain ⟨hy₁,hy₂⟩ := unit hy
  obtain ⟨hz₁,hz₂⟩ := unit hz
  have lo : (-2:ℝ) < u := by linarith
  have hi : (u:ℝ) < 2 := by linarith
  have : (-2:ℤ)<u := by exact_mod_cast lo
  have : u<(2:ℤ) := by exact_mod_cast hi
  omega

set_option maxHeartbeats 6000000 in
/-- Either the folded values are an ordinary affine progression or the two endpoints
are in the upper band and the two middle terms are in the lower band. -/
theorem classify {a b c d : ℝ} {u v : ℤ} (ha : Mem a) (hb : Mem b)
    (hc : Mem c) (hd : Mem d) (hu : a+c-2*b=u) (hv : b+d-2*c=v) :
    (fold a+fold c=2*fold b ∧ fold b+fold d=2*fold c ∧ tag a=tag c ∧ tag b=tag d) ∨
    (tag a=1 ∧ tag b=0 ∧ tag c=0 ∧ tag d=1) := by
  obtain ⟨u₁,u₂⟩ := carry_bound ha hb hc hu
  obtain ⟨v₁,v₂⟩ := carry_bound hb hc hd hv
  rcases describe ha with ⟨a₁,a₂,a₃⟩ | ⟨a₁,a₂,a₃⟩ <;>
    rcases describe hb with ⟨b₁,b₂,b₃⟩ | ⟨b₁,b₂,b₃⟩ <;>
    rcases describe hc with ⟨c₁,c₂,c₃⟩ | ⟨c₁,c₂,c₃⟩ <;>
    rcases describe hd with ⟨d₁,d₂,d₃⟩ | ⟨d₁,d₂,d₃⟩ <;>
    norm_num [fold,a₃,b₃,c₃,d₃] <;>
    interval_cases u <;> interval_cases v <;> norm_num at hu hv <;>
    first | (constructor <;> linarith) | linarith

/-- The upper-band indicator has nonnegative endpoint defect. -/
theorem tag_gap {a b c d : ℝ} {u v : ℤ} (ha : Mem a) (hb : Mem b)
    (hc : Mem c) (hd : Mem d) (hu : a+c-2*b=u) (hv : b+d-2*c=v) :
    0 ≤ tag a + tag d - tag b - tag c := by
  rcases classify ha hb hc hd hu hv with ⟨_,_,h₁,h₂⟩ | ⟨h₁,h₂,h₃,h₄⟩ <;> linarith

/-- Vanishing defect forces an ordinary affine trajectory of the folded values. -/
theorem affine_of_tag_gap_zero {a b c d : ℝ} {u v : ℤ} (ha : Mem a) (hb : Mem b)
    (hc : Mem c) (hd : Mem d) (hu : a+c-2*b=u) (hv : b+d-2*c=v)
    (hzero : tag a + tag d - tag b - tag c = 0) :
    fold a + fold c = 2*fold b ∧ fold b + fold d = 2*fold c ∧
      tag a = tag c ∧ tag b = tag d := by
  rcases classify ha hb hc hd hu hv with h | ⟨h₁,h₂,h₃,h₄⟩
  · exact h
  · linarith

/-- The gap controls the displacement between the first and third positions; the
two-periodic circle trajectories have zero displacement there. -/
theorem gap {a b c d : ℝ} {u v : ℤ} (ha : Mem a) (hb : Mem b)
    (hc : Mem c) (hd : Mem d) (hu : a+c-2*b=u) (hv : b+d-2*c=v) :
    (c-a)^2 ≤ weight a + weight d - weight b - weight c := by
  rcases classify ha hb hc hd hu hv with ⟨h₁,h₂,h₃,h₄⟩ | ⟨a₃,b₃,c₃,d₃⟩
  · have hdiff : c-a=fold c-fold a := by simp only [fold,h₃]; ring
    rw [hdiff]
    unfold weight
    rw [h₃,h₄]
    have fb : fold b = (fold a+fold c)/2 := by linarith
    have fd : fold d = 2*fold c-fold b := by linarith
    rw [fd,fb]
    ring_nf
    rfl
  · obtain ⟨a₁,a₂⟩ := unit ha
    obtain ⟨c₁,c₂⟩ := unit hc
    obtain ⟨b₁,b₂⟩ := unit hb
    have ba : b^2 ≤ 1 := by nlinarith [mul_nonneg b₁ (sub_nonneg.mpr b₂.le)]
    have ca : c^2 ≤ 1 := by nlinarith [mul_nonneg c₁ (sub_nonneg.mpr c₂.le)]
    have hdiff : (c-a)^2 ≤ 1 := by
      have h := sq_le_sq' (by linarith : -(1:ℝ) ≤ c-a) (by linarith : c-a ≤ 1)
      simpa using h
    simp only [weight,fold,a₃,b₃,c₃,d₃]
    nlinarith only [hdiff,ba,ca,sq_nonneg (a-1/2),sq_nonneg (d-1/2)]

end Erdos142FourMask
