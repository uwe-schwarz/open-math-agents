import Erdos142TorusWeights

namespace Erdos142Torus

private lemma orbit {c : Point} (hc : Center c) :
    ∃ i j : ℤ, c.1 = A.1 + (i : ℝ)/2 ∧ c.2 = A.2 + (j : ℝ)/2 := by
  rcases hc with h|h|h <;> subst c
  · exact ⟨0,0,by norm_num,by norm_num⟩
  · exact ⟨-1,1,by norm_num [A,D],by norm_num [A,D]⟩
  · exact ⟨0,1,by norm_num [A,C],by norm_num [A,C]⟩

private lemma local_coordinate {p q r P Q R t : ℝ} {i j k m : ℤ}
    (hp : P = t + (i:ℝ)/2) (hq : Q = t + (j:ℝ)/2) (hr : R = t + (k:ℝ)/2)
    (hdp : |P-p| < 1/8) (hdq : |Q-q| < 1/8) (hdr : |R-r| < 1/8)
    (hm : p+q=2*r+(m:ℝ)) : P+Q=2*R+(m:ℝ) := by
  rw [abs_lt] at hdp hdq hdr
  have hlo : ((-1:ℤ):ℝ) < ((i+j-2*k-2*m:ℤ):ℝ) := by push_cast; linarith
  have hhi : ((i+j-2*k-2*m:ℤ):ℝ) < ((1:ℤ):ℝ) := by push_cast; linarith
  have hlo' : -1 < i+j-2*k-2*m := by exact_mod_cast hlo
  have hhi' : i+j-2*k-2*m < 1 := by exact_mod_cast hhi
  have hi : i+j-2*k-2*m=0 := by omega
  have hi' : ((i+j-2*k-2*m:ℤ):ℝ)=0 := by exact_mod_cast hi
  push_cast at hi'
  linarith

private lemma patch_close {c p : Point} (hp : Patch c p) :
    |c.1-p.1| < 1/8 ∧ |c.2-p.2| < 1/8 := by
  rcases hp with ⟨hu,hv,hw⟩
  unfold w a u v primary at *
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

private lemma equal_ends {P Q R : Point} (hp : Center P) (hq : Center Q) (hr : Center R)
    {m n : ℤ} (hm : P.1+Q.1=2*R.1+(m:ℝ)) (hn : P.2+Q.2=2*R.2+(n:ℝ)) : P=Q := by
  have hx : ((2*m:ℤ):ℝ) = 2*P.1+2*Q.1-4*R.1 := by push_cast; linarith
  have hy : ((2*n:ℤ):ℝ) = 2*P.2+2*Q.2-4*R.2 := by push_cast; linarith
  rcases hp with h|h|h <;> subst P <;> rcases hq with h|h|h <;> subst Q <;>
    first | rfl | (rcases hr with h|h|h <;> subst R <;> norm_num [A,D,C] at hx hy <;>
      norm_cast at hx hy <;> omega)

theorem new_charts {x y z X Y Z : Point} (cx : Center X) (cy : Center Y) (cz : Center Z)
    (px : Patch X x) (py : Patch Y y) (pz : Patch Z z) (hm : Mid x y z) :
    X=Z ∧ u X x+u Z z=2*u Y y ∧ v X x+v Z z=2*v Y y := by
  obtain ⟨i,j,h₁,h₂⟩ := hm
  obtain ⟨ix,jx,h₃,h₄⟩ := orbit cx
  obtain ⟨iy,jy,h₅,h₆⟩ := orbit cy
  obtain ⟨iz,jz,h₇,h₈⟩ := orbit cz
  have ex := local_coordinate h₃ h₇ h₅ (patch_close px).1 (patch_close pz).1 (patch_close py).1 h₁
  have ey := local_coordinate h₄ h₈ h₆ (patch_close px).2 (patch_close pz).2 (patch_close py).2 h₂
  refine ⟨equal_ends cx cz cy ex ey, ?_, ?_⟩
  · unfold u
    linarith
  · unfold v primary
    linarith

end Erdos142Torus
