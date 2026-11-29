import Erdos142TorusOrbit
import Erdos142TorusShell

namespace Erdos142Torus

noncomputable def raw (m i j : ℕ) : Point :=
  (j / (m : ℝ)^(2*i+1), j / (m : ℝ)^(2*i+2))

noncomputable def position (m : ℕ) (b : ℕ → Point) (i j : ℕ) : Point :=
  (Int.fract ((b i).1 + (raw m i j).1), Int.fract ((b i).2 + (raw m i j).2))

private theorem fract_mid {p q r : ℝ} (h : p+r=2*q) :
    ∃ t : ℤ, Int.fract p + Int.fract r = 2 * Int.fract q + t := by
  refine ⟨2*⌊q⌋ - ⌊p⌋ - ⌊r⌋, ?_⟩
  push_cast
  linarith only [h,Int.floor_add_fract p,Int.floor_add_fract q,Int.floor_add_fract r]

theorem position_mid {x y z : ℕ} (h : x+z=y+y) (m : ℕ) (b : ℕ → Point) (i : ℕ) :
    Mid (position m b i x) (position m b i y) (position m b i z) := by
  have h' : (x:ℝ)+z=2*y := by exact_mod_cast (show x+z=2*y by omega)
  have hp (c t : ℝ) : (c+x/t)+(c+z/t)=2*(c+y/t) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination t⁻¹*h'
  obtain ⟨s,hs⟩ := fract_mid (hp (b i).1 ((m:ℝ)^(2*i+1)))
  obtain ⟨t,ht⟩ := fract_mid (hp (b i).2 ((m:ℝ)^(2*i+2)))
  exact ⟨s,t,hs,ht⟩

private lemma sq_separation {m x : ℝ} (hm : 0 < m) (hx : 1/m ≤ |x|) : 1 ≤ m^2*x^2 := by
  have h := (div_le_iff₀ hm).mp hx
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) h
  rw [mul_mul_mul_comm, ← sq |x|, sq_abs] at hs
  nlinarith

theorem position_far {m d j k : ℕ} (hm : 2 ≤ m) (hjk : j ≠ k)
    (hj : j < m^(2*d)) (hk : k < m^(2*d)) (b : ℕ → Point) :
    ∃ i < d, 2 ≤ (4*(m:ℝ)^2) * distSq (position m b i j) (position m b i k) := by
  wlog hlt : j < k generalizing j k
  · obtain ⟨i,hi,h⟩ := this hjk.symm hk hj (by omega)
    refine ⟨i,hi,?_⟩
    unfold distSq at h ⊢
    linarith
  let β (i : ℕ) := if i % 2 = 0 then (b (i/2)).1 else (b (i/2)).2
  obtain ⟨i,hi,hd⟩ := radix_fract_separated hm hlt (hk.trans_le' (Nat.sub_le _ _)) β
  have hmi : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpos : 0 ≤ (m:ℝ)^2 := sq_nonneg _
  refine ⟨i/2,by omega,?_⟩
  by_cases even : i%2=0
  · have e : i+1=2*(i/2)+1 := by omega
    simp only [β,even,ite_true,e] at hd
    have h₁ := sq_separation hmi hd
    change 2 ≤ _ * (((position m b (i/2) j).1-(position m b (i/2) k).1)^2+_)
    have h₂ := mul_nonneg hpos (sq_nonneg ((position m b (i/2) j).2-(position m b (i/2) k).2))
    change 1 ≤ (m:ℝ)^2 * ((position m b (i/2) j).1-(position m b (i/2) k).1)^2 at h₁
    linarith
  · have e : i+1=2*(i/2)+2 := by omega
    simp only [β,even,e] at hd
    have h₂ := sq_separation hmi hd
    change 2 ≤ _ * (_+((position m b (i/2) j).2-(position m b (i/2) k).2)^2)
    have h₁ := mul_nonneg hpos (sq_nonneg ((position m b (i/2) j).1-(position m b (i/2) k).1))
    change 1 ≤ (m:ℝ)^2 * ((position m b (i/2) j).2-(position m b (i/2) k).2)^2 at h₂
    linarith

end Erdos142Torus
