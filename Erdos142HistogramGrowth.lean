import Erdos142HistogramModel
import Erdos142OrbitProfile

/-! A dyadic square exponent in the number of original pairs missing a
proposed sum support at a fixed fraction of the interval maximum. -/
namespace Erdos142HistogramModel
open Real Finset Erdos142General

/-- A Behrend digit at the squared dyadic scale has only linear dyadic
density loss. -/
theorem digit_square (d : ℕ) :
    2^(d^2) ≤ 2^(8*d)*r 3 (2^(d^2)) := by
  let N := 2^(d^2)
  have lower := (Behrend.roth_lower_bound (N:=N)).trans
    (show (rothNumberNat N:ℝ)≤r 3 N by exact_mod_cast Erdos142OrbitProfile.roth_le (by decide))
  have logN : log (N:ℝ) ≤ (d:ℝ)^2 := by
    dsimp [N]; push_cast
    rw [log_pow]
    have h : log 2≤1 := by linarith only [log_two_lt_d9]
    simpa only [mul_one,Nat.cast_pow] using mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))
  have root : sqrt (log (N:ℝ))≤d := by
    simpa only [sqrt_sq (Nat.cast_nonneg d)] using sqrt_le_sqrt logN
  have hl : 4*sqrt (log (N:ℝ)) ≤ (8*d:ℕ)*log 2 := by
    have h : (1/2:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
    have big := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
    push_cast
    nlinarith only [root,big]
  have ex := exp_le_exp.mpr hl
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at ex
  have simple : (N:ℝ)≤exp (4*sqrt (log (N:ℝ)))*r 3 N := by
    have le := mul_le_mul_of_nonneg_left lower (exp_pos (4*sqrt (log (N:ℝ)))).le
    have id : exp (4*sqrt (log (N:ℝ))) * exp (-4*sqrt (log (N:ℝ)))=1 := by
      rw [←exp_add]; ring_nf; simp
    linarith only [le,congrArg (fun x : ℝ=>N*x) id]
  have h := simple.trans (mul_le_mul_of_nonneg_right ex (Nat.cast_nonneg _))
  exact_mod_cast h

/-- Put L=|T|+|A|. For a fixed denominator c of near-maximality, the
support ratio N/L selects a dyadic parameter d. The original missed-pair
count grows by 2^(d²), after accounting for the two support densities. -/
theorem dyadic_misses {k N c d : ℕ} (hk : 3≤k) (A T : Finset ℕ)
    (nonempty : A.Nonempty) (free : APFree k A) (near : r k N≤c*A.card)
    (room : 4*2^(d^2)≤N)
    (low : 4096*c*2^(8*d)*(T.card+A.card)<N)
    (high : N≤256*2^(d^2)*(T.card+A.card)) :
    256*2^(d^2)*(T.card+A.card)^2 < N*(missed A T).card := by
  let K := 2^(d^2)
  let H := N/(2*K)
  have kp : 0<K := by dsimp [K]; positivity
  have fit : 2*K*H≤N := by simpa [H,mul_comm] using Nat.div_mul_le_self N (2*K)
  have next : N<2*K*(H+1) := by
    have h := Nat.div_add_mod N (2*K)
    have e := Nat.mod_lt N (show 0<2*K by positivity)
    change 2*K*H+N%(2*K)=N at h
    nlinarith only [h,e]
  change 4*K≤N at room
  change N≤256*K*(T.card+A.card) at high
  have hpos : 0<H := by
    exact Nat.div_pos (by omega) (by positivity)
  have top : N≤4*K*H := by
    have h := Nat.mul_le_mul_left (2*K) hpos
    nlinarith only [next,h]
  have limit : H≤128*(T.card+A.card) := by
    apply Nat.le_of_mul_le_mul_left (c:=2*K) _ (by positivity)
    nlinarith only [fit,high]
  have behrend : K≤2^(8*d)*r 3 K := digit_square d
  have sep : 1024*c*(T.card+A.card)<H*r 3 K := by
    have g := Nat.mul_le_mul_right (4*H) behrend
    apply Nat.lt_of_mul_lt_mul_left (a:=4*2^(8*d))
    nlinarith only [low,top,g]
  have est := near_max_misses hk kp A T nonempty free near fit limit sep
  have pos := Nat.mul_lt_mul_of_pos_left est (by positivity : 0<2*K)
  have ub := Nat.mul_le_mul_right (missed A T).card fit
  change 256*K*(T.card+A.card)^2 < _
  nlinarith only [pos,ub]

end Erdos142HistogramModel
