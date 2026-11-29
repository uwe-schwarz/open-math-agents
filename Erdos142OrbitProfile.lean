import Erdos142FermatFields
import Erdos142GeneralUpper
import Erdos142PeriodicWindows
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! An integer dyadic parameter adapted to the actual density deficit.
The square-root lower construction leaves room for a much larger orbit
than the logarithmic density cost of the original cap. -/
noncomputable section
namespace Erdos142OrbitProfile
open Real Filter Finset Erdos142General Erdos142General.Periodic Erdos142FermatFields
open scoped Topology

def loss (k p : ℕ) : ℝ := log (p:ℝ)-log (r k (p/2):ℝ)
def exponent (k p : ℕ) := Nat.log (2^12) ⌊loss k p⌋₊
def parameter (k p : ℕ) := 2^(exponent k p)

theorem roth_le {k N : ℕ} (hk : 3≤k) : rothNumberNat N≤r k N := by
  obtain ⟨S,sub,card,free⟩ := rothNumberNat_spec N
  rw [←card]
  apply le_r sub
  intro a d terms
  have eq := free (terms 0 (by omega)) (terms 1 (by omega)) (terms 2 (by omega)) (by ring)
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eq
  omega

/-- Uniform in k, the interval lower construction controls the deficit at
the prime field's half length. -/
theorem loss_upper {k p : ℕ} (hk : 3≤k) (pp : 2≤p) :
    loss k p≤log 3+4*sqrt (log (p:ℝ)) := by
  let n := p/2
  have np : 0<n := by dsimp [n]; omega
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have pr : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have rp : 0<r k n := r_pos (by omega) np
  have lower := (Behrend.roth_lower_bound (N:=n)).trans (show (rothNumberNat n:ℝ)≤r k n by exact_mod_cast roth_le hk)
  have lb := log_le_log (mul_pos nr (exp_pos _)) lower
  rw [log_mul nr.ne' (exp_pos _).ne',log_exp] at lb
  have up : (p:ℝ)≤3*n := by exact_mod_cast (by dsimp [n]; omega : p≤3*n)
  have cmp := log_le_log pr up
  rw [log_mul (by norm_num) nr.ne'] at cmp
  have logcmp : log (n:ℝ)≤log (p:ℝ) := log_le_log nr (by exact_mod_cast Nat.div_le_self p 2)
  change log (p:ℝ)-log (r k n:ℝ)≤_
  linarith [sqrt_le_sqrt logcmp]

theorem loss_top {k : ℕ} (hk : 3≤k) : Tendsto (loss k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,small⟩ := eventually_atTop.1 ((density_tendsto_zero hk).eventually_lt_const (exp_pos (-b)))
  filter_upwards [eventually_ge_atTop (2*(N+1))] with p hp
  let n := p/2
  have np : 0<n := by dsimp [n]; omega
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have rr : (0:ℝ)<r k n := by exact_mod_cast r_pos (k:=k) (by omega) np
  have lo := small n (by dsimp [n]; omega)
  change (r k n:ℝ)/(n:ℝ)<exp (-b) at lo
  have eq := log_lt_log (div_pos rr nr) lo
  rw [log_div rr.ne' nr.ne',log_exp] at eq
  have nn := log_le_log nr (by exact_mod_cast Nat.div_le_self p 2 : (n:ℝ)≤p)
  change _≤log (p:ℝ)-log (r k n:ℝ)
  linarith

theorem parameter_top {k : ℕ} (hk : 3≤k) : Tendsto (parameter k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(loss_top hk).eventually_ge_atTop (((2^12:ℕ)^b:ℕ):ℝ)] with p lo
  have up := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)^12) (Nat.le_floor lo)
  exact (Nat.lt_two_pow_self (n:=b)).le.trans (Nat.pow_le_pow_right (by decide : 0<2) up)

theorem band {k p : ℕ} (pos : 1≤loss k p) : (parameter k p:ℝ)^12≤loss k p ∧
    loss k p<(2*(parameter k p:ℝ))^12 := by
  let L := loss k p
  let t := exponent k p
  have pp : 0<⌊L⌋₊ := (Nat.one_le_floor_iff _).mpr pos
  have lo : (2^12)^t≤⌊L⌋₊ := Nat.pow_log_le_self _ pp.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)^12) ⌊L⌋₊
  have pow : (2^12)^t=(parameter k p)^12 := by
    change (2^12)^t=(2^t)^12
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [pow] at lo
  change ⌊L⌋₊<(2^12)^(t+1) at hi
  rw [pow_succ,pow,←Nat.mul_pow] at hi
  refine ⟨(show (parameter k p:ℝ)^12≤⌊L⌋₊ by exact_mod_cast lo).trans (Nat.floor_le (by linarith : 0≤L)),?_⟩
  have b := Nat.lt_floor_add_one L
  have c : ((⌊L⌋₊+1:ℕ):ℝ)≤((parameter k p:ℝ)*2)^12 := by exact_mod_cast hi
  change L<_
  rw [mul_comm]
  exact b.trans_le (by simpa using c)

/-- The radix selected from the logarithmic deficit fits the cyclotomic
norm and multiplicative-order requirements simultaneously. -/
theorem room {k p J : ℕ} (hk : 3≤k) (pp : 2≤p) (jp : 0<J) (lp : 1≤loss k p)
    (big : 2048≤parameter k p) (jp' : J≤parameter k p) :
    let t := parameter k p
    (t^15*(J*t^15))^(t^15)<p ∧ 2*t^15≤Nat.log 2 p := by
  let t := parameter k p
  have tp : 0<t := by dsimp [t]; omega
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have two : 2≤t := by dsimp [t]; omega
  have rt : (2:ℝ)≤t := by exact_mod_cast two
  have pr : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have lb := (band lp).1
  have ub := loss_upper hk pp
  have ln3 : log 3≤2 := by linarith [log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  have t12 : 4≤(t:ℝ)^12 := by nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) rt 12]
  have root := sqrt_nonneg (log (p:ℝ))
  have sq := sq_sqrt (log_nonneg (show (1:ℝ)≤p by exact_mod_cast (by omega : 1≤p)))
  change (t:ℝ)^12≤_ at lb
  have fit : (t:ℝ)^12≤8*sqrt (log (p:ℝ)) := by linarith
  have fit2 := pow_le_pow_left₀ (by positivity : 0≤(t:ℝ)^12) fit 2
  have cost : (t:ℝ)^24≤64*log (p:ℝ) := by nlinarith only [fit2,sq]
  let a := t^15*(J*t^15)
  have ap : 0<a := by dsimp [a]; positivity
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  have az : a≤t^31 := by
    dsimp [a]
    have e := Nat.mul_le_mul_left (t^15) (Nat.mul_le_mul_right (t^15) jp')
    convert e using 1 <;> ring
  have lg := log_le_log ar (by exact_mod_cast az : (a:ℝ)≤(t:ℝ)^31)
  rw [log_pow] at lg
  norm_num at lg
  have bound : log (a:ℝ)≤31*t := by linarith [log_le_sub_one_of_pos tr]
  have charge := mul_le_mul_of_nonneg_left bound (by positivity : 0≤(t:ℝ)^15)
  have enough : (2048:ℝ)≤(t:ℝ)^8 := by
    have le : 1≤t := tp
    have rt' : 2048≤t := big
    exact_mod_cast rt'.trans (by simpa only [pow_one] using Nat.pow_le_pow_right tp (by decide : 1≤8))
  have gap := mul_le_mul_of_nonneg_right enough (by positivity : 0≤(t:ℝ)^16)
  have strict : (t:ℝ)^15*log (a:ℝ)<log (p:ℝ) := by
    nlinarith only [gap,cost,charge,pow_pos tr 16]
  have top : a^(t^15)<p := by
    have ht := (log_lt_log_iff (pow_pos ar (t^15)) pr).mp (by
      rw [log_pow]; exact_mod_cast strict)
    exact_mod_cast ht
  have four : 4≤a := by
    have n := Nat.pow_le_pow_right tp (by decide : 1≤15)
    simp only [pow_one] at n
    have jm := Nat.le_mul_of_pos_left (t^15) jp
    dsimp [a]
    nlinarith only [Nat.mul_le_mul (two.trans n) (two.trans (n.trans jm))]
  have ee : 2^(2*t^15)≤a^(t^15) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left four _
  exact ⟨top,Nat.le_log_of_pow_le (by decide) (ee.trans top.le)⟩

end Erdos142OrbitProfile
