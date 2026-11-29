import Erdos142PeriodicWindows
import Erdos142SubThreshold

/-! A limit at any one real dilation greater than one determines the periodic
asymptotic equivalent of the unrestricted integer extremum. -/

namespace Erdos142SingleDilation
open Erdos142General Erdos142General.Periodic Filter
open scoped Topology Asymptotics

private noncomputable def iterate (a : ℝ) : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => ⌊a * iterate a j n⌋₊

private theorem input_le {a : ℝ} (ha : 1<a) (j n : ℕ) : n≤ iterate a j n := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    apply ih.trans (Nat.le_floor ?_)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) ha.le

private theorem iterate_top {a : ℝ} (ha : 1<a) (j : ℕ) : Tendsto (iterate a j) atTop atTop := by
  exact tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => hn.trans (input_le ha j n)

private theorem iterate_le {a : ℝ} (ha : 1<a) (j n : ℕ) :
    (iterate a j n:ℝ)≤a^j*n := by
  have ap : 0<a := by linarith
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    change (⌊a*iterate a j n⌋₊:ℝ)≤_
    rw [pow_succ',mul_assoc]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left ih ap.le)

private theorem iterate_ratio {a b : ℝ} (ha : 1<a) {f : ℕ→ℝ} (hf : ∀ n>0, f n≠0)
    (h : Tendsto (fun n : ℕ => f ⌊a*n⌋₊/f n) atTop (𝓝 b)) (j : ℕ) :
    Tendsto (fun n : ℕ => f (iterate a j n)/f n) atTop (𝓝 (b^j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    apply (tendsto_const_nhds (x:= (1:ℝ))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [iterate,hf n hn]
  | succ j ih =>
    rw [pow_succ']
    apply ((h.comp (iterate_top ha j)).mul ih).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have mid := hf (iterate a j n) (hn.trans (input_le ha j n))
    change f ⌊a*iterate a j n⌋₊/f (iterate a j n)*(f (iterate a j n)/f n)=_
    simp [iterate,div_mul_div_cancel₀ mid]

private theorem iterate_eventually_ge {a : ℝ} (ha : 1<a) {D j : ℕ} (hd : (D:ℝ)<a^j) :
    ∀ᶠ n : ℕ in atTop, D*n ≤ iterate a j n := by
  have h := iterate_ratio ha (f:=fun n : ℕ => (n:ℝ)) (fun n hn => by positivity)
    ((tendsto_nat_floor_mul_div_atTop (by linarith : 0≤a)).comp tendsto_natCast_atTop_atTop) j
  filter_upwards [h.eventually_const_lt hd,eventually_ge_atTop 1] with n hn np
  have nh : (0:ℝ)<n := by exact_mod_cast np
  exact_mod_cast ((lt_div_iff₀ nh).mp hn).le

private theorem block_bound {k D : ℕ} (hk : 3≤k) {a : ℝ} (ha : 1<a) (j n : ℕ)
    (h : a^j≤D) : r k (iterate a j n)≤D*r k n := by
  apply le_trans (r_mono k ?_) (Erdos142SubThreshold.multiples hk D n)
  exact_mod_cast (iterate_le ha j n).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

private theorem limit_value {a b : ℝ} (ha : 1<a) {k : ℕ} (hk : 3≤k)
    (h : Tendsto (fun n : ℕ => (r k ⌊a*n⌋₊:ℝ)/r k n) atTop (𝓝 b)) : b=a := by
  have ap : 0<a := by linarith
  have hr (n : ℕ) (hn : 0<n) : (0:ℝ)<r k n := by exact_mod_cast r_pos (by omega) hn
  have iter (j : ℕ) := iterate_ratio ha (f:=fun n : ℕ => (r k n:ℝ))
    (fun n hn => (hr n hn).ne') h j
  have b1 : 1≤b := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply (one_le_div (hr n hn)).mpr
    exact_mod_cast r_mono k (input_le ha 1 n)
  have bp : 0<b := by linarith
  apply le_antisymm
  · by_contra! hh
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2:ℝ) ((one_lt_div ap).mpr hh)
    let D := ⌈a^j⌉₊
    have upper : b^j≤D := by
      apply le_of_tendsto (iter j)
      filter_upwards [eventually_ge_atTop 1] with n hn
      apply (div_le_iff₀ (hr n hn)).mpr
      exact_mod_cast block_bound hk ha j n (Nat.le_ceil _)
    have bd : (D:ℝ)<a^j+1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_pow] at hj
    have := (lt_div_iff₀ (pow_pos ap j)).mp hj
    linarith [one_le_pow₀ ha.le (n:=j)]
  · by_contra! hh
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (4:ℝ) ((one_lt_div bp).mpr hh)
    rw [div_pow] at hs
    have gap := (lt_div_iff₀ (pow_pos bp s)).mp hs
    let q := ⌈b^s⌉₊
    have qp : 0<q := Nat.ceil_pos.mpr (pow_pos bp s)
    have qb : (q:ℝ)<b^s+1 := Nat.ceil_lt_add_one (by positivity)
    have qsmall : ((q+1:ℕ):ℝ)<a^s := by push_cast; linarith [one_le_pow₀ b1 (n:=s)]
    obtain ⟨j,m,jp,mp,fit,count⟩ := Erdos142SubThreshold.pilot_powers qp (Nat.lt_succ_self q)
    have fit' : ((2*m:ℕ):ℝ)<a^(s*j) := by
      rw [pow_mul]
      exact (show ((2*m:ℕ):ℝ)≤((q+1:ℕ):ℝ)^j by exact_mod_cast fit).trans_lt
        (pow_lt_pow_left₀ qsmall (Nat.cast_nonneg _) jp.ne')
    have lower : (rothNumberNat m:ℝ)≤b^(s*j) := by
      apply ge_of_tendsto (iter (s*j))
      filter_upwards [iterate_eventually_ge ha fit',eventually_ge_atTop 1] with n hn np
      apply (le_div_iff₀ (hr n np)).mpr
      exact_mod_cast (Erdos142SubThreshold.pilot_lift hk mp n).trans (r_mono k hn)
    have small : b^(s*j)≤(q:ℝ)^j := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    have cg : (q:ℝ)^j<rothNumberNat m := by exact_mod_cast count
    linarith

private theorem doubling {a : ℝ} (ha : 1<a) {k : ℕ} (hk : 3≤k)
    (h : Tendsto (fun n : ℕ => (r k ⌊a*n⌋₊:ℝ)/r k n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (r k (2*n):ℝ)/(2*r k n)) atTop (𝓝 1) := by
  have ap : 0<a := by linarith
  have hr (n : ℕ) (hn : 0<n) : (0:ℝ)<r k n := by exact_mod_cast r_pos (by omega) hn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3/ε) ha
  have jp : 0<a^j := pow_pos ap _
  have big := (div_lt_iff₀ he).mp hj
  have conv := iterate_ratio ha (f:=fun n : ℕ => (r k n:ℝ))
    (fun n hn => (hr n hn).ne') h j
  filter_upwards [conv.eventually_const_lt (show a^j-1<a^j by linarith),
    eventually_ge_atTop 1] with n hn np
  let D := ⌈a^j/2⌉₊
  have width : a^j≤2*D := by linarith [Nat.le_ceil (a^j/2)]
  have covering : iterate a j n≤D*(2*n) := by
    have hh := (iterate_le ha j n).trans (mul_le_mul_of_nonneg_right width (Nat.cast_nonneg n))
    exact_mod_cast (by linarith only [hh] : (iterate a j n:ℝ)≤(D:ℝ)*(2*n))
  have count := (r_mono k covering).trans (Erdos142SubThreshold.multiples hk D (2*n))
  have rpos := hr n np
  let z := (r k (2*n):ℝ)/(2*r k n)
  have zp : 0≤z := by dsimp [z]; positivity
  have z1 : z≤1 := by
    apply (div_le_one (by positivity : (0:ℝ)<2*r k n)).mpr
    exact_mod_cast Erdos142SubThreshold.multiples hk 2 n
  have zh : z*(2*r k n)=r k (2*n) := by
    dsimp [z]
    exact div_mul_cancel₀ _ (by positivity)
  have bound : (r k (iterate a j n):ℝ)/r k n ≤ 2*D*z := by
    apply (div_le_iff₀ rpos).mpr
    calc
      (r k (iterate a j n):ℝ) ≤ D*r k (2*n) := by exact_mod_cast count
      _ = 2*D*z*r k n := by rw [←zh]; ring
  have high : 2*(D:ℝ)≤a^j+2 := by
    have hh : (D:ℝ)<a^j/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have close := mul_le_mul_of_nonneg_right high zp
  have zg : (1-z)*a^j<3 := by change a^j-1<_ at hn; nlinarith
  have err : 1-z<ε := lt_of_mul_lt_mul_right (lt_of_lt_of_le zg (by linarith : (3:ℝ)≤ε*a^j)) jp.le
  change dist z 1 < ε
  rwa [Real.dist_eq,abs_of_nonpos (by linarith : z-1≤0),neg_sub]

/-- A numerical limit at any single fixed dilation greater than one is forced
to be its geometric dilation and identifies the unrestricted extremum up to a
relative error tending to zero. -/
theorem of_one_limit {k : ℕ} (hk : 3≤k) {a b : ℝ} (ha : 1<a)
    (h : Tendsto (fun n : ℕ => (r k ⌊a*n⌋₊:ℝ)/r k n) atTop (𝓝 b)) :
    b=a ∧ (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  obtain rfl := limit_value ha hk h
  exact ⟨rfl,equivalent_of_doubling (by omega) (doubling ha hk h)⟩

end Erdos142SingleDilation
