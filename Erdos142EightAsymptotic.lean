import Mathlib

/-! Optimization of the two radix sizes and dimensions in the eight-term construction. -/

open Filter Real
open scoped Topology

namespace Erdos142Eight

/-- The two successive digit packings and their shell-counting loss. -/
def TwoRadixCountingBound (f : ℕ → ℕ) : Prop :=
  ∀ n b s w N : ℕ, 0 < N → N ≤ (2 * b) ^ n → n * (b - 1) ^ 2 + 1 ≤ (3 * w) ^ s →
    (N : ℝ) ≤ 4 * (2 : ℝ) ^ n * (3 : ℝ) ^ s * ((s : ℝ) * (w : ℝ) ^ 2 + 1) * f N

private theorem ceil_dimension {t p : ℝ} (ht : 1 ≤ t) (hp : 0 < p) :
    t ≤ (⌈t / p⌉₊ : ℝ) * p ∧
      (⌈t / p⌉₊ : ℝ) ≤ t / p + 1 ∧
      (⌈t / p⌉₊ : ℝ) ≤ (1 / p + 1) * t := by
  have ht0 : 0 ≤ t := by linarith
  have hu := (Nat.ceil_lt_add_one (a := t / p) (by positivity)).le
  exact ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _), hu, hu.trans (by rw [add_mul, one_mul, one_div, mul_comm p⁻¹ t, ← div_eq_mul_inv]; linarith)⟩

private theorem radix_power_bound {t p z : ℝ} {d : ℕ}
    (hz : 1 ≤ z) (hd : (d : ℝ) ≤ t / p + 1) :
    z ^ d ≤ z * exp ((log z / p) * t) := by
  have hz0 : 0 < z := by linarith
  calc
    z ^ d = exp ((d : ℝ) * log z) := by rw [exp_nat_mul, exp_log hz0]
    _ ≤ exp ((t / p + 1) * log z) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (log_nonneg hz))
    _ = z * exp ((log z / p) * t) := by
      rw [show (t / p + 1) * log z = log z + (log z / p) * t by ring,
        exp_add, exp_log hz0]

private theorem chosen_parameters {N : ℕ} (hN : 0 < N) {t p q : ℝ}
    (ht : 1 ≤ t) (hp : 0 < p) (hq : 0 < q) (hlog : t ^ 3 = log N) :
    ∃ n b s w : ℕ, N ≤ (2 * b) ^ n ∧ n * (b - 1) ^ 2 + 1 ≤ (3 * w) ^ s ∧
      4 * (2 : ℝ) ^ n * (3 : ℝ) ^ s * ((s : ℝ) * (w : ℝ) ^ 2 + 1) ≤
        (24 * (4 * (1 / q + 1) * (1 / p + 2) ^ 2 + 1)) * t ^ 3 *
          exp ((log 2 / p + log 3 / q + 4 * p * q) * t) := by
  let n := ⌈t / p⌉₊
  let s := ⌈t / q⌉₊
  let X := exp (p * t ^ 2)
  let Y := exp (2 * p * q * t)
  let b := ⌈X⌉₊
  let v := ⌈Y⌉₊
  let w := (n + 1) * v
  have ht0 : 0 < t := by linarith
  obtain ⟨hnl, hnu, hnt⟩ := ceil_dimension ht hp
  obtain ⟨hsl, hsu, hst⟩ := ceil_dimension ht hq
  change t ≤ (n : ℝ) * p at hnl
  change t ≤ (s : ℝ) * q at hsl
  change (n : ℝ) ≤ t / p + 1 at hnu
  change (s : ℝ) ≤ t / q + 1 at hsu
  change (n : ℝ) ≤ (1 / p + 1) * t at hnt
  change (s : ℝ) ≤ (1 / q + 1) * t at hst
  have hs : s ≠ 0 := by rintro h; rw [h] at hsl; norm_num at hsl; linarith
  have hX : 1 ≤ X := one_le_exp (by positivity)
  have hY : 1 ≤ Y := one_le_exp (by positivity)
  have hbl : X ≤ (b : ℝ) := Nat.le_ceil _
  have hb : 1 ≤ b := by exact_mod_cast hX.trans hbl
  have hbm : ((b - 1 : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_sub hb]
    have hbu : (b : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  have hvl : Y ≤ (v : ℝ) := Nat.le_ceil _
  have hvu : (v : ℝ) ≤ 2 * Y := by
    have := Nat.ceil_lt_add_one (a := Y) (by linarith)
    change (v : ℝ) < Y + 1 at this
    linarith
  refine ⟨n,b,s,w,?_,?_,?_⟩
  · have h : (N : ℝ) ≤ (2 * (b : ℝ)) ^ n := calc
      (N : ℝ) = exp (t ^ 3) := by rw [hlog, exp_log (by exact_mod_cast hN)]
      _ ≤ exp ((n : ℝ) * (p * t ^ 2)) := exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hnl (sq_nonneg t)])
      _ = X ^ n := exp_nat_mul _ _
      _ ≤ (2 * (b : ℝ)) ^ n := by gcongr; linarith
    exact_mod_cast h
  · have hXY : X ^ 2 ≤ (v : ℝ) ^ s := calc
      X ^ 2 = exp (2 * (p * t ^ 2)) := by simpa [X] using (exp_nat_mul (p * t ^ 2) 2).symm
      _ ≤ exp ((s : ℝ) * (2 * p * q * t)) := exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hsl (show 0 ≤ 2 * p * t by positivity)])
      _ = Y ^ s := exp_nat_mul _ _
      _ ≤ (v : ℝ) ^ s := by gcongr
    have h : (n : ℝ) * ((b - 1 : ℕ) : ℝ) ^ 2 + 1 ≤ (3 * (w : ℝ)) ^ s := calc
      _ ≤ (n : ℝ) * X ^ 2 + X ^ 2 := by
        gcongr
        exact one_le_pow₀ hX
      _ = ((n : ℝ) + 1) * X ^ 2 := by ring
      _ ≤ ((n : ℝ) + 1) ^ s * (v : ℝ) ^ s :=
        mul_le_mul (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1) hs) hXY
          (sq_nonneg _) (by positivity)
      _ = (w : ℝ) ^ s := by simp [w, mul_pow]
      _ ≤ (3 * (w : ℝ)) ^ s := by gcongr; linarith
    exact_mod_cast h
  · have hw : (w : ℝ) ≤ ((1 / p + 2) * t) * (2 * Y) := by
      simp only [w, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (by nlinarith) hvu (by positivity) (by positivity)
    have hY2 : Y ^ 2 = exp ((4 * p * q) * t) := by
      dsimp [Y]
      rw [← exp_nat_mul]
      push_cast
      ring_nf
    have hone : 1 ≤ t ^ 3 * Y ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hY)
    have hden : (s : ℝ) * (w : ℝ) ^ 2 + 1 ≤
        (4 * (1 / q + 1) * (1 / p + 2) ^ 2 + 1) * t ^ 3 * Y ^ 2 := calc
      _ ≤ ((1 / q + 1) * t) * (((1 / p + 2) * t) * (2 * Y)) ^ 2 + t ^ 3 * Y ^ 2 :=
        add_le_add (by gcongr) hone
      _ = _ := by ring
    have h2 := radix_power_bound (by norm_num : (1 : ℝ) ≤ 2) hnu
    have h3 := radix_power_bound (by norm_num : (1 : ℝ) ≤ 3) hsu
    calc
      _ ≤ 4 * (2 * exp ((log 2 / p) * t)) * (3 * exp ((log 3 / q) * t)) *
          ((4 * (1 / q + 1) * (1 / p + 2) ^ 2 + 1) * t ^ 3 * Y ^ 2) := by gcongr
      _ = _ := by
        rw [hY2, show (log 2 / p + log 3 / q + 4 * p * q) * t =
          ((log 2 / p) * t + (log 3 / q) * t) + (4 * p * q) * t by ring,
          exp_add, exp_add]
        ring

/-- For any two positive scale parameters, the finite inequality gives the stated
eight-term lower bound with any strictly larger exponential coefficient. -/
theorem eventually_lower_of_two_radix {f : ℕ → ℕ} (h : TwoRadixCountingBound f)
    {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : log 2 / p + log 3 / q + 4 * p * q < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-c * (log N) ^ (1 / 3 : ℝ)) ≤ f N := by
  let t (N : ℕ) := (log N) ^ (1 / 3 : ℝ)
  let A := log 2 / p + log 3 / q + 4 * p * q
  let C := 24 * (4 * (1 / q + 1) * (1 / p + 2) ^ 2 + 1)
  have htend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => exp ((c - A) * t N) / (t N) ^ 3) atTop atTop := by
    simpa only [Function.comp_def, rpow_ofNat] using
      (tendsto_exp_mul_div_rpow_atTop 3 (c - A) (sub_pos.mpr hc)).comp htend
  filter_upwards [eventually_ge_atTop (1 : ℕ), htend.eventually (eventually_ge_atTop (1 : ℝ)),
    hlim.eventually (eventually_ge_atTop C)] with N hN ht hfactor
  have ht0 : 0 < t N := by linarith
  have hcube : (t N) ^ 3 = log N := by
    simpa only [t, one_div, Nat.cast_ofNat] using
      (rpow_inv_natCast_pow (n := 3) (log_nonneg (by exact_mod_cast hN)) (by norm_num) :
        ((log (N : ℝ)) ^ ((3 : ℕ) : ℝ)⁻¹) ^ 3 = log N)
  obtain ⟨n,b,s,w,hpack,hinner,hloss⟩ :=
    chosen_parameters (by omega : 0 < N) ht hp hq hcube
  have hfin := h n b s w N (by omega) hpack hinner
  have hpoly : C * (t N) ^ 3 ≤ exp ((c - A) * t N) :=
    (le_div_iff₀ (by positivity)).mp hfactor
  have htotal : C * (t N) ^ 3 * exp (A * t N) ≤ exp (c * t N) := calc
    _ ≤ exp ((c - A) * t N) * exp (A * t N) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring
  have hmain : (N : ℝ) ≤ exp (c * t N) * (f N : ℝ) :=
    hfin.trans (mul_le_mul_of_nonneg_right (hloss.trans htotal) (by positivity))
  change (N : ℝ) * exp (-c * t N) ≤ f N
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  simpa [mul_comm] using hmain

/-- Balancing the three exponential losses gives the optimized coefficient. -/
theorem eventually_lower_of_two_radix_optimized {f : ℕ → ℕ} (h : TwoRadixCountingBound f)
    {c : ℝ} (hc : 3 * (4 * log 2 * log 3) ^ (1 / 3 : ℝ) < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-c * (log N) ^ (1 / 3 : ℝ)) ≤ f N := by
  let r := (4 * log 2 * log 3) ^ (1 / 3 : ℝ)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hr : 0 < r := rpow_pos_of_pos (by positivity) _
  have hr3 : r ^ 3 = 4 * log 2 * log 3 := by
    simpa only [r, one_div, Nat.cast_ofNat] using
      (rpow_inv_natCast_pow (n := 3) (show 0 ≤ 4 * log 2 * log 3 by positivity) (by norm_num))
  apply eventually_lower_of_two_radix h (div_pos h2 hr) (div_pos h3 hr)
  change log 2 / (log 2 / r) + log 3 / (log 3 / r) + 4 * (log 2 / r) * (log 3 / r) < c
  have hlast : 4 * (log 2 / r) * (log 3 / r) = r := by
    field_simp
    nlinarith only [hr3]
  have hbal (z : ℝ) (hz : z ≠ 0) : z / (z / r) = r := by field_simp
  rw [hlast, hbal _ h2.ne', hbal _ h3.ne']
  change 3 * r < c at hc
  linarith

end Erdos142Eight
