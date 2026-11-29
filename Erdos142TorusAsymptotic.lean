import Mathlib

/-! Optimizing the radix and the number of two-dimensional blocks in the torus bound. -/

open Filter Real
open scoped Topology

namespace Erdos142Torus

/-- The finite counting inequality needed from the torus construction. -/
def RadixCountingBound (f : ℕ → ℕ) (ρ H : ℝ) : Prop :=
  ∀ (m d N : ℕ), 2 ≤ m → 1 ≤ d → N ≤ m ^ (2 * d) →
    ρ ^ d * N ≤ (4 * (m : ℝ) ^ 2 * ((d : ℝ) * H) + 1) * f N

private theorem radix_parameters {N : ℕ} (hN : 0 < N) {p t H : ℝ}
    (hp : 0 < p) (ht : 1 ≤ t) (hH : 0 < H) (hsq : t ^ 2 = log N) :
    ∃ m d : ℕ, 2 ≤ m ∧ 1 ≤ d ∧ N ≤ m ^ (2 * d) ∧
      (d : ℝ) * p ^ 2 ≤ p * t + p ^ 2 ∧
      4 * (m : ℝ) ^ 2 * ((d : ℝ) * H) + 1 ≤
        (16 * H * (1 / p + 1) + 1) * t * exp (p * t) := by
  let d := ⌈t / p⌉₊
  let x := exp (p * t / 2)
  let m := ⌈x⌉₊
  have htpos : 0 < t := by linarith
  have hdl : t / p ≤ (d : ℝ) := Nat.le_ceil _
  have hdu : (d : ℝ) ≤ t / p + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hml : x ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have hx : 1 < x := one_lt_exp_iff.mpr (by positivity)
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hdl
  have hm1 : 1 < (m : ℝ) := hx.trans_le hml
  refine ⟨m, d, by exact_mod_cast hm1, by exact_mod_cast hd0, ?_, ?_, ?_⟩
  · have htd : t ≤ (d : ℝ) * p := (div_le_iff₀ hp).mp hdl
    have hn : (N : ℝ) ≤ (m : ℝ) ^ (2 * d) := calc
      (N : ℝ) = exp (log N) := (exp_log (by exact_mod_cast hN)).symm
      _ ≤ exp (((2 * d : ℕ) : ℝ) * (p * t / 2)) := by
        apply exp_le_exp.mpr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right htd htpos.le]
      _ = x ^ (2 * d) := exp_nat_mul _ _
      _ ≤ (m : ℝ) ^ (2 * d) := by gcongr
    exact_mod_cast hn
  · have h := mul_le_mul_of_nonneg_right hdu (sq_nonneg p)
    calc
      (d : ℝ) * p ^ 2 ≤ (t / p + 1) * p ^ 2 := h
      _ = p * t + p ^ 2 := by field_simp
  · have hd' : (d : ℝ) ≤ t * (1 / p + 1) := by
      calc
        (d : ℝ) ≤ t / p + 1 := hdu
        _ ≤ t / p + t := by linarith
        _ = _ := by ring
    have hm' : (m : ℝ) ≤ 2 * x := by linarith
    have hx2 : x ^ 2 = exp (p * t) := by
      dsimp [x]
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have hmain : 4 * (m : ℝ) ^ 2 * ((d : ℝ) * H) ≤
        4 * (2 * x) ^ 2 * ((t * (1 / p + 1)) * H) := by gcongr
    have hexp : 1 ≤ exp (p * t) := one_le_exp (by positivity)
    have hone : 1 ≤ t * exp (p * t) := one_le_mul_of_one_le_of_one_le ht hexp
    calc
      _ ≤ 4 * (2 * x) ^ 2 * ((t * (1 / p + 1)) * H) + t * exp (p * t) :=
        add_le_add hmain hone
      _ = _ := by rw [mul_pow, hx2]; ring

/-- The loss in the finite counting bound is eventually absorbed by any strict increase
of the limiting constant `2 * sqrt (log (1 / ρ))`. -/
theorem eventually_lower_of_radix_counting {f : ℕ → ℕ} {ρ H : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hH : 0 < H) (h : RadixCountingBound f ρ H)
    {c : ℝ} (hc : 2 * sqrt (log (1 / ρ)) < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-c * sqrt (log N)) ≤ f N := by
  let p := sqrt (log (1 / ρ))
  have hlog : 0 < log (1 / ρ) := log_pos ((lt_div_iff₀ hρ).mpr (by linarith))
  have hp : 0 < p := sqrt_pos.mpr hlog
  have hp2 : p ^ 2 = -log ρ := by simpa [p, one_div] using sq_sqrt hlog.le
  let t (N : ℕ) := sqrt (log (N : ℝ))
  have htend : Tendsto t atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let C := 16 * H * (1 / p + 1) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hgap : 0 < c - 2 * p := sub_pos.mpr hc
  have hlim : Tendsto (fun N : ℕ => exp ((c - 2*p) * t N) / t N) atTop atTop := by
    simpa only [rpow_one, Function.comp_def] using
      (tendsto_exp_mul_div_rpow_atTop 1 (c - 2*p) hgap).comp htend
  filter_upwards [eventually_ge_atTop (1 : ℕ), htend.eventually (eventually_ge_atTop (1 : ℝ)),
      hlim.eventually (eventually_ge_atTop (C * exp (p ^ 2)))] with N hN ht hfactor
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : t N ^ 2 = log N := sq_sqrt (log_nonneg hN')
  obtain ⟨m,d,hm,hd,hn,hdp,hden⟩ := radix_parameters (by omega : 0 < N) hp ht hH hsq
  have hfin := h m d N hm hd hn
  have hρpow : ρ ^ d = exp (-((d : ℝ) * p ^ 2)) := by
    rw [hp2, mul_neg, neg_neg, exp_nat_mul, exp_log hρ]
  have htpos : 0 < t N := by linarith
  have hfac : C * exp (p ^ 2) * t N ≤ exp ((c - 2*p) * t N) :=
    (le_div_iff₀ htpos).mp hfactor
  have hmul : C * t N * exp (p * t N) * exp ((d : ℝ) * p ^ 2 - c * t N) ≤ 1 := by
    calc
      _ ≤ C * t N * exp (p * t N) * exp (p * t N + p ^ 2 - c * t N) := by gcongr
      _ = (C * exp (p ^ 2) * t N) / exp ((c - 2*p) * t N) := by
        rw [div_eq_mul_inv, ← exp_neg]
        calc
          _ = C * t N * exp (p * t N + (p * t N + p ^ 2 - c * t N)) := by rw [exp_add]; ring
          _ = C * t N * exp (p ^ 2 + -((c - 2*p) * t N)) := by congr 2; ring
          _ = _ := by rw [exp_add]; ring
      _ ≤ 1 := (div_le_one (exp_pos _)).mpr hfac
  change (N : ℝ) * exp (-c * t N) ≤ (f N : ℝ)
  calc
    _ = (ρ ^ d * N) * exp ((d : ℝ) * p ^ 2 - c * t N) := by
      rw [hρpow]
      calc
        _ = (N : ℝ) * exp (-((d : ℝ) * p ^ 2) + ((d : ℝ) * p ^ 2 - c * t N)) := by congr 2; ring
        _ = _ := by rw [exp_add]; ring
    _ ≤ ((4 * (m : ℝ)^2 * ((d : ℝ) * H) + 1) * (f N : ℝ)) *
        exp ((d : ℝ) * p ^ 2 - c * t N) := by gcongr
    _ ≤ ((C * t N * exp (p * t N)) * (f N : ℝ)) *
        exp ((d : ℝ) * p ^ 2 - c * t N) := by gcongr
    _ = (C * t N * exp (p * t N) * exp ((d : ℝ) * p ^ 2 - c * t N)) * (f N : ℝ) := by ring
    _ ≤ (f N : ℝ) := by simpa using mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (f N))
end Erdos142Torus
