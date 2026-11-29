import Mathlib

/-! Exact leading coefficient and fourth-root logarithmic gain in the slab bound. -/

open Filter Real
open scoped Topology

namespace Erdos142SlabAsymptotic

/-- The minimum radix threshold can be chosen in advance. -/
theorem exact_lower_of_threshold (f : ℕ → ℕ) {ρ F : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hF : 0 < F) (b₀ : ℕ)
    (h : ∀ d b N : ℕ, 0 < d → 2 ≤ b → b₀ ≤ b → d^2 ≤ b → 0 < N → N ≤ b^(2*d) →
      F*(N:ℝ)*ρ^d*min 1 (sqrt d/(b:ℝ)^2) ≤ f N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*sqrt (sqrt (log N))*exp (-(2*sqrt (log (1/ρ))*sqrt (log N))) ≤ f N := by
  let p := sqrt (log (1/ρ))
  have hlog : 0 < log (1/ρ) := log_pos ((lt_div_iff₀ hρ).mpr (by linarith))
  have hp : 0 < p := sqrt_pos.mpr hlog
  have hp2 : p^2 = -log ρ := by simpa [p,one_div] using sq_sqrt hlog.le
  let t (N : ℕ) := sqrt (log (N:ℝ))
  have htend : Tendsto t atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => exp ((p/2)*t N)/(t N)^2) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_exp_mul_div_rpow_atTop 2 (p/2) (by positivity)).comp htend
  have hlim' : Tendsto (fun N : ℕ => exp ((p/2)*t N)) atTop atTop :=
    tendsto_exp_atTop.comp (htend.const_mul_atTop (by positivity : 0 < p/2))
  let C := F*exp (-(p^2))/(4*sqrt p)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htend.eventually (eventually_ge_atTop (1 : ℝ)),
    hlim.eventually (eventually_ge_atTop ((1/p+1)^2)),
    hlim'.eventually (eventually_ge_atTop (b₀:ℝ))] with N hN ht hdom hthreshold
  let d := ⌈t N/p⌉₊
  let X := exp ((p/2)*t N)
  let b := ⌈X⌉₊
  have ht' : 0 < t N := by linarith
  have hdl : t N/p ≤ (d:ℝ) := Nat.le_ceil _
  have hdu : (d:ℝ) ≤ t N/p+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hd0 : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hdl
  have hd : 0 < d := by exact_mod_cast hd0
  have hX : 1 < X := one_lt_exp_iff.mpr (by positivity)
  have hbl : X ≤ (b:ℝ) := Nat.le_ceil _
  have hb1 : (1:ℝ) < b := hX.trans_le hbl
  have hb : 2 ≤ b := by exact_mod_cast hb1
  have hbu : (b:ℝ) ≤ 2*X := by linarith [(Nat.ceil_lt_add_one (exp_pos _).le : (b:ℝ)<X+1)]
  have hb₀ : (b₀:ℝ) ≤ b := hthreshold.trans hbl
  have hsize : (d:ℝ)^2 ≤ b := by
    have hd' : (d:ℝ) ≤ t N*(1/p+1) := calc
      _ ≤ t N/p+1 := hdu
      _ ≤ t N/p+t N := by linarith
      _ = _ := by ring
    calc
      _ ≤ (t N*(1/p+1))^2 := by gcongr
      _ = (1/p+1)^2*(t N)^2 := by ring
      _ ≤ X := (le_div_iff₀ (sq_pos_of_pos ht')).mp hdom
      _ ≤ _ := hbl
  have htd : t N ≤ (d:ℝ)*p := (div_le_iff₀ hp).mp hdl
  have hNt : (t N)^2=log N := sq_sqrt (log_nonneg (by exact_mod_cast hN))
  have hfit : (N:ℝ) ≤ (b:ℝ)^(2*d) := calc
    (N:ℝ) = exp (log N) := (exp_log (by exact_mod_cast Nat.zero_lt_of_lt hN)).symm
    _ ≤ exp (((2*d:ℕ):ℝ)*((p/2)*t N)) := by
      apply exp_le_exp.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right htd ht'.le]
    _ = X^(2*d) := exp_nat_mul _ _
    _ ≤ (b:ℝ)^(2*d) := by gcongr
  have hfin := h d b N hd hb (by exact_mod_cast hb₀) (by exact_mod_cast hsize)
    (by omega) (by exact_mod_cast hfit)
  have hbr : (0:ℝ) < b := by positivity
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsqrtd : sqrt d ≤ (d:ℝ) := by
    have hs := sq_sqrt hd0.le
    have hs1 : 1 ≤ sqrt d := by simpa using sqrt_le_sqrt hd1
    nlinarith
  have hrat : sqrt d/(b:ℝ)^2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hbr)]
    nlinarith [sq_nonneg ((d:ℝ)-1),sq_nonneg ((b:ℝ)-1)]
  rw [min_eq_right hrat] at hfin
  have hρpow : ρ ^ d = exp (-((d:ℝ)*p^2)) := by
    rw [hp2, mul_neg,neg_neg,exp_nat_mul,exp_log hρ]
  have hdp : (d:ℝ)*p^2 ≤ p*t N+p^2 := calc
    _ ≤ (t N/p+1)*p^2 := mul_le_mul_of_nonneg_right hdu (sq_nonneg _)
    _ = _ := by field_simp
  have hpow : exp (-(p*t N+p^2)) ≤ ρ^d := hρpow ▸ exp_le_exp.mpr (by linarith)
  have hs : sqrt (t N) ≤ sqrt d*sqrt p := by
    rw [← sqrt_mul hd0.le]
    exact sqrt_le_sqrt htd
  have hX2 : X^2=exp (p*t N) := by
    dsimp [X]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb2 : (b:ℝ)^2 ≤ 4*exp (p*t N) := calc
    _ ≤ (2*X)^2 := by gcongr
    _ = _ := by rw [mul_pow,hX2]; ring
  have hrat' : sqrt (t N)/(4*sqrt p*exp (p*t N)) ≤ sqrt d/(b:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (sqrt d*sqrt p)*(4*exp (p*t N)) := by gcongr
      _ = _ := by ring
  change C*N*sqrt (t N)*exp (-(2*p*t N)) ≤ (f N:ℝ)
  calc
    _ = F*(N:ℝ)*exp (-(p*t N+p^2))*(sqrt (t N)/(4*sqrt p*exp (p*t N))) := by
      dsimp [C]
      rw [show -(2*p*t N) = -(p*t N) + -(p*t N) by ring, exp_add,
        show -(p*t N+p^2) = -(p^2) + -(p*t N) by ring,exp_add,exp_neg (p*t N)]
      ring
    _ ≤ F*(N:ℝ)*ρ^d*(sqrt d/(b:ℝ)^2) := by gcongr
    _ ≤ _ := hfin

/-- Optimizing independent slabs at the exact limiting coefficient. -/
theorem exact_lower (f : ℕ → ℕ) {ρ F : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hF : 0 < F)
    (h : ∀ d b N : ℕ, 0 < d → 2 ≤ b → d^2 ≤ b → 0 < N → N ≤ b^(2*d) →
      F*(N:ℝ)*ρ^d*min 1 (sqrt d/(b:ℝ)^2) ≤ f N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*sqrt (sqrt (log N))*exp (-(2*sqrt (log (1/ρ))*sqrt (log N))) ≤ f N :=
  exact_lower_of_threshold f hρ hρ1 hF 0 (fun d b N hd hb _ => h d b N hd hb)

end Erdos142SlabAsymptotic
