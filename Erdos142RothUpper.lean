import Erdos142RothFourier
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An explicit form of the classical double-logarithmic upper bound for Roth numbers. -/

namespace Erdos142RothUpper
open Erdos142RothFourier

/-- Consecutive scales allow the quadratic Fourier increment to fit in a progression
of exactly the preceding length. -/
def scale (n : ℕ) := 4^(4^n)

private theorem scale_succ (n : ℕ) : scale (n+1) = (scale n)^4 := by
  rw [scale, pow_succ, pow_mul]
  rfl

private theorem square_le_scale (n : ℕ) : (n+2)^2 ≤ scale n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [scale_succ]
    have h : n+1+2 ≤ (n+2)^2 := by nlinarith
    have hh : n+1+2 ≤ scale n := h.trans ih
    have hpos : 1 ≤ scale n := by omega
    exact (Nat.pow_le_pow_left hh 2).trans (Nat.pow_le_pow_right hpos (by decide))

private theorem scale_pos (n : ℕ) : 0<scale n := by unfold scale; positivity

private theorem four_dvd_scale (n : ℕ) : 4 ∣ scale n := by
  exact dvd_pow_self _ (by positivity : 4^n ≠ 0)

/-- Quantitative density decay on the doubly exponential scales. -/
theorem scale_upper (n : ℕ) :
    (rothNumberNat (scale n):ℝ)*((n:ℝ)+1) ≤ 512*scale n := by
  induction n with
  | zero =>
    have h : (rothNumberNat (scale 0):ℝ) ≤ scale 0 := by exact_mod_cast rothNumberNat_le _
    simp only [Nat.cast_zero, zero_add, mul_one]
    linarith
  | succ n ih =>
    let M := scale n
    have hM : 0<M := scale_pos n
    have hMR : 0<(M:ℝ) := by exact_mod_cast hM
    let p : ℝ := rothNumberNat (M^4)/(M:ℝ)^4
    have hd : p*(M:ℝ)^4=rothNumberNat (M^4) := by
      dsimp [p]
      field_simp
    rw [scale_succ]
    change (rothNumberNat (M^4):ℝ)*((↑(n+1 : ℕ):ℝ)+1) ≤ 512*↑(M^4 : ℕ)
    push_cast
    rw [←hd]
    by_contra! h
    have hpbig : 512 < p*((n:ℝ)+2) := by
      apply lt_of_mul_lt_mul_right (a := (M:ℝ)^4) _ (by positivity)
      nlinarith only [h]
    have hp : 0<p := by
      by_contra! hh
      have := mul_nonpos_of_nonpos_of_nonneg hh (by positivity : 0≤(n:ℝ)+2)
      linarith
    have hM2 : ((n:ℝ)+2)^2 ≤ M := by exact_mod_cast square_le_scale n
    have hsize : 6400 ≤ p^2*M := by
      nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤512) hpbig,
        mul_le_mul_of_nonneg_left hM2 (sq_nonneg p)]
    have hi := roth_increment hM (four_dvd_scale n) hp hd hsize
    change (rothNumberNat M:ℝ)*((n:ℝ)+1) ≤ 512*M at ih
    have h512 : (p+p^2/256)*((n:ℝ)+1) ≤ 512 := by
      apply le_of_mul_le_mul_right (a := (M:ℝ)) _ hMR
      nlinarith only [ih, mul_le_mul_of_nonneg_right hi (show 0≤(n:ℝ)+1 by positivity)]
    have h256 : 256 ≤ p*((n:ℝ)+1) := by nlinarith [mul_nonneg hp.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
    nlinarith only [h512,hpbig,mul_le_mul_of_nonneg_left h256 hp.le]

private theorem sandwich {N : ℕ} (hN : 4 ≤ N) :
    ∃ n : ℕ, scale n ≤ N ∧ N < scale (n+1) := by
  have hex : ∃ j, N < scale j := by
    refine ⟨N, lt_of_lt_of_le ?_ (square_le_scale N)⟩
    nlinarith
  let j := Nat.find hex
  have hj : N < scale j := Nat.find_spec hex
  have hj0 : j≠0 := by
    intro he
    rw [he] at hj
    exact (Nat.not_lt_of_ge hN) (show N<4 from hj)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨n, ?_, by simpa [hn] using hj⟩
  exact Nat.le_of_not_gt (Nat.find_min hex (show n<j by omega))

private theorem block_transfer {M N : ℕ} (hM : 0<M) (hMN : M≤N) :
    (rothNumberNat N : ℝ)*M ≤ 2*(N:ℝ)*rothNumberNat M := by
  let k := N/M+1
  have hfloor := Nat.div_add_mod N M
  have hres := Nat.mod_lt N hM
  have h1 : N ≤ k*M := by dsimp [k]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/M) M]; omega
  have h2 : k*M ≤ 2*N := by dsimp [k]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/M) M]; omega
  have hcard := (rothNumberNat.monotone h1).trans (blocks_le k M)
  have hmul : rothNumberNat N*M ≤ 2*N*rothNumberNat M := by
    calc
      _ ≤ k*rothNumberNat M*M := Nat.mul_le_mul_right _ hcard
      _ = (k*M)*rothNumberNat M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  exact_mod_cast hmul

/-- An explicit quantitative upper bound for all intervals of length at least four. -/
theorem roth_mul_log_log_le {N : ℕ} (hN : 4 ≤ N) :
    (rothNumberNat N : ℝ)*Real.log (Real.log (N:ℝ)) ≤ 2048*N := by
  obtain ⟨n,hlo,hhi⟩ := sandwich hN
  have hNR : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hhiR : (N:ℝ) ≤ (4:ℝ)^(4^(n+1)) := by exact_mod_cast hhi.le
  have hlog := Real.log_le_log (Real.log_pos hNR) (Real.log_le_log (by positivity : 0<(N:ℝ)) hhiR)
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<4)).ne',
    Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have h4 : Real.log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h44 : Real.log (Real.log 4) ≤ 1/2 := by
    linarith [Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num : (1:ℝ)<4))]
  have hlog' : Real.log (Real.log (N:ℝ)) ≤ 2*((n:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0≤(n:ℝ)+1)]
  have ht := block_transfer (scale_pos n) hlo
  have hs := scale_upper n
  have hM : 0<(scale n:ℝ) := by exact_mod_cast scale_pos n
  have hr := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (rothNumberNat N) : (0:ℝ)≤_)
  apply le_of_mul_le_mul_right (a := (scale n:ℝ)) _ hM
  nlinarith only [mul_le_mul_of_nonneg_right hr hM.le,
    mul_le_mul_of_nonneg_right ht (by positivity : 0≤2*((n:ℝ)+1)),
    mul_le_mul_of_nonneg_left hs (by positivity : 0≤4*(N:ℝ))]

/-- The quotient version of the classical double-logarithmic estimate. -/
theorem roth_le_div_log_log {N : ℕ} (hN : 4 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 2048*N/Real.log (Real.log (N:ℝ)) := by
  have h3N : (3:ℝ)<N := by exact_mod_cast (show 3<N by omega)
  have hNR : 0<(N:ℝ) := by linarith
  have h1 : 1<Real.log (N:ℝ) := (Real.lt_log_iff_exp_lt hNR).mpr (Real.exp_one_lt_three.trans h3N)
  exact (le_div_iff₀ (Real.log_pos h1)).mpr (roth_mul_log_log_le hN)

end Erdos142RothUpper
