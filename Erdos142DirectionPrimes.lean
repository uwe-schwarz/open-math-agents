import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! An effective prime modulus coprime to a finite family of directions. -/
namespace Erdos142DirectionPrimes
open Finset Real

lemma theta_quarter {n : ℕ} (hn : 100^4 ≤ n) :
    (n:ℝ)/4 ≤ Chebyshev.theta n := by
  let u := √(√(n:ℝ))
  have hu : 0≤u := Real.sqrt_nonneg _
  have square : u^2=√(n:ℝ) := sq_sqrt (sqrt_nonneg _)
  have fourth : u^4=(n:ℝ) := by
    rw [show u^4=(u^2)^2 by ring,square,sq_sqrt (Nat.cast_nonneg _)]
  have ub : 100≤u := by
    by_contra! h
    have bad := pow_lt_pow_left₀ h hu (by decide : 4≠0)
    rw [fourth] at bad
    have natbd : (100:ℝ)^4≤n := by exact_mod_cast hn
    exact bad.not_ge natbd
  have up : 0<u := by linarith
  have logu : log u≤u := by linarith only [log_le_sub_one_of_pos up]
  have one : 1≤u^4 := one_le_pow₀ (show 1≤u by linarith)
  have logn : log (n:ℝ)≤4*u := by rw [←fourth,log_pow]; norm_num; linarith
  have next : log ((n:ℝ)+1)≤1+4*u := by
    refine (log_le_log (by positivity) (show (n:ℝ)+1≤2*n by linarith only [fourth,one])).trans ?_
    rw [log_mul (by norm_num) (by linarith only [one,fourth] : (n:ℝ)≠0)]
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),logn]
  have half : (1/2:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
  have b := Chebyshev.theta_ge n
  have error := mul_le_mul_of_nonneg_left logn (show 0≤2*√(n:ℝ) by positivity)
  have lower := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) n)
  have cubic := mul_le_mul_of_nonneg_right ub (pow_nonneg hu 3)
  have small := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) (show 1≤u by linarith)) hu
  rw [←square] at error b
  nlinarith only [error,b,lower,cubic,small,fourth,next,ub]

/-- Some prime at most `max (100^4) (4 |D| ceil(log(N+1))+1)` divides
none of the positive integers in `D`, provided each is at most `N`. -/
theorem omitted_prime (D : Finset ℕ) (N : ℕ) (positive : ∀ d∈D, 0<d)
    (size : ∀ d∈D, d≤N) : ∃ p : ℕ, p.Prime ∧
    p≤max (100^4) (4*D.card*⌈log ((N:ℝ)+1)⌉₊+1) ∧ ∀ d∈D, ¬p∣d := by
  classical
  let H := max (100^4) (4*D.card*⌈log ((N:ℝ)+1)⌉₊+1)
  by_contra! all
  have divides : primorial H ∣ ∏ d∈D,d := by
    unfold primorial
    apply Finset.prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    obtain ⟨d,hd,dv⟩ := all p hprime (Nat.le_of_lt_succ (mem_range.mp hp))
    exact dv.trans (dvd_prod_of_mem id hd)
  have pos : 0<∏ d∈D,d := Finset.prod_pos positive
  have upper : (∏d∈D,d)≤(N+1)^D.card := by
    calc _ ≤ ∏ _d∈D, (N+1) := prod_le_prod (fun d hd => (size d hd).trans N.le_succ)
         _ = _ := by simp
  have cap := (Nat.le_of_dvd pos divides).trans upper
  have logbd := log_le_log (show 0<(primorial H:ℝ) by exact_mod_cast primorial_pos H)
    (show (primorial H:ℝ)≤(((N+1)^D.card:ℕ):ℝ) by exact_mod_cast cap)
  push_cast at logbd
  rw [log_pow] at logbd
  have low := theta_quarter (show 100^4≤H from le_max_left _ _)
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at low
  have ceil := Nat.le_ceil (log ((N:ℝ)+1))
  have ab : 4*(D.card:ℝ)*⌈log ((N:ℝ)+1)⌉₊+1 ≤ H := by
    have h : 4*D.card*⌈log ((N:ℝ)+1)⌉₊+1≤H := le_max_right _ _
    exact_mod_cast h
  nlinarith only [ab,low,logbd,mul_le_mul_of_nonneg_left ceil (Nat.cast_nonneg (α:=ℝ) D.card)]

end Erdos142DirectionPrimes
