import Erdos142BohrUpper
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Interval transfer and explicit inversion for an inverse-density-squared
cyclic Roth bound with one additional logarithm. -/

noncomputable section
namespace Erdos142BohrSharp

open Real Filter Erdos142BohrUpper

def CapBound (C : ℝ) : Prop :=
  ∀ P : ℕ, P.Prime → 2<P → ∀ A : Finset (ZMod P), A.Nonempty →
    ThreeAPFree (A : Set (ZMod P)) →
    let u := (P:ℝ)/A.card
    log P ≤ C*u^2*(1+log u)

/-- For u above the square-root threshold the conclusion is immediate;
below it, log u is bounded by the logarithm of the input scale. -/
theorem invert {L C u : ℝ} (hL : 1≤L) (hC : 1≤C) (hu : 0<u)
    (h : L≤C*u^2*(1+log u)) : 1/u ≤ sqrt C*sqrt ((1+log L)/L) := by
  have hlog : 0≤log L := log_nonneg hL
  have lpos : 0<L := by linarith
  have hC' : 0≤C := by linarith
  have hh : L≤C*u^2*(1+log L) := by
    by_cases small : u ≤ sqrt L
    · have uc : u≤L := small.trans (Real.sqrt_le_iff.mpr ⟨lpos.le,le_self_pow₀ hL (by decide : 2≠0)⟩)
      have inc := log_le_log hu uc
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have ss : L≤u^2 := (Real.sqrt_le_iff.mp (le_of_not_ge small)).2
      calc
        _ ≤ u^2 := ss
        _ = 1*u^2*1 := by ring
        _ ≤ _ := by gcongr; linarith
  rw [←sqrt_mul hC']
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,one_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
  calc
    (1:ℝ) ≤ (C*u^2*(1+log L))/L := (one_le_div lpos).mpr hh
    _ = _ := by ring

/-- The exact interval inequality at every N ≥ 3, using a prime between
2N and 4N and preserving the extremal cardinality under reduction. -/
theorem roth_bound {C : ℝ} (hC : 1≤C) (cap : CapBound C) {N : ℕ} (hN : 3≤N) :
    (rothNumberNat N:ℝ) ≤ 4*sqrt C*N*sqrt ((1+log (log N))/log N) := by
  obtain ⟨P,hP,hl,hh,A,ne,hcard,free⟩ := exists_prime_cap N (by omega)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : (0:ℝ)<P := by exact_mod_cast hP.pos
  have ha : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have pn : (P:ℝ)≤4*N := by exact_mod_cast hh
  have logn : 1≤log (N:ℝ) :=
    (Real.le_log_iff_exp_le hn).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN))
  let u := (P:ℝ)/A.card
  have hlog := (Real.log_le_log hn (by exact_mod_cast (show N≤P by omega))).trans
    (cap P hP (by omega) A ne free)
  have bound := invert logn hC (show 0<u by dsimp [u]; positivity) hlog
  calc
    (rothNumberNat N:ℝ) = (P:ℝ)*(1/u) := by rw [←hcard]; dsimp [u]; field_simp
    _ ≤ (P:ℝ)*(sqrt C*sqrt ((1+log (log N))/log N)) := by gcongr
    _ ≤ (4*N)*(sqrt C*sqrt ((1+log (log N))/log N)) := by gcongr
    _ = _ := by ring

theorem r_three_bound {C : ℝ} (hC : 1≤C) (cap : CapBound C) {N : ℕ} (hN : 3≤N) :
    (Erdos142General.r 3 N:ℝ) ≤ 4*sqrt C*N*sqrt ((1+log (log N))/log N) := by
  simpa only [r_three_eq_roth] using roth_bound hC cap hN

theorem r_three_explicit (cap : CapBound (10^18)) {N : ℕ} (hN : 3≤N) :
    (Erdos142General.r 3 N:ℝ) ≤ (4*10^9)*N*sqrt ((1+log (log N))/log N) := by
  have v : sqrt ((10:ℝ)^18)=10^9 := by norm_num
  simpa only [v] using r_three_bound (by norm_num : (1:ℝ)≤10^18) cap hN

end Erdos142BohrSharp
