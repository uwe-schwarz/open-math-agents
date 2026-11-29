import Erdos142DigitPotential
import Erdos142QuarticResult

/-! Seven-term progression-free sets from the four-symbol quartic digit score. -/
noncomputable section
namespace Erdos142DigitPotentialResult
open Real Filter Finset Erdos142FlexibleRadix Erdos142SlabResult

def exponent : ℝ := log 4 / log 36

/-- Every smaller power is available uniformly in the length of the interval. -/
theorem at_length {s : ℝ} (hs : 0 ≤ s) (hs' : s<exponent) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, 0<N → ∃ A : Finset ℕ, A⊆range N ∧
      Admits 7 4 0 A ∧ (N:ℝ)^s≤K*A.card := by
  let g := log 4 - log 36*s
  have gp : 0<g := by
    have e := (lt_div_iff₀ (log_pos (show (1:ℝ)<36 by norm_num))).mp hs'
    dsimp [g]
    linarith
  have grow : Tendsto (fun n : ℕ => exp (g*(n:ℝ))/(n:ℝ)) atTop atTop := by
    simpa only [rpow_one,Function.comp_def] using
      (tendsto_exp_mul_div_rpow_atTop (1:ℝ) g gp).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,cost⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (grow.eventually_ge_atTop (2*(16:ℝ)^s))).exists
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have cc : (16:ℝ)^s*((n:ℝ)+1) ≤ exp (g*n) := by
    have h := (le_div_iff₀ (by linarith : 0<(n:ℝ))).mp cost
    nlinarith [mul_nonneg (rpow_nonneg (by norm_num : (0:ℝ)≤16) s) (sub_nonneg.mpr hn')]
  obtain ⟨A,sub,ok,ct⟩ := Erdos142DigitPotential.seven n
  have base : radix 4 0=16 := by rw [radix_plain _ (by decide)]; decide
  have large : ((radix 4 0*36^n:ℕ):ℝ)^s ≤ A.card := by
    have ct' : (4:ℝ)^n≤((n:ℝ)+1)*A.card := by exact_mod_cast ct
    have plus : 0<(n:ℝ)+1 := by positivity
    apply (le_of_mul_le_mul_right (a := (n:ℝ)+1) ?_ plus)
    apply le_trans _ (by simpa [mul_comm] using ct')
    rw [base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      mul_rpow (by norm_num) (by positivity),rpow_def_of_pos (by positivity : 0<(36:ℝ)^n)]
    calc
      _ = ((16:ℝ)^s*((n:ℝ)+1)) * exp (log 36*s*n) := by rw [log_pow]; ring_nf
      _ ≤ exp (g*n)*exp (log 36*s*n) := by gcongr
      _ = (4:ℝ)^n := by
        rw [←exp_add,show g*n + log 36*s*n=(n:ℝ)*log 4 by dsimp [g]; ring,
          exp_nat_mul,exp_log (by norm_num)]
  let K := ((radix 4 0*36^n:ℕ):ℝ)^s
  refine ⟨K,by dsimp [K]; positivity,fun _ hN => ?_⟩
  exact Erdos142PatternPowers.at_length (by positivity) sub ok hs large hN

/-- The admissible leading coefficient uses the limiting exponent log 4/log 36. -/
theorem seven {C : ℝ}
    (hC : 3*(4*log (14/9)*log 4*(1-exponent))^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r 7 N := by
  let f := fun s : ℝ => 3*(4*log (14/9)*log 4*(1-s))^((3:ℝ)⁻¹)
  have cont : Continuous f := by dsimp [f]; fun_prop (disch := norm_num)
  have ep : 0<exponent := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have e1 : exponent<1 :=
    (div_lt_one (log_pos (by norm_num : (1:ℝ)<36))).mpr (log_lt_log (by norm_num) (by norm_num))
  obtain ⟨d,dp,hd⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=exponent))
    (C-f exponent) (sub_pos.mpr hC)
  let s := exponent-min (exponent/2) (d/2)
  have sp : 0<s := by dsimp [s]; linarith [min_le_left (exponent/2) (d/2)]
  have se : s<exponent := by dsimp [s]; linarith [lt_min (by linarith : 0<exponent/2) (by linarith : 0<d/2)]
  have close : dist s exponent<d := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr se)]
    dsimp [s]
    linarith [min_le_right (exponent/2) (d/2)]
  have ff := hd close
  rw [Real.dist_eq,abs_lt] at ff
  have fs : f s<C := by linarith [ff.2]
  obtain ⟨K,kp,hK⟩ := at_length sp.le se
  have wp : 0<1-s := by linarith
  have inn := Erdos142PatternPowers.scale_of_power (P:=Admits 7 4 0) wp.le kp
    (fun N hN => by simpa only [sub_sub_cancel] using hK N hN)
  apply Erdos142QuarticResult.relax_coefficient (by decide : 0<3)
    (Erdos142QuarticResult.two_layers (by decide : 5≤7) wp inn)
  change 3*(2*log (14/9)*(2*log 4*(1-s)))^((3:ℝ)⁻¹)<C
  convert fs using 1
  dsimp [f]
  ring_nf

end Erdos142DigitPotentialResult
