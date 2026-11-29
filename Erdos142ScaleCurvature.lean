import Erdos142PeriodicWindows

/-! A loss at one doubling must measurably decrease again in a bounded
forward window, uniformly over the starting integer. This gives a
three-scale criterion for the periodic asymptotic. -/
noncomputable section
namespace Erdos142ScaleCurvature
open Finset Filter Real Erdos142General Erdos142General.Periodic
open scoped Topology Asymptotics

/-- Control of successive decreases bounds the initial loss by the average
loss and a term linear in the number of doublings. -/
theorem window {k n J : ℕ} (hk : 3≤k) (hn : 0<n) {δ : ℝ} (dn : 0≤δ)
    (steps : ∀i<J,doublingLoss k (2^i*n) ≤ doublingLoss k (2^(i+1)*n)+δ) :
    (J:ℝ)*doublingLoss k n ≤ log 2+4*sqrt ((J:ℝ)*log 2)+J^2*δ := by
  have all (i : ℕ) (hi : i≤J) : doublingLoss k n ≤ doublingLoss k (2^i*n)+i*δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b := steps i (by omega)
      push_cast
      linarith
  have per (i) (hi : i∈range J) : doublingLoss k n ≤ doublingLoss k (2^i*n)+(J:ℝ)*δ := by
    have lo := (mem_range.mp hi).le
    exact (all i lo).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast lo) dn) _)
  have total := sum_le_sum per
  rw [sum_add_distrib] at total
  simp only [sum_const,card_range,nsmul_eq_mul] at total
  nlinarith only [total,sum_doublingLoss hk hn J]

private theorem normalization {k n : ℕ} (hk : 2≤k) (hn : 0<n) :
    exp (-doublingLoss k n)=(r k (2*n):ℝ)/(2*r k n) := by
  rw [doublingLoss,neg_sub,exp_sub,exp_log (density_pos hk (by positivity)),
    exp_log (density_pos hk hn)]
  unfold density
  push_cast
  have np : (0:ℝ)<n := by exact_mod_cast hn
  field_simp

/-- It suffices to rule out a fixed downward change in the logarithmic
doubling loss between n, 2n and 4n, at all sufficiently large n. -/
theorem canonical_iff {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
      ∀δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,doublingLoss k n≤doublingLoss k (2*n)+δ := by
  rw [canonical_iff_doubling hk]
  have normeq : (fun n : ℕ=>exp (-doublingLoss k n)) =ᶠ[atTop]
        (fun n : ℕ=>(r k (2*n):ℝ)/(2*r k n)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn using normalization (by omega) hn
  constructor
  · intro converges δ dp
    have h : Tendsto (fun n : ℕ=>exp (-doublingLoss k n)) atTop (𝓝 1) :=
      converges.congr' normeq.symm
    have hl := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp h
    have zero : Tendsto (doublingLoss k) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_exp,Real.log_one,neg_zero,neg_neg] using hl.neg
    filter_upwards [zero.eventually_lt_const dp,eventually_ge_atTop 1] with n small hn
    have := doublingLoss_nonneg (k:=k) (n:=2*n) (by omega) (by omega)
    linarith
  · intro noDrop
    have toZero : Tendsto (doublingLoss k) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      obtain ⟨J,high⟩ := exists_nat_gt (max 1 (max (4/ε) (256/ε^2)))
      have jr : (1:ℝ)<J := (le_max_left ..).trans_lt high
      have jp : (0:ℝ)<J := by linarith
      have first : (4:ℝ)<ε*J := by
        have := (le_max_left (4/ε) (256/ε^2)).trans (le_max_right 1 _) |>.trans_lt high
        have := (div_lt_iff₀ ep).mp this
        linarith
      have squared : (256:ℝ)<J*ε^2 := by
        have := (le_max_right (4/ε) (256/ε^2)).trans (le_max_right 1 _) |>.trans_lt high
        exact (div_lt_iff₀ (sq_pos_of_pos ep)).mp this
      have logBound : log 2≤1 := log_two_lt_d9.le.trans (by norm_num)
      have root : sqrt ((J:ℝ)*log 2)≤ε*J/16 := by
        apply sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        nlinarith only [mul_le_mul_of_nonneg_left logBound jp.le,
          mul_le_mul_of_nonneg_left squared.le jp.le]
      let δ := ε/(4*J)
      have dp : 0<δ := div_pos ep (by positivity)
      have steps (i : Fin J) : ∀ᶠ n : ℕ in atTop,
          doublingLoss k (2^i.val*n)≤doublingLoss k (2^(i.val+1)*n)+δ := by
        have go : Tendsto (fun n : ℕ=>2^i.val*n) atTop atTop := by
          apply tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n (by positivity : 0<2^i.val))
          exact tendsto_id
        simpa only [pow_succ',Nat.mul_assoc] using go.eventually (noDrop δ dp)
      filter_upwards [Filter.eventually_all.mpr steps,eventually_ge_atTop 1] with n all hn
      have bound := window hk hn dp.le (fun i hi=>all (⟨i,hi⟩ : Fin J))
      have ident : (J:ℝ)^2*δ=ε*J/4 := by dsimp [δ]; field_simp
      rw [ident] at bound
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (doublingLoss_nonneg (by omega) hn)]
      apply (mul_lt_mul_iff_right₀ jp).mp
      nlinarith only [bound,root,first,logBound]
    have expLimit := Real.continuous_exp.continuousAt.tendsto.comp toZero.neg
    have limit : Tendsto (fun n : ℕ=>exp (-doublingLoss k n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,neg_zero,Real.exp_zero] using expLimit
    exact limit.congr' normeq

end Erdos142ScaleCurvature
