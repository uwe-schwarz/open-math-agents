import DensityHalesJewett.Main
import Erdos142PeriodicDensity
import Mathlib.Data.Nat.Find

/-! The explicit Szemerédi bound of the DensityHalesJewett project applied
to the same interval extremum as the lower bounds. -/

namespace Erdos142General

open Finset Filter
open scoped Topology

/-- Beyond this explicit threshold the extremal density is strictly below δ. -/
theorem density_lt_of_ack {k N : ℕ} (hk : 3≤k) {δ : ℝ} (hd : 0<δ)
    (hn : ack (4*k+1) (k+⌈1/δ⌉₊) ≤ N) : (r k N:ℝ)<δ*N := by
  obtain ⟨A,hA,hP,hcard⟩ := r_spec (by omega : 0<k) N
  by_contra! h
  obtain ⟨P,hsub⟩ := Combinatorics.ArithmeticProgression.exists_of_density_nat hk hd hn A hA
    (hcard ▸ h)
  apply P.diff_ne_zero
  exact hP P.start P.diff (fun j hj => by
    exact hsub (⟨j,hj⟩ : Fin k))

/-- The largest reciprocal-density parameter certified at N by the Ackermann threshold. -/
def inverseDensityLevel (k N : ℕ) : ℕ := Nat.findGreatest (fun j => ack (4*k+1) (k+j) ≤ N) N

theorem inverseDensityLevel_tendsto (k : ℕ) : Tendsto (inverseDensityLevel k) atTop atTop := by
  refine tendsto_atTop.2 (fun j => ?_)
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (ack (4*k+1) (k+j))] with N hN ha
  exact Nat.le_findGreatest hN ha

/-- Evaluating the inverse threshold gives an integer-valued upper certificate. -/
theorem inverseDensityLevel_mul_lt {k N : ℕ} (hk : 3≤k)
    (hN : ack (4*k+1) (k+1)≤N) : inverseDensityLevel k N*r k N<N := by
  have hn : 1≤N := (ack_pos _ _).trans_le hN
  let L := inverseDensityLevel k N
  have hL : 1≤L := Nat.le_findGreatest hn hN
  have hbound : ack (4*k+1) (k+L)≤N :=
    Nat.findGreatest_spec (P:=fun j => ack (4*k+1) (k+j)≤N) hn hN
  have hpos : 0<(L:ℝ) := by exact_mod_cast hL
  have he : ⌈1/(1/(L:ℝ))⌉₊=L := by simp
  obtain hh := density_lt_of_ack hk (one_div_pos.mpr hpos) (he ▸ hbound)
  have hlt : (L:ℝ)*(r k N:ℝ)<N := by
    rw [one_div,← div_eq_inv_mul,lt_div_iff₀ hpos] at hh
    simpa only [mul_comm] using hh
  exact_mod_cast hlt

theorem density_tendsto_zero {k : ℕ} (hk : 3≤k) :
    Tendsto (Periodic.density k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop (ack (4*k+1) (k+⌈1/ε⌉₊)),eventually_ge_atTop (1:ℕ)]
    with N hn hp
  have hm : 0≤Periodic.density k N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hm]
  exact (div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ)<N)).mpr (density_lt_of_ack hk he hn)

/-- Vanishing periodic density at growing step cutoff. -/
theorem rho_tendsto_zero {k : ℕ} (hk : 3≤k) : Tendsto (Periodic.rho k) atTop (𝓝 0) := by
  have arg : Tendsto (fun D : ℕ => (k-1)*D+1) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop n] with D hD
    exact hD.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<k-1)).trans (Nat.le_succ _))
  apply squeeze_zero (fun D => ?_) (fun D => Periodic.unrestricted_upper (k:=k) (D:=D) (by omega))
    ((density_tendsto_zero hk).comp arg)
  exact (Periodic.unrestricted_lower (k:=k) (n:=1) (D:=D) (by omega) (by omega)).trans'
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Erdos142General
