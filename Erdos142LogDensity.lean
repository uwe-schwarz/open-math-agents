import Erdos142PeriodicWindows
import Erdos142GeneralUpper

/-! At every length, the logarithm of the reciprocal extremal density can be
approximated with vanishing relative error by a strictly shorter finite word.
The shortening parameter is selected using only a logarithmic-size pilot. -/
noncomputable section
namespace Erdos142LogDensity
open Erdos142General Erdos142General.Periodic Real Filter Asymptotics
open scoped Topology Asymptotics

def pilot (N : ℕ) := Nat.log 2 N + 1
def saving (k N : ℕ) := min (Nat.log 4 N) (Nat.log 2 (pilot N / r k (pilot N)))
def cutoff (k N : ℕ) := N / 2^(2*saving k N)
def length (k N : ℕ) := 2^(saving k N)*cutoff k N
def estimate (k N : ℕ) := -log (trialDensity k (cutoff k N) (saving k N))
def actual (k N : ℕ) := -log (density k N)

private theorem logn_top {b : ℕ} (hb : 1<b) : Tendsto (Nat.log b) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (b^a)] with n hn
  exact Nat.le_log_of_pow_le hb hn

theorem saving_top {k : ℕ} (hk : 3≤k) : Tendsto (saving k) atTop atTop := by
  have pilotTop : Tendsto pilot atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (Nat.log 2 n)) (logn_top (by decide))
  apply tendsto_atTop.2
  intro a
  filter_upwards [(logn_top (by decide : 1<4)).eventually_ge_atTop a,
    pilotTop.eventually_ge_atTop (ack (4*k+1) (k+⌈1/((2:ℝ)^a)⁻¹⌉₊))] with N small big
  apply le_min small
  apply Nat.le_log_of_pow_le (by decide)
  have hr := r_pos (k:=k) (by omega) (show 0<pilot N by unfold pilot; omega)
  apply (Nat.le_div_iff_mul_le hr).mpr
  have bound := density_lt_of_ack (k:=k) (δ:=((2:ℝ)^a)⁻¹) hk (by positivity) big
  rw [←div_eq_inv_mul] at bound
  have whole := (lt_div_iff₀ (by positivity)).mp bound
  exact_mod_cast (show (2:ℝ)^a*r k (pilot N) ≤ pilot N by linarith)

private theorem power_fit {k N : ℕ} (hn : 0<N) :
    2^(2*saving k N)≤N := by
  rw [pow_mul]
  change 4^(saving k N)≤N
  exact (Nat.pow_le_pow_right (by decide) (min_le_left ..)).trans (Nat.pow_log_le_self 4 hn.ne')

private theorem band {k N : ℕ} (hn : 0<N) :
    0<cutoff k N ∧ 2^(2*saving k N)*cutoff k N≤N ∧
      N≤2^(2*saving k N+1)*cutoff k N := by
  let b := 2^(2*saving k N)
  have bp : 0<b := by dsimp [b]; positivity
  have one : 1≤N/b := (Nat.le_div_iff_mul_le bp).mpr (by simpa [b] using (power_fit (k:=k) hn))
  change 0<N/b at one
  have lo := Nat.div_mul_le_self N b
  have hi := Nat.mod_lt N bp
  have id := Nat.mod_add_div N b
  have big := Nat.le_mul_of_pos_right b one
  unfold cutoff
  rw [pow_succ']
  change 0<N/b ∧ b*(N/b)≤N ∧ N≤2*b*(N/b)
  rw [Nat.mul_assoc 2 b]
  exact ⟨one,by simpa [Nat.mul_comm] using lo,by omega⟩

/-- Relative interval length of the word tends to zero. -/
theorem short_words {k : ℕ} (hk : 3≤k) :
    Tendsto (fun N : ℕ => (length k N:ℝ)/N) atTop (𝓝 0) := by
  have powTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).comp (saving_top hk)
  apply Filter.Tendsto.squeeze' (g:=fun _ : ℕ => (0:ℝ)) (h:=fun N => ((2:ℝ)^saving k N)⁻¹)
    tendsto_const_nhds (tendsto_inv_atTop_zero.comp powTop)
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have nr : 0<(N:ℝ) := by exact_mod_cast hn
    have lo := (band (k:=k) hn).2.1
    have natbound : length k N*2^saving k N≤N := by
      simpa only [length,two_mul,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lo
    rw [←one_div]
    apply (div_le_div_iff₀ nr (by positivity)).mpr
    simpa only [one_mul] using (show (length k N:ℝ)*2^saving k N≤N by exact_mod_cast natbound)

private theorem pilot_mass {k N : ℕ} (hk : 3≤k) (hn : 0<N) :
    (saving k N:ℝ)*log 2 ≤ actual k N+1 := by
  let m := pilot N
  have mp : 0<m := Nat.zero_lt_succ _
  have rp := r_pos (k:=k) (by omega) mp
  obtain ⟨A,fit,_,card⟩ := r_spec (k:=k) (by omega) m
  have rle : r k m≤m := by simpa [card] using Finset.card_le_card fit
  have dp : 0<m/r k m := (Nat.le_div_iff_mul_le rp).mpr (by simpa using rle)
  have bound : 2^saving k N≤m/r k m :=
    (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans (Nat.pow_log_le_self 2 dp.ne')
  have mass : (2:ℝ)^saving k N≤(m:ℝ)/r k m := by
    apply (le_div_iff₀ (by exact_mod_cast rp)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le rp).mp bound
  have h := log_le_log (by positivity) mass
  rw [log_pow,log_div (by exact_mod_cast mp.ne') (by exact_mod_cast rp.ne')] at h
  have pad := log_padding (k:=k) (by omega) hn m
  have le := log_le_log (rho_pos (k:=k) (by omega) m) (at_same_length (by omega) mp)
  have rang : m≤N := Nat.log_lt_self 2 hn.ne'
  have tiny : (m:ℝ)/N≤1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast rang)
  unfold actual
  unfold density at le
  rw [log_div (by exact_mod_cast rp.ne') (by exact_mod_cast mp.ne')] at le
  linarith

private theorem root_bound {k N : ℕ} (hk : 3≤k) (hn : 0<N) (ht : 1≤saving k N) :
    |estimate k N-actual k N| ≤ 11*sqrt (saving k N) := by
  let t := saving k N
  obtain ⟨dpos,lo,hi⟩ := band (k:=k) hn
  have bd := finite_band hk dpos t N ⟨lo,hi⟩
  have one : (1:ℝ)≤t := by exact_mod_cast ht
  have ln : log 2≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have floor : 1≤sqrt (t:ℝ) := by simpa using (sqrt_le_sqrt one)
  have powlo : 1≤(2:ℝ)^t := one_le_pow₀ (by norm_num)
  have a : 2/(2:ℝ)^t≤2 := div_le_self (by norm_num) powlo
  have b := mul_le_mul_of_nonneg_left ln (by positivity : 0≤(3:ℝ)*t+1)
  have c := sqrt_le_sqrt (show ((3*t+1:ℕ):ℝ)*log 2≤4*t by push_cast; linarith)
  rw [sqrt_mul (by norm_num : (0:ℝ)≤4)] at c
  have sq : sqrt 4=2 := by norm_num
  rw [sq] at c
  unfold estimate actual
  rw [neg_sub_neg,abs_sub_comm]
  linarith

/-- For each fixed progression length at least three the estimate has
vanishing relative error on the logarithm of the inverse density at all N. -/
theorem log_equivalent {k : ℕ} (hk : 3≤k) :
    estimate k ~[atTop] actual k := by
  apply isEquivalent_of_tendsto_one
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have lc : 0<log 2 := log_pos (by norm_num)
  have rootTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (saving_top hk))
  filter_upwards [rootTop.eventually_gt_atTop (22/(ε*log 2)),
      (tendsto_natCast_atTop_atTop.comp (saving_top hk)).eventually_gt_atTop (2/log 2),
      (saving_top hk).eventually_ge_atTop 1,eventually_gt_atTop 0] with N high many pos hn
  let t := (saving k N:ℝ)
  have tp : 0<t := by dsimp [t]; exact_mod_cast (show 0<saving k N by omega)
  have sq := sq_sqrt tp.le
  have rp := sqrt_pos.mpr tp
  have large : 2<t*log 2 := (div_lt_iff₀ lc).mp many
  have left := pilot_mass (k:=k) hk hn
  have bigger : t*log 2/2≤actual k N := by change t*log 2≤_ at left; linarith
  have den : 0<actual k N := lt_of_lt_of_le (by positivity) bigger
  have next : 22<sqrt t*(ε*log 2) := (div_lt_iff₀ (mul_pos he lc)).mp high
  have product := mul_lt_mul_of_pos_left next rp
  rw [←mul_assoc,←pow_two,sq] at product
  have bound : 11*sqrt t<ε*(t*log 2/2) := by linarith only [product]
  have err := root_bound hk hn pos
  change dist (estimate k N/actual k N) 1<ε
  rw [Real.dist_eq,div_sub_one den.ne',abs_div,abs_of_pos den,div_lt_iff₀ den]
  exact err.trans_lt (bound.trans_le (mul_le_mul_of_nonneg_left bigger he.le))

end Erdos142LogDensity
