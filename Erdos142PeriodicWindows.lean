import Erdos142PeriodicDensity
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Logarithmic error of short-step periodic extrapolation, averaged uniformly
over consecutive dyadic scales for every progression length. -/

noncomputable section
namespace Erdos142General.Periodic
open Finset Real Filter Asymptotics
open scoped Topology Asymptotics

private theorem low_digit {k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t) (M : ℕ) :
    rothNumberNat t * r k M ≤ r k (2*t*M) := by
  obtain ⟨D,sub,card,free⟩ := rothNumberNat_spec t
  rw [←card]
  apply r_modular_digits hk (2*t) (by omega) D (sub.trans (range_mono (by omega)))
  intro x hx y hy z hz e
  have h₁ := mem_range.mp (sub hx)
  have h₂ := mem_range.mp (sub hy)
  have h₃ := mem_range.mp (sub hz)
  rw [Nat.mod_eq_of_lt (show x+z<2*t by omega),Nat.mod_eq_of_lt (show y+y<2*t by omega)] at e
  exact free hx hy hz e

private def logDensity (k M j : ℕ) := log (density k (2^j*M))

private theorem decreasing {k M : ℕ} (hk : 2 ≤ k) (hM : 0 < M) :
    Antitone (logDensity k M) := by
  apply antitone_nat_of_succ_le
  intro j
  let n := 2^j*M
  have hn : 0<n := by dsimp [n]; positivity
  have hr : r k (2*n) ≤ 2*r k n := by simpa only [two_mul] using r_add_le k n n (by omega)
  unfold logDensity
  rw [pow_succ',Nat.mul_assoc]
  apply log_le_log (density_pos hk (by positivity))
  change (r k (2*n):ℝ)/(2*n:ℕ) ≤ (r k n:ℝ)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  push_cast
  apply (div_le_div_iff₀ (by positivity) hn').mpr
  have hr' : (r k (2*n):ℝ) ≤ 2*r k n := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_right hr' hn'.le]

private theorem total_loss {k M : ℕ} (hk : 3 ≤ k) (hM : 0<M) (J : ℕ) :
    logDensity k M 0 - logDensity k M J ≤ log 2+4*sqrt ((J:ℝ)*log 2) := by
  let t := 2^J
  have ht : 0<t := by dsimp [t]; positivity
  have pack := low_digit hk ht M
  have hb := Behrend.roth_lower_bound (N := t)
  let F := exp (-4*sqrt (log (t:ℝ)))/2
  have hf : 0<F := by dsimp [F]; positivity
  have hn : 0<(M:ℝ) := by exact_mod_cast hM
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hpack : (t:ℝ)*exp (-4*sqrt (log (t:ℝ)))*r k M ≤ r k (2*t*M) :=
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (by exact_mod_cast pack)
  have bound : density k M * F ≤ density k (2*t*M) := by
    unfold density
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    convert hpack using 1
    dsimp [F]
    field_simp
  have hh := log_le_log (mul_pos (density_pos (by omega) hM) hf) bound
  rw [log_mul (density_pos (by omega) hM).ne' hf.ne',show log F = -4*sqrt (log (t:ℝ))-log 2 by
    dsimp [F]; rw [log_div (exp_pos _).ne' (by norm_num),log_exp]] at hh
  have hm := decreasing (k:=k) (by omega) hM (Nat.le_succ J)
  unfold logDensity at *
  rw [pow_succ'] at hm
  change log (density k (2*t*M)) ≤ _ at hm
  simp only [pow_zero,one_mul]
  have hl : log (t:ℝ) = J*log 2 := by dsimp [t]; push_cast; rw [log_pow]
  rw [hl] at hh
  linarith

/-- Logarithmic decrease of the extremal density at one doubling. -/
def doublingLoss (k n : ℕ) := log (density k n)-log (density k (2*n))

theorem doublingLoss_nonneg {k n : ℕ} (hk : 2≤k) (hn : 0<n) :
    0≤doublingLoss k n := by
  have h := decreasing hk hn (show 0≤(1:ℕ) by decide)
  simpa [doublingLoss,logDensity] using sub_nonneg.mpr h

/-- The total loss has a sublinear bound over a dyadic window starting at
any positive integer. -/
theorem sum_doublingLoss {k n : ℕ} (hk : 3≤k) (hn : 0<n) (J : ℕ) :
    (∑i∈range J,doublingLoss k (2^i*n)) ≤ log 2+4*sqrt ((J:ℝ)*log 2) := by
  have telescope : (∑i∈range J,doublingLoss k (2^i*n))=logDensity k n 0-logDensity k n J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ,ih]
      simp only [doublingLoss,logDensity,pow_succ',Nat.mul_assoc]
      ring
  rw [telescope]
  exact total_loss hk hn J

private theorem window_sum (f : ℕ → ℝ) (hf : Antitone f) (J h : ℕ) :
    (∑ j ∈ range J, (f j - f (j+h))) ≤ h*(f 0-f (h+J)) := by
  have a := sum_range_add f J h
  have b := sum_range_add f h J
  rw [Nat.add_comm J h] at a
  rw [a] at b
  have swap : (∑ j ∈ range J, (f j-f (j+h))) = ∑ i ∈ range h, (f i-f (i+J)) := by
    simp only [sum_sub_distrib]
    simpa only [Nat.add_comm] using (show (∑j ∈ range J, f j)-(∑j ∈ range J, f (h+j)) =
      (∑i ∈ range h, f i)-(∑i ∈ range h, f (J+i)) by linarith)
  rw [swap]
  calc
    _ ≤ ∑ _i ∈ range h, (f 0-f (h+J)) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      linarith [hf (Nat.zero_le i),hf (show i+J≤h+J by omega)]
    _ = _ := by simp [mul_sub]

/-- Across any J dyadic starting lengths, a common-difference cutoff 2^h
times shorter than the extrapolated interval gives the following total error.
The starting length M does not enter the error bound. -/
theorem periodic_window {k M : ℕ} (hk : 3≤k) (hM : 0<M) (J h : ℕ) :
    (∑ j ∈ range J, |log (rho k (2^j*M)) - log (density k (2^(j+h)*M))|) ≤
      (J:ℝ)/(2:ℝ)^h + h*(log 2+4*sqrt (((h+J:ℕ):ℝ)*log 2)) := by
  have mono := decreasing (k:=k) (by omega) hM
  have one (j : ℕ) : |log (rho k (2^j*M)) - logDensity k M (j+h)| ≤
      1/(2:ℝ)^h+(logDensity k M j-logDensity k M (j+h)) := by
    let t := 2^j*M
    have ht : 0<t := by dsimp [t]; positivity
    have hpos : 0<(t:ℝ) := by exact_mod_cast ht
    have upper := log_le_log (rho_pos (k:=k) (by omega) t) (at_same_length (by omega) ht)
    have pad := log_padding (k:=k) (n:=2^h*t) (by omega) (by positivity) t
    have div : (t:ℝ)/(2^h*t:ℕ)=1/(2:ℝ)^h := by push_cast; field_simp
    rw [div] at pad
    have eqn : 2^(j+h)*M=2^h*t := by dsimp [t]; rw [pow_add]; ring
    have hv := mono (Nat.le_add_right j h)
    change logDensity k M j ≥ log (rho k t) at upper
    apply abs_le.mpr
    constructor
    · change _ ≤ log (rho k t)-log (density k (2^(j+h)*M))
      rw [eqn]
      linarith
    · linarith [show 0≤1/(2:ℝ)^h by positivity]
  calc
    _ ≤ ∑ j ∈ range J, (1/(2:ℝ)^h+(logDensity k M j-logDensity k M (j+h))) :=
      sum_le_sum (fun j _ => one j)
    _ = (J:ℝ)/(2:ℝ)^h + ∑ j ∈ range J, (logDensity k M j-logDensity k M (j+h)) := by
      rw [sum_add_distrib]; simp [div_eq_mul_inv]
    _ ≤ _ := add_le_add (le_refl _) ((window_sum _ mono J h).trans
      (mul_le_mul_of_nonneg_left (total_loss hk hM (h+J)) (Nat.cast_nonneg _)))


/-- Density estimated by a finite word with a cutoff on its progression steps. -/
def trialDensity (k D t : ℕ) : ℝ :=
  (localMax k D (2^t*D) : ℝ)/(2^t*D:ℕ)

private theorem trial_log {k D : ℕ} (hk : 2≤k) (hD : 0<D) (t : ℕ) :
    log (rho k D) ≤ log (trialDensity k D t) ∧
    log (trialDensity k D t) ≤ log (rho k D)+1/(2:ℝ)^t := by
  let L := 2^t*D
  have hL : 0<L := by dsimp [L]; positivity
  have pos : 0<(L:ℝ) := by exact_mod_cast hL
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hr := rho_pos hk D
  have lower := local_lower (k:=k) (L:=L) (D:=D) (by omega) (by omega)
  have upper := local_upper (k:=k) (L:=L) (D:=D) (by omega) hL
  change rho k D ≤ trialDensity k D t at upper
  have trialPos := hr.trans_le upper
  have eqL : (D:ℝ)/L=1/(2:ℝ)^t := by dsimp [L]; push_cast; field_simp
  push_cast at lower
  have v := (div_le_iff₀ (by positivity : (0:ℝ)<L+D)).mp lower
  have up : trialDensity k D t ≤ rho k D*(1+(D:ℝ)/L) := by
    change (localMax k D L:ℝ)/L ≤ _
    apply (div_le_iff₀ pos).mpr
    convert v using 1
    field_simp
  have plus : 0<1+(D:ℝ)/L := by positivity
  have logup := log_le_log trialPos up
  rw [log_mul hr.ne' plus.ne'] at logup
  refine ⟨log_le_log hr upper,?_⟩
  rw [←eqL]
  linarith [log_le_sub_one_of_pos plus]

private theorem band_log {k M : ℕ} (hk : 3≤k) (hM : 0<M) (j t N : ℕ)
    (scale : 2^(2*t)*(2^j*M) ≤ N ∧ N ≤ 2^(2*t+1)*(2^j*M)) :
    |log (trialDensity k (2^j*M) t)-log (density k N)| ≤
      2/(2:ℝ)^t+(logDensity k M j-logDensity k M (j+(3*t+1))) := by
  let h := 3*t+1
  have mono := decreasing (k:=k) (by omega) hM
  let D := 2^j*M
  let U := 2^(j+h)*M
  have hD : 0<D := by dsimp [D]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  obtain ⟨nlo,nhi⟩ := scale
  have short : 2^t*D ≤ N := (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤2*t))).trans nlo
  have np : 0<N := lt_of_lt_of_le (by positivity : 0<2^t*D) short
  have long : 2^t*N ≤ U := by
    calc
      _ ≤ 2^t*(2^(2*t+1)*D) := Nat.mul_le_mul_left _ nhi
      _ = _ := by dsimp [D,U,h]; ring_nf
  have tiny {a b : ℕ} (hb : 0<b) (hab : 2^t*a≤b) : (a:ℝ)/b ≤ 1/(2:ℝ)^t := by
    apply (div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hab
  have near := (log_padding (k:=k) (by omega) np D).trans (tiny np short)
  have far := (log_padding (k:=k) (by omega) hU (N)).trans (tiny hU long)
  have ⟨tlo,thi⟩ := trial_log (k:=k) (by omega) hD t
  have dlo := log_le_log (rho_pos (k:=k) (by omega) D) (at_same_length (by omega) hD)
  have nlo' := log_le_log (rho_pos (k:=k) (by omega) (N)) (at_same_length (by omega) np)
  have hh := mono (Nat.le_add_right j h)
  change log (density k U)≤log (density k D) at hh
  change |log (trialDensity k D t)-log (density k (N))| ≤
    2/(2:ℝ)^t+(log (density k D)-log (density k U))
  rw [show 2/(2:ℝ)^t=1/(2:ℝ)^t+1/(2:ℝ)^t by ring]
  apply abs_le.mpr
  constructor <;> linarith [show 0≤1/(2:ℝ)^t by positivity]

/-- One short-word estimate is valid at each individual interval. Its loss
depends on the ratio of interval lengths, uniformly over the absolute scale. -/
theorem finite_band {k D : ℕ} (hk : 3≤k) (hD : 0<D) (t N : ℕ)
    (scale : 2^(2*t)*D ≤ N ∧ N ≤ 2^(2*t+1)*D) :
    |log (trialDensity k D t)-log (density k N)| ≤
      2/(2:ℝ)^t + (log 2+4*sqrt (((3*t+1:ℕ):ℝ)*log 2)) := by
  have first := band_log hk hD 0 t N (by simpa only [pow_zero,one_mul] using scale)
  simp only [pow_zero,one_mul,Nat.zero_add] at first
  exact first.trans (add_le_add (le_refl _) (total_loss hk hD (3*t+1)))

/-- The finite estimate uses words of length 2^t D to approximate intervals
of length between 2^(2t)D and 2^(2t+1)D. One may choose the worst interval
in each dyadic band. The bound is uniform in the starting length. -/
theorem finite_windows {k M : ℕ} (hk : 3≤k) (hM : 0<M) (J t : ℕ) (N : ℕ → ℕ)
    (scale : ∀ j<J, 2^(2*t)*(2^j*M) ≤ N j ∧ N j ≤ 2^(2*t+1)*(2^j*M)) :
    (∑ j ∈ range J, |log (trialDensity k (2^j*M) t)-log (density k (N j))|) ≤
      2*(J:ℝ)/(2:ℝ)^t +
        (3*t+1:ℕ)*(log 2+4*sqrt (((3*t+1+J:ℕ):ℝ)*log 2)) := by
  let h := 3*t+1
  have mono := decreasing (k:=k) (by omega) hM
  have point (j : ℕ) (hj : j<J) :
      |log (trialDensity k (2^j*M) t)-log (density k (N j))| ≤
        2/(2:ℝ)^t+(logDensity k M j-logDensity k M (j+h)) := by
    exact band_log hk hM j t (N j) (scale j hj)
  calc
    _ ≤ ∑ j ∈ range J, (2/(2:ℝ)^t + (logDensity k M j-logDensity k M (j+h))) :=
        sum_le_sum (fun j hj => point j (mem_range.mp hj))
    _ = 2*(J:ℝ)/(2:ℝ)^t + ∑ j ∈ range J, (logDensity k M j-logDensity k M (j+h)) := by
      rw [sum_add_distrib]; simp; ring
    _ ≤ _ := add_le_add (le_refl _) ((window_sum _ mono J h).trans
      (mul_le_mul_of_nonneg_left (total_loss hk hM (h+J)) (Nat.cast_nonneg _)))


/-- Every progression in this length of window has step at most the cutoff. -/
theorem rho_le_short_window {k D L : ℕ} (hk : 2≤k) (hL : 0<L)
    (span : L≤(k-1)*(D+1)) : rho k D ≤ density k L := by
  have localBound : localMax k D L ≤ r k L := by
    classical
    apply Finset.sup_le
    intro A hA
    obtain ⟨asub,hword⟩ := mem_filter.mp hA
    have sub := mem_powerset.mp asub
    apply le_r sub
    intro a d hall
    have ha := mem_range.mp (sub (hall 0 (by omega)))
    have hlast := mem_range.mp (sub (hall (k-1) (by omega)))
    have step : d≤D := by
      by_contra! hh
      have := Nat.mul_le_mul_left (k-1) (show D+1≤d by omega)
      omega
    have test := of_decide_eq_true hword
    exact test a (mem_range.mpr (by simpa using ha)) d (mem_range.mpr (by omega))
      (fun j hj => hall j (mem_range.mp hj))
  exact (local_upper (by omega) hL).trans (div_le_div_of_nonneg_right (by exact_mod_cast localBound) (by positivity))

/-- The canonical periodic candidate at cutoff N is asymptotically exact
precisely when the normalized doubling ratio tends to one. -/
theorem canonical_iff_doubling {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ => (r k n:ℝ)) ~[Filter.atTop] (fun n : ℕ => (n:ℝ)*rho k n)) ↔
    Filter.Tendsto (fun n : ℕ => (r k (2*n):ℝ)/(2*r k n)) Filter.atTop (nhds 1) := by
  refine ⟨?_,equivalent_of_doubling (by omega)⟩
  intro eqv
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, (n:ℝ)*rho k n≠0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact mul_ne_zero (by exact_mod_cast (show n≠0 by omega)) (rho_pos (by omega) n).ne'
  have ratio := (Asymptotics.isEquivalent_iff_tendsto_one hpos).mp eqv
  have inv := ratio.inv₀ (by norm_num : (1:ℝ)≠0)
  rw [inv_one] at inv
  apply Filter.Tendsto.squeeze' inv tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have rr : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega) (show 0<n by omega)
    have hspan : 2*n ≤ (k-1)*n+1 := by
      have := Nat.mul_le_mul_right n (show 2≤k-1 by omega)
      omega
    have le := rho_le_short_window (k:=k) (D:=n) (L:=2*n) (by omega) (by omega)
      (by rw [Nat.mul_add,Nat.mul_one]; omega)
    unfold density at le
    push_cast at le
    have l' := (le_div_iff₀ (by positivity : (0:ℝ)<2*n)).mp le
    change ((r k n:ℝ)/((n:ℝ)*rho k n))⁻¹ ≤ _
    rw [inv_div]
    apply (div_le_div_iff₀ rr (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right l' rr.le]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have rr : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega) (show 0<n by omega)
    apply (div_le_iff₀ (by positivity)).mpr
    simp only [one_mul]
    exact_mod_cast (show r k (2*n)≤2*r k n by simpa only [two_mul] using r_add_le k n n (by omega))

/-- Every estimate dominating a short-step periodic density pays at least
the actual doubling loss at 2N, with explicit finite boundary correction. -/
theorem cutoff_obstruction {k N D : ℕ} (hk : 2≤k) (hn : 0<N) {E : ℝ} (upper : rho k D≤E) :
    (2:ℝ)*r k N ≤ (1+(D:ℝ)/N)*(2*N*E) := by
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have p := (unrestricted_lower (k:=k) (D:=D) (n:=N) (by omega) (by omega)).trans upper
  push_cast at p
  have q := (div_le_iff₀ (by positivity : (0:ℝ)<N+D)).mp p
  calc
    _ ≤ 2*(E*(N+D)) := by linarith
    _ = _ := by field_simp

end Erdos142General.Periodic
