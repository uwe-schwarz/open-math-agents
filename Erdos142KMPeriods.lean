import Erdos142AlmostFourier
import Erdos142LocalChang

/-! Explicit dyadic parameters for local almost-periodicity on a regular Bohr set. -/

noncomputable section
namespace Erdos142KMPeriods
open Finset ZMod Erdos142AlmostPeriods Erdos142AlmostFourier Erdos142BohrGeometry
open Erdos142Bohr Erdos142LocalChang Erdos142BohrStep
open scoped Pointwise
variable {P : ℕ} [NeZero P]

def samples (j : ℕ) := 2^32*(j+20)^3
def loss (j : ℕ) := (j+1)*samples j+1
def density (j : ℕ) : ℝ := (1/2)^loss j
def tolerance (j : ℕ) : ℝ := (1/2)^(j+13)
def rank (j : ℕ) := 100*(loss j+1)

theorem rank_budget_power (l : ℕ) : rankBudget ((1/2:ℝ)^l) ≤ 100*(l+1) := by
  unfold rankBudget
  have e : Real.log (2/((1/2:ℝ)^l)) = ((l:ℝ)+1)*Real.log 2 := by
    rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,one_div,Real.log_inv]
    ring
  rw [e]
  have logbound := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have u : 64*((l+1:ℝ)*Real.log 2) ≤ (64*(l+1):ℕ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left logbound (by positivity : 0≤(l:ℝ)+1)]
  have key := Nat.ceil_le.mpr u
  omega

theorem rank_budget_le (j : ℕ) : rankBudget (density j) ≤ rank j := rank_budget_power _

private theorem sample_bound (j : ℕ) {L M : ℝ} (hM : 0≤M) (hL : L≤(2:ℝ)^(j+1)*M) :
    2*(3*((j+3:ℕ):ℝ)/samples j)^(j+3)*L ≤ M*(1/(4096*(j+20:ℝ)))^(2*(j+3)) := by
  let δ : ℝ := 1/(4096*((j:ℝ)+20))
  let p := j+3
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hj : 0≤(j:ℝ) := by positivity
  have hn : 0<(samples j:ℝ) := by unfold samples; positivity
  have b : 2*(3*(p:ℝ)/samples j)≤δ^2 := by
    rw [mul_div_assoc',div_le_iff₀ hn]
    dsimp [δ,p,samples]
    push_cast
    field_simp
    nlinarith [sq_nonneg ((j:ℝ)+20), mul_nonneg hj (sq_nonneg ((j:ℝ)+20))]
  have pw := pow_le_pow_left₀ (by positivity : 0≤2*(3*(p:ℝ)/samples j)) b p
  rw [mul_pow,←pow_mul] at pw
  have sm : 2*(2:ℝ)^(j+1)≤(2:ℝ)^p := by
    dsimp [p]; simp only [pow_add]; norm_num; linarith [show 0≤(2:ℝ)^j by positivity]
  change 2*(3*(p:ℝ)/samples j)^p*L≤M*δ^(2*p)
  calc
    _ ≤ 2*(3*(p:ℝ)/samples j)^p*((2:ℝ)^(j+1)*M) := by gcongr
    _ = M*((2*2^(j+1))*(3*(p:ℝ)/samples j)^p) := by ring
    _ ≤ M*((2:ℝ)^p*(3*(p:ℝ)/samples j)^p) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left pw hM

theorem cluster_density {j n : ℕ} {a s x t : ℕ} (h : a^n*s≤2*t^n*x)
    (hA : 0<a) (ht : t≤2^(j+1)*a) : ((1/2:ℝ)^((j+1)*n+1))*(s:ℝ)≤x := by
  have ht' := Nat.pow_le_pow_left ht (n)
  have u : a^n*s≤a^n*(2^((j+1)*n+1)*x) := by
    apply h.trans
    apply (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 ht')).trans
    apply le_of_eq
    rw [mul_pow,←pow_mul,pow_succ (2:ℕ) ((j+1)*n)]
    ring
  have v := Nat.le_of_mul_le_mul_left u (Nat.pow_pos hA)
  have hr : (s:ℝ) ≤ (2:ℝ)^((j+1)*n+1)*x := by exact_mod_cast v
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity : (0:ℝ)<2^((j+1)*n+1))]
  exact hr

/-- Regular Fourier refinement with an explicit rank budget. -/
theorem refine_regular (Γ X : Finset (ZMod P)) {r ε ξ ν : ℝ} {R : ℕ}
    (hr : 0<r) (hr1 : r≤1) (hε : 0<ε) (hε1 : ε≤1) (hξ : 0<ξ)
    (hν : 0<ν) (hν1 : ν≤1) (reg : Regular Γ r ε) (hX : X⊆bohr Γ r)
    (dense : ξ*(bohr Γ r).card≤(X.card:ℝ)) (rk : rankBudget ξ≤R) :
    ∃ (Λ : Finset (ZMod P)) (b : ℝ), Λ.card≤Γ.card+R ∧
      r*ε*ν/(400000*((Γ.card:ℝ)+1)*R)≤b ∧ b≤1 ∧ Regular Λ b ε ∧
      ∀ k, 1/2≤‖Erdos142BohrSpectral.mean X k‖ → ∀ z∈bohr Λ b, ‖stdAddChar (k*z)-1‖≤ν := by
  obtain ⟨Λ,b,_,hΛ,bl,bh,regb,hphase⟩ := regular_output Γ X hr hr1 hε hε1 hξ hν hν1 hε hε1 reg hX dense
  have rkpos : (0:ℝ)<rankBudget (ξ) := by exact_mod_cast Nat.zero_lt_succ _
  have rb : (rankBudget (ξ):ℝ)≤R := by exact_mod_cast rk
  have rp : 0<(R:ℝ) := rkpos.trans_le rb
  have dp : 1≤(Γ.card:ℝ)+1 := by linarith [show 0≤(Γ.card:ℝ) by positivity]
  have budget : radiusBudget Γ.card r ε (ξ) (ν) ≤ 1 := by
    unfold radiusBudget
    apply (div_le_one (by positivity)).mpr
    have ab := mul_le_mul hr1 hε1 hε.le (by norm_num)
    have abc := mul_le_mul ab hν1 hν.le (by norm_num)
    have r1 : 1≤(rankBudget (ξ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith [mul_le_mul dp r1 (by norm_num) (by positivity)]
  refine ⟨Λ,b,hΛ.trans (Nat.add_le_add_left rk _),?_,bh.trans budget,regb,hphase⟩
  · apply le_trans _ bl
    unfold radiusBudget
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left rb (by positivity : 0≤(Γ.card:ℝ)+1)]

/-- A regular set of shifts on which the smoothed indicator oscillates by at most 1/128.
The two hypotheses on volumes compare each averaging set to its own local ambient set. -/
theorem periods (Γ A M L : Finset (ZMod P)) {r ε : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hε : 0<ε) (hε1 : ε≤1) (reg : Regular Γ r ε) (j : ℕ)
    (hA : A.Nonempty) (hM : M.Nonempty) (hL : L.card≤2^(j+1)*M.card)
    (hsum : (A+bohr Γ r).card≤2^(j+1)*A.card) :
    ∃ (Λ : Finset (ZMod P)) (r' : ℝ), Λ.card≤Γ.card+rank j ∧
      r*ε*tolerance j/(400000*((Γ.card:ℝ)+1)*rank j) ≤ r' ∧
      r'≤1 ∧ Regular Λ r' ε ∧
      ∀t,∀z∈bohr Λ r', |average M (avg L A) (t+z)-average M (avg L A) t|≤1/128 := by
  let p := j+3
  let n := samples j
  let δ : ℝ := 1/(4096*((j:ℝ)+20))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hs : (bohr Γ r).Nonempty := ⟨0,zero_mem Γ hr.le⟩
  have hn : p≤n := by
    change j+3≤2^32*(j+20)^3
    calc
      _ ≤ j+20 := by omega
      _ ≤ (j+20)^3 := Nat.le_self_pow (by decide) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have hL' : (L.card:ℝ) ≤ (2:ℝ)^(j+1)*M.card := by exact_mod_cast hL
  obtain ⟨X,hX,cardX,almost⟩ := almost_periods (by dsimp [p]; omega : 0<p) hn A M L
    (bohr Γ r) hA hM hs δ hδ.le (sample_bound j (by positivity) hL')
  have dense : density j*(bohr Γ r).card≤(X.card:ℝ) := cluster_density cardX hA.card_pos hsum
  have hξ : 0<density j := by unfold density; positivity
  have νp : 0<tolerance j := by unfold tolerance; positivity
  have ν1 : tolerance j≤1 := by unfold tolerance; exact pow_le_one₀ (by norm_num) (by norm_num)
  have nc : X.Nonempty := card_pos.mp (by
    exact_mod_cast (mul_pos hξ (by exact_mod_cast hs.card_pos : 0<((bohr Γ r).card:ℝ))).trans_le dense)
  obtain ⟨Λ,b,hΛ,bl,bh,regb,hphase⟩ := refine_regular Γ X hr hr1 hε hε1 hξ νp ν1 reg hX dense
    (rank_budget_le j)
  refine ⟨Λ,b,hΛ,bl,bh,regb,?_⟩
  · intro t z hz
    have mp : (0:ℝ)<M.card := by exact_mod_cast hM.card_pos
    have ratio := (div_le_iff₀ mp).mpr hL'
    have T : 1+(L.card:ℝ)/M.card ≤ (2:ℝ)^(j+2) := by
      have v : 1≤(2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
      rw [show j+2=j+1+1 by omega,pow_succ]
      linarith
    have mass := (fourier_mass M A L hM).trans (mul_le_mul_of_nonneg_left T (by positivity))
    apply (spectrum_period nc _ νp.le almost mass (j+15) t z (fun k hk => hphase k hk z hz)).trans
    have a : 2*((j+15:ℕ):ℝ)*(2*δ)≤1/1024 := by
      dsimp [δ]; push_cast; field_simp; linarith
    have v : (tolerance j+2*((1:ℝ)/2)^(j+15)) * (2:ℝ)^(j+2) ≤ 1/1024 := by
      simp only [tolerance,pow_add,one_div,inv_pow]
      have nz : (2:ℝ)^j≠0 := by positivity
      field_simp
      norm_num
    linarith

/-- Polynomial rank in the dyadic logarithm of the initial density. -/
theorem rank_le {j h : ℕ} (hj : j≤10^5*(h+1)^2) : rank j ≤ 10^34*(h+1)^8 := by
  let H := h+1
  have hH : 1≤H^2 := Nat.one_le_pow _ _ (by dsimp [H]; omega)
  have hJ : j+20≤200000*H^2 := by change j≤100000*H^2 at hj; omega
  have d : (j+1)*(j+20)^3 ≤ (j+20)^4 := by
    rw [show (j+20)^4=(j+20)*(j+20)^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have r : rank j ≤ 10^12*(j+20)^4 := by
    have a : (j+1)*samples j ≤ 2^32*(j+20)^4 := by
      unfold samples
      rw [←mul_assoc,mul_comm (j+1) ((2:ℕ)^32),mul_assoc]
      exact Nat.mul_le_mul_left _ d
    have pos : 0<(j+20)^4 := by positivity
    unfold rank loss
    omega
  apply r.trans
  calc
    _ ≤ 10^12*(200000*H^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ 4)
    _ ≤ 10^34*H^8 := by rw [mul_pow,←pow_mul,←mul_assoc]; gcongr <;> norm_num

set_option maxRecDepth 8192 in
/-- Put all losses from the almost-periodicity argument into the common iteration budget. -/
theorem radius_le {j h d : ℕ} (hj : j≤10^5*(h+1)^2) {u : ℝ} (hu : 0≤u) :
    u*(1/2:ℝ)^(10^7*(h+1)^2:ℕ) / (((d:ℝ)+1)*10^45*((h:ℝ)+1)^8) ≤
      u*((1/2:ℝ)^h)^2/10000*tolerance j/(400000*((d:ℝ)+1)*rank j) := by
  have hi : h*2+(j+13) ≤ 10^7*(h+1)^2 := by
    have hh := Nat.le_self_pow (by decide : (2:ℕ)≠0) (h+1)
    change j≤100000*(h+1)^2 at hj
    change h*2+(j+13)≤10000000*(h+1)^2
    omega
  have pw := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) hi
  rw [pow_add (1/2:ℝ) (h*2) (j+13),pow_mul (1/2:ℝ) h 2] at pw
  change (1/2:ℝ)^(10^7*(h+1)^2:ℕ) ≤ ((1/2:ℝ)^h)^2 * tolerance j at pw
  have rb : (rank j:ℝ)≤10^34*((h:ℝ)+1)^8 := by exact_mod_cast rank_le hj
  have rp : 0<(rank j:ℝ) := by unfold rank; positivity
  have d0 : 0<(d:ℝ)+1 := by positivity
  have c : 10000*(400000*((d:ℝ)+1)*rank j) ≤ ((d:ℝ)+1)*10^45*((h:ℝ)+1)^8 := by
    nlinarith only [mul_le_mul_of_nonneg_left rb d0.le,
      mul_nonneg d0.le (by positivity : 0≤((h:ℝ)+1)^8)]
  have vz : 0≤tolerance j := by unfold tolerance; positivity
  calc
    _ ≤ u*(((1/2:ℝ)^h)^2*tolerance j)/(10000*(400000*((d:ℝ)+1)*rank j)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left pw hu) (by positivity) c
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

end Erdos142KMPeriods
