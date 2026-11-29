import Erdos142BohrGeometry
import Erdos142BohrKernel

/-! Explicit density-increment iteration with a rank-one increase and
multiplicative Bohr-radius shrinkage. -/

noncomputable section
namespace Erdos142BohrIteration

open Real Finset Erdos142BohrGeometry Erdos142Bohr
variable {P : ℕ} [NeZero P]

def shrink (a : ℝ) (d : ℕ) : ℝ := (a^2/(10^8*((d:ℝ)+1)))^16

/-- A density increment on a regular Bohr neighborhood, or a finite size cutoff. -/
def Step (A : Finset (ZMod P)) (a : ℝ) (reg : Finset (ZMod P) → ℝ → Prop) : Prop :=
  ∀ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
    0<r → r≤1 → a≤α → α≤1 → reg Γ r → α≤avg A (bohr Γ r) x →
    (r*shrink a Γ.card/4)^(Γ.card+1)*(P:ℝ) ≤ 10^5/a^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card≤Γ.card+1 ∧ r*shrink a Γ.card≤r' ∧ r'≤1 ∧
      reg Γ' r' ∧ α+a^2/10^5≤avg A (bohr Γ' r') x'

theorem shrink_pos {a : ℝ} (ha : 0<a) (d : ℕ) : 0<shrink a d := by
  unfold shrink
  positivity

private theorem shrink_budget {a : ℝ} {d : ℕ} (ha : 0<a) (h1 : 1≤a⁻¹)
    (hd : (d:ℝ)+1 ≤ 10^6*(a⁻¹)^2) :
    -log (shrink a d) ≤ 10^10*a⁻¹ := by
  have hu : 0<a⁻¹ := inv_pos.mpr ha
  have hlog : log (a⁻¹)≤a⁻¹ := Real.log_le_self hu.le
  have hdim := Real.log_le_log (by positivity : 0<(d:ℝ)+1) hd
  rw [Real.log_mul (by norm_num : (10:ℝ)^6≠0) (by positivity),Real.log_pow (a⁻¹) 2] at hdim
  have la : -log a ≤ a⁻¹ := by simpa only [log_inv] using hlog
  have log6 : log ((10:ℝ)^6) ≤ (10:ℝ)^6 := Real.log_le_self (by positivity)
  have log8 : log ((10:ℝ)^8) ≤ (10:ℝ)^8 := Real.log_le_self (by positivity)
  rw [shrink,Real.log_pow,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num : (10:ℝ)^8≠0) (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat] at *
  linarith only [h1,la,hdim,hlog,log6,log8]

private theorem cutoff_budget {a r : ℝ} {d i : ℕ} (ha : 0<a) (h1 : 1≤a⁻¹)
    (hr : 0<r) (hd : (d:ℝ)+1≤10^6*(a⁻¹)^2) (hi : (i:ℝ)+1≤10^6*(a⁻¹)^2)
    (budget : -log r ≤ (i:ℝ)*(10^10*a⁻¹))
    (small : (r*shrink a d/4)^(d+1)*(P:ℝ) ≤ 10^5/a^2) :
    log P ≤ 10^25*(a⁻¹)^5 := by
  let u := a⁻¹
  have hu : 0<u := inv_pos.mpr ha
  have hs := shrink_pos ha d
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have h := Real.log_le_log (by positivity) small
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_div (by positivity) (by norm_num),
    Real.log_mul hr.ne' hs.ne',Real.log_div (by norm_num : (10:ℝ)^5≠0) (by positivity),
    Real.log_pow a 2] at h
  change 1≤u at h1
  have ls : -log (shrink a d)≤10^10*u := shrink_budget ha h1 hd
  have l4 : log 4 ≤ (4:ℝ) := Real.log_le_self (by positivity)
  have l5 : log ((10:ℝ)^5)≤(10:ℝ)^5 := Real.log_le_self (by positivity)
  have la : -log a ≤ u := by simpa [u] using (Real.log_le_self hu.le)
  have logrhs : log ((10:ℝ)^5)-2*log a ≤ 10^6*u := by linarith
  have radius : -log r-log (shrink a d)+log 4 ≤ 2*10^16*u^3 := by
    have t := mul_le_mul_of_nonneg_right hi (show 0≤10^10*u by positivity)
    change (i:ℝ)+1≤10^6*u^2 at hi
    change ((i:ℝ)+1)*(10^10*u)≤10^6*u^2*(10^10*u) at t
    nlinarith only [t,budget,ls,l4,h1,show 1≤u^3 by exact one_le_pow₀ h1]
  have combined := mul_le_mul_of_nonneg_left radius (show 0≤(d:ℝ)+1 by positivity)
  have combineDim := mul_le_mul_of_nonneg_right hd (show 0≤2*10^16*u^3 by positivity)
  change (d:ℝ)+1 ≤ 10^6*u^2 at hd
  change ((d:ℝ)+1)*(2*10^16*u^3) ≤ 10^6*u^2*(2*10^16*u^3) at combineDim
  have upow : u≤u^5 := le_self_pow₀ h1 (by decide)
  push_cast at h
  change log P ≤ 10^25*u^5
  nlinarith only [h,logrhs,combined,combineDim,upow,hu.le]

theorem avg_full (A : Finset (ZMod P)) :
    avg A (bohr ∅ 1) 0=(A.card:ℝ)/P := by
  rw [bohr_one,avg_eq,card_univ,ZMod.card]
  congr 1
  have h := Equiv.sum_comp (Equiv.neg (ZMod P)) (ind A)
  calc
    _ = ∑ x, ind A x := by simpa only [zero_sub,Equiv.neg_apply] using h
    _ = _ := by
      classical
      simp [ind]
      congr 1
      ext x
      simp

/-- The cutoff or increment alternative implies an explicit inverse
fifth-power bound on the logarithm of the ambient group size. -/
theorem log_bound (A : Finset (ZMod P)) {a : ℝ} (ha : 0<a)
    (hdensity : a≤(A.card:ℝ)/P) (reg : Finset (ZMod P) → ℝ → Prop)
    (base : reg ∅ 1) (step : Step A a reg) : log P ≤ 10^25/a^5 := by
  let u := a⁻¹
  let gain := a^2/10^5
  let M := ⌈10^5/a^2⌉₊+1
  have ha1 : a≤1 := hdensity.trans (by rw [←avg_full]; exact avg_le_one _ _ _)
  have hu : 0<u := inv_pos.mpr ha
  have hu1 : 1≤u := (one_le_inv₀ ha).mpr ha1
  have hg : 0<gain := by dsimp [gain]; positivity
  have invgain : 10^5/a^2=10^5*u^2 := by simp [u,div_eq_mul_inv]
  have boundM : (M:ℝ)+1 ≤ 10^6*u^2 := by
    have t := Nat.ceil_lt_add_one (show (0:ℝ)≤10^5/a^2 by positivity)
    rw [invgain] at t
    dsimp [M]; push_cast; rw [invgain]
    nlinarith only [t,show 1≤u^2 by exact one_le_pow₀ hu1]
  have late : 1<a+(M:ℝ)*gain := by
    have t := Nat.le_ceil (10^5/a^2)
    have hmul := mul_le_mul_of_nonneg_right t hg.le
    have cancel : (10^5/a^2)*gain=1 := by dsimp [gain]; field_simp
    rw [cancel] at hmul
    dsimp [M]; push_cast; nlinarith
  have goal_eq : (10:ℝ)^25/a^5=10^25*u^5 := by simp [u,div_eq_mul_inv]
  rw [goal_eq]
  by_contra! bad
  have state (i : ℕ) (hi : i≤M) :
      ∃ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P),
        Γ.card ≤ i ∧ 0<r ∧ r≤1 ∧ reg Γ r ∧ -log r ≤ (i:ℝ)*(10^10*u) ∧
        a+(i:ℝ)*gain ≤ avg A (bohr Γ r) x := by
    induction i with
    | zero => exact ⟨∅,1,0,by simp,by norm_num,le_rfl,base,by simp,by simpa [avg_full] using hdensity⟩
    | succ i ih =>
      obtain ⟨Γ,r,x,hΓ,hr,hr1,hreg,rad,dens⟩ := ih (by omega)
      have ib : (i:ℝ)+1≤10^6*u^2 := le_trans (by exact_mod_cast Nat.succ_le_succ (show i≤M by omega)) boundM
      have db : (Γ.card:ℝ)+1≤10^6*u^2 := le_trans (by exact_mod_cast Nat.succ_le_succ hΓ) ib
      have hl : a ≤ a+(i:ℝ)*gain := le_add_of_nonneg_right (by positivity)
      rcases step Γ r x (a+i*gain) hr hr1 hl (dens.trans (avg_le_one _ _ _)) hreg dens with
        small | ⟨Γ',r',x',hΓ',sh,rr,reg',dens'⟩
      · exact False.elim (bad.not_ge (cutoff_budget ha hu1 hr db ib rad small))
      · have pos := mul_pos hr (shrink_pos ha Γ.card)
        have logsh := Real.log_le_log pos sh
        rw [log_mul hr.ne' (shrink_pos ha Γ.card).ne'] at logsh
        have shrink_b := shrink_budget ha hu1 db
        refine ⟨Γ',r',x',by omega,pos.trans_le sh,rr,reg',?_,?_⟩
        · push_cast
          change -log (shrink a Γ.card)≤10^10*u at shrink_b
          linarith
        · change a+(i:ℝ)*gain+gain ≤ _ at dens'
          push_cast; linarith
  obtain ⟨Γ,r,x,_,_,_,_,_,hden⟩ := state M le_rfl
  exact (not_lt_of_ge (hden.trans (avg_le_one _ _ _))) late

/-- The equivalent explicit fifth-root density bound, for nontrivial cyclic groups. -/
theorem density_bound (A : Finset (ZMod P)) (hP : 1<P) {a : ℝ} (ha : 0<a)
    (hdensity : a≤(A.card:ℝ)/P) (reg : Finset (ZMod P) → ℝ → Prop)
    (base : reg ∅ 1) (step : Step A a reg) :
    a ≤ 10^5/(log P)^((5:ℝ)⁻¹) := by
  have lp : 0<log (P:ℝ) := Real.log_pos (by exact_mod_cast hP)
  have h := (le_div_iff₀ (by positivity : 0<a^5)).mp (log_bound A ha hdensity reg base step)
  have hpow : (a*(log P)^((5:ℝ)⁻¹))^5 ≤ (10^5:ℝ)^5 := by
    have root := Real.rpow_inv_natCast_pow lp.le (by decide : 5≠0)
    norm_num only [Nat.cast_ofNat] at root
    rw [one_div] at root
    rw [mul_pow,root]
    norm_num at h ⊢
    linarith
  exact (le_div_iff₀ (Real.rpow_pos_of_pos lp _)).mpr (le_of_pow_le_pow_left₀ (by decide : 5≠0) (by norm_num) hpow)

end Erdos142BohrIteration
