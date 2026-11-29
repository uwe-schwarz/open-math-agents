import Erdos142BohrIteration

/-! Incrementing by the square of the current density takes only O(1/a)
steps from density a. Retaining the logarithmic radius loss gives the
square-root polylogarithmic upper bound. -/

noncomputable section
namespace Erdos142BohrAdaptive
open Real Finset Erdos142BohrGeometry Erdos142Bohr Erdos142BohrIteration
variable {P : ℕ} [NeZero P]

def Step (A : Finset (ZMod P)) (a : ℝ) (reg : Finset (ZMod P) → ℝ → Prop) : Prop :=
  ∀ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
    0<r → r≤1 → a≤α → α≤1 → reg Γ r → α≤avg A (bohr Γ r) x →
    (r*shrink a Γ.card/4)^(Γ.card+1)*(P:ℝ) ≤ 10^5/a^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card≤Γ.card+1 ∧ r*shrink a Γ.card≤r' ∧ r'≤1 ∧
      reg Γ' r' ∧ α+α^2/10^5≤avg A (bohr Γ' r') x'

private theorem inverse_gain {x y : ℝ} (hx : 0<x) (hx1 : x≤1)
    (hy : x+x^2/10^5≤y) : y⁻¹+1/200000≤x⁻¹ := by
  have hxy : 0<x+x^2/10^5 := by positivity
  apply (add_le_add_left (inv_anti₀ hxy hy) _).trans
  field_simp [hx.ne',hxy.ne']
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]

private theorem shrink_loss {a : ℝ} {d : ℕ} (ha : 0<a) (hu : 1≤a⁻¹)
    (hd : (d:ℝ)+1 ≤ 10^6*a⁻¹) :
    -log (shrink a d) ≤ 10^4*(1+log (a⁻¹)) := by
  have hp := inv_pos.mpr ha
  have ldim := Real.log_le_log (by positivity : 0<(d:ℝ)+1) hd
  rw [log_mul (by norm_num : (10:ℝ)^6≠0) hp.ne',log_pow] at ldim
  rw [shrink,log_pow,log_div (by positivity) (by positivity),
    log_mul (by norm_num : (10:ℝ)^8≠0) (by positivity),log_pow,log_pow,log_inv]
  have l10 := log_le_self (by norm_num : (0:ℝ)≤10)
  have l0 := log_nonneg hu
  rw [log_inv] at l0 ldim
  norm_num only [Nat.cast_ofNat] at *
  linarith

private theorem cutoff {a r : ℝ} {d i : ℕ} (ha : 0<a) (hu : 1≤a⁻¹) (hr : 0<r)
    (hd : (d:ℝ)+1≤10^6*a⁻¹) (hi : (i:ℝ)+1≤10^6*a⁻¹)
    (budget : -log r ≤ (i:ℝ)*(10^4*(1+log (a⁻¹))))
    (small : (r*shrink a d/4)^(d+1)*(P:ℝ)≤10^5/a^2) :
    log P ≤ 10^18*(a⁻¹)^2*(1+log (a⁻¹)) := by
  let u := a⁻¹
  let L := 1+log u
  have hL : 1≤L := by dsimp [L]; linarith [log_nonneg hu]
  have uu : 1≤u := hu
  have uL : 1≤u*L := one_le_mul_of_one_le_of_one_le uu hL
  have sL := shrink_loss ha hu hd
  have hs := shrink_pos ha d
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have H := Real.log_le_log (by positivity) small
  rw [log_mul (by positivity) hp.ne',log_pow,log_div (by positivity) (by norm_num),
    log_mul hr.ne' hs.ne',log_div (by norm_num : (10:ℝ)^5≠0) (by positivity),log_pow,
    log_pow] at H
  push_cast at H
  have l10 := log_le_self (by norm_num : (0:ℝ)≤10)
  have l4 := log_le_self (by norm_num : (0:ℝ)≤4)
  have la : log a=1-L := by dsimp [L,u]; rw [log_inv]; ring
  change -log r≤(i:ℝ)*(10^4*L) at budget
  change -log (shrink a d)≤10^4*L at sL
  have c1 := mul_le_mul_of_nonneg_right hi (show 0≤10^4*L by positivity)
  change ((i:ℝ)+1)*(10^4*L) ≤ 10^6*u*(10^4*L) at c1
  have re : -log r-log (shrink a d)+log 4 ≤ 2*10^10*u*L := by
    linarith only [c1,budget,sL,l4,uL]
  have c2 := mul_le_mul_of_nonneg_left re (show 0≤(d:ℝ)+1 by positivity)
  have c3 := mul_le_mul_of_nonneg_right hd (show 0≤2*10^10*u*L by positivity)
  change ((d:ℝ)+1)*(2*10^10*u*L)≤10^6*u*(2*10^10*u*L) at c3
  have c4 := mul_le_mul_of_nonneg_right (one_le_pow₀ uu (n:=2)) (show 0≤L by positivity)
  change log P ≤ 10^18*u^2*L
  nlinarith only [c2,c3,c4,H,la,hL,l10]

theorem log_bound (A : Finset (ZMod P)) {a : ℝ} (ha : 0<a)
    (hdensity : a≤(A.card:ℝ)/P) (reg : Finset (ZMod P) → ℝ → Prop)
    (base : reg ∅ 1) (step : Step A a reg) :
    log P ≤ 10^18*(a⁻¹)^2*(1+log (a⁻¹)) := by
  let u := a⁻¹
  let M := ⌈200000*u⌉₊+1
  have ha1 : a≤1 := hdensity.trans (by rw [←avg_full A]; exact avg_le_one ..)
  have hu : 1≤u := (one_le_inv₀ ha).mpr ha1
  have ceil := Nat.ceil_lt_add_one (show 0≤200000*u by positivity)
  have hM : (M:ℝ)+1≤10^6*u := by dsimp [M]; push_cast; linarith
  by_contra! bad
  have state : ∀ i≤M, ∃ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
      Γ.card ≤ i ∧ 0<r ∧ r≤1 ∧ reg Γ r ∧ -log r ≤ (i:ℝ)*(10^4*(1+log u)) ∧
      a≤α ∧ α≤avg A (bohr Γ r) x ∧ α⁻¹+(i:ℝ)/200000≤u := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅,1,0,a,by simp,by norm_num,le_rfl,base,by simp,le_rfl,?_,by simp [u]⟩
      rwa [avg_full]
    | succ i ih =>
      intro hM'
      obtain ⟨Γ,r,x,α,hΓ,hr,hr1,hreg,rad,dens,inc,inv⟩ := ih (by omega)
      have aa := inc.trans (avg_le_one ..)
      have ib : (i:ℝ)+1≤10^6*u := le_trans (by exact_mod_cast Nat.succ_le_succ (show i≤M by omega)) hM
      have db : (Γ.card:ℝ)+1≤10^6*u := le_trans (by exact_mod_cast Nat.succ_le_succ hΓ) ib
      rcases step Γ r x α hr hr1 dens aa hreg inc with
        small | ⟨Γ',r',x',hΓ',sh,rr,reg',dens'⟩
      · exact False.elim (bad.not_ge (cutoff ha hu hr db ib rad small))
      · let β := avg A (bohr Γ' r') x'
        have pos := mul_pos hr (shrink_pos ha Γ.card)
        have l := log_le_log pos sh
        rw [log_mul hr.ne' (shrink_pos ha Γ.card).ne'] at l
        have loss := shrink_loss ha hu db
        have gain := inverse_gain (ha.trans_le dens) aa dens'
        refine ⟨Γ',r',x',β,by omega,pos.trans_le sh,rr,reg',?_,?_,le_rfl,?_⟩
        · push_cast; change -log (shrink a Γ.card)≤10^4*(1+log u) at loss
          linarith
        · exact dens.trans ((le_add_of_nonneg_right (by positivity)).trans dens')
        · dsimp [β]; push_cast; linarith
  obtain ⟨Γ,r,x,α,_,_,_,_,_,d,_,inv⟩ := state M le_rfl
  have hceil := Nat.le_ceil (200000*u)
  dsimp [M] at inv
  push_cast at inv
  linarith [inv_pos.mpr (ha.trans_le d)]

end Erdos142BohrAdaptive
