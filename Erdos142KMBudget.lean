import Erdos142BohrIteration
import Erdos142BohrUpper

/-! Quantitative iteration of a multiplicative density increment on Bohr sets.
The local alternative is stated separately from its numerical consequences. -/

noncomputable section
namespace Erdos142KMBudget

open Real Finset Filter Erdos142BohrGeometry Erdos142Bohr
variable {P : ℕ} [NeZero P]

/-- The dimensions and logarithmic radius costs in a single increment. -/
structure Shape where
  rankFactor : ℕ
  rankPower : ℕ
  logPower : ℕ
  factor_le : rankFactor ≤ 10^42
  rank_le : rankPower ≤ 8
  log_pos : 0 < logPower
  log_le : logPower ≤ 2

def exponent (S : Shape) := (S.rankPower+1)+(S.logPower+1)

variable (S : Shape)

def dyadic (h : ℕ) : ℝ := (1/2)^h
def scale (h d : ℕ) : ℝ := (dyadic h)^2/(10^8*((d:ℝ)+1))
def rankCost (h : ℕ) : ℕ := S.rankFactor*(h+1)^S.rankPower
def retention (h d E : ℕ) : ℝ :=
  scale h d^E * (1/2:ℝ)^(10^7*(h+1)^S.logPower:ℕ) / (((d:ℝ)+1)*10^45*((h:ℝ)+1)^S.rankPower)

def Step (A : Finset (ZMod P)) (h : ℕ) (reg : Finset (ZMod P) → ℝ → Prop) (E : ℕ) : Prop :=
  ∀ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
    0<r → r≤1 → dyadic h≤α → α≤1 → reg Γ r → α≤avg A (bohr Γ r) x →
    (r * scale h Γ.card^E / 4)^(Γ.card+1)*(P:ℝ) ≤ 10^5/(dyadic h)^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card ≤ Γ.card + rankCost S h ∧ r * retention S h Γ.card E ≤ r' ∧ r'≤1 ∧
      reg Γ' r' ∧ (1+1/10000)*α ≤ avg A (bohr Γ' r') x'

theorem dyadic_pos (h : ℕ) : 0<dyadic h := by unfold dyadic; positivity
private theorem sc_pos (h d : ℕ) : 0<scale h d := by
  have := dyadic_pos h
  unfold scale
  positivity

private theorem ret_pos (h d E : ℕ) : 0<retention S h d E := by
  have := sc_pos h d
  unfold retention
  positivity

theorem log_dyadic (h : ℕ) : log (dyadic h)=-(h:ℝ)*log 2 := by
  simp [dyadic,log_pow,one_div]

private theorem dim_log {d : ℕ} {H : ℝ} (hH : 1≤H) (hd : (d:ℝ)+1≤10^47*H^9) :
    log ((d:ℝ)+1) ≤ 500*H := by
  have h := log_le_log (by positivity) hd
  rw [log_mul (by norm_num : (10:ℝ)^47≠0) (by positivity),log_pow,log_pow] at h
  have lt := log_le_self (by norm_num : 0≤(10:ℝ))
  have lh := log_le_self (by linarith : 0≤H)
  norm_num only [Nat.cast_ofNat] at h
  linarith

private theorem scale_log {h d : ℕ} (hd : (d:ℝ)+1≤10^47*((h:ℝ)+1)^9) :
    -log (scale h d) ≤ 600*((h:ℝ)+1) := by
  have hm := dim_log (by linarith [Nat.cast_nonneg (α:=ℝ) h] : 1≤(h:ℝ)+1) hd
  rw [scale,log_div (by positivity [dyadic_pos h]) (by positivity),
    log_mul (by norm_num : (10:ℝ)^8≠0) (by positivity),log_pow,log_pow,log_dyadic]
  norm_num only [Nat.cast_ofNat]
  have ht := log_le_self (by norm_num : 0≤(10:ℝ))
  have hl := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(2:ℝ))) (by positivity : 0≤(h:ℝ))
  linarith

private theorem dim_coarse {d : ℕ} {H : ℝ} (hH : 1≤H)
    (hd : (d:ℝ)+1 ≤ 10^47 * H^(S.rankPower+1)) : (d:ℝ)+1 ≤ 10^47 *H^9 := by
  apply hd.trans
  gcongr
  have := S.rank_le
  omega

private theorem retention_log {h d : ℕ} (E : ℕ)
    (hd : (d:ℝ)+1≤10^47*((h:ℝ)+1)^(S.rankPower+1)) :
    -log (retention S h d E) ≤ 10^9*((E:ℝ)+1)*((h:ℝ)+1)^S.logPower := by
  let H := (h:ℝ)+1
  have hH : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hH2 : H≤H^S.logPower := le_self_pow₀ hH S.log_pos.ne'
  have dc := dim_coarse S hH hd
  have hm := dim_log hH dc
  have hsc := mul_le_mul_of_nonneg_left (scale_log dc) (show 0≤(E:ℝ) by positivity)
  change (E:ℝ)* -log (scale h d) ≤ E*(600*H) at hsc
  have hsc2 := mul_le_mul_of_nonneg_left hH2 (show 0≤(E:ℝ)*600 by positivity)
  have ht := log_le_self (by norm_num : 0≤(10:ℝ))
  have lh := log_le_self (by linarith : 0≤H)
  have rl : (S.rankPower:ℝ)*log H ≤ 8*H :=
    mul_le_mul (by exact_mod_cast S.rank_le) lh (log_nonneg hH) (by norm_num)
  have ht2 := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(2:ℝ))) (show 0≤10^7*H^S.logPower by positivity)
  change -log (scale h d^E * (1/2:ℝ)^(10^7*(h+1)^S.logPower:ℕ) /
    (((d:ℝ)+1)*10^45*H^S.rankPower)) ≤ 10^9*((E:ℝ)+1)*H^S.logPower
  rw [log_div (by positivity [sc_pos h d]) (by positivity),
    log_mul (by positivity [sc_pos h d]) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,
    one_div,log_inv]
  push_cast
  change -((E:ℝ)*log (scale h d)+10000000*H^S.logPower* -log 2 -
    (log ((d:ℝ)+1) + 45*log 10 + (S.rankPower:ℝ)*log H)) ≤ _
  nlinarith only [hm,hsc,hsc2,ht,rl,ht2,hH,hH2,show 0≤(E:ℝ)*H^S.logPower by positivity]

private theorem cutoff {h d i E : ℕ} {r : ℝ} (hr : 0<r)
    (hd : (d:ℝ)+1≤10^47*((h:ℝ)+1)^(S.rankPower+1)) (hi : (i:ℝ)≤10000*((h:ℝ)+1))
    (rad : -log r ≤ (i:ℝ)*(10^9*((E:ℝ)+1)*((h:ℝ)+1)^S.logPower))
    (sm : (r*scale h d^E/4)^(d+1)*(P:ℝ)≤10^5/(dyadic h)^2) :
    log P ≤ 10^65*((E:ℝ)+1)*((h:ℝ)+1)^(exponent S) := by
  let H := (h:ℝ)+1
  let F := (E:ℝ)+1
  have HH : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have FF : 1≤F := by dsimp [F]; linarith [Nat.cast_nonneg (α:=ℝ) E]
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have t := log_le_log (by positivity [sc_pos h d]) sm
  rw [log_mul (by positivity [sc_pos h d]) hp.ne',log_pow,log_div (by positivity [sc_pos h d]) (by norm_num),
    log_mul hr.ne' (by positivity [sc_pos h d]),log_pow,log_div (by norm_num) (by positivity [dyadic_pos h]),
    log_pow,log_pow,log_dyadic] at t
  push_cast at t
  have ht := log_le_self (by norm_num : 0≤(10:ℝ))
  have l4 := log_le_self (by norm_num : 0≤(4:ℝ))
  have hlog2 := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(2:ℝ))) (by positivity : 0≤(h:ℝ))
  have rhs : 5*log 10+2*((h:ℝ)*log 2) ≤ 100*H := by dsimp [H]; linarith
  have dc := dim_coarse S HH hd
  have sc := mul_le_mul_of_nonneg_left (scale_log dc) (show 0≤(E:ℝ) by positivity)
  have ir := mul_le_mul_of_nonneg_right hi (show 0≤10^9*F*H^S.logPower by positivity)
  change (i:ℝ)*(10^9*F*H^S.logPower) ≤ 10000*H*(10^9*F*H^S.logPower) at ir
  change -log r ≤ (i:ℝ)*(10^9*F*H^S.logPower) at rad
  change (E:ℝ)* -log (scale h d) ≤ E*(600*H) at sc
  have H3 := le_self_pow₀ HH (Nat.succ_ne_zero S.logPower)
  have eH : (E:ℝ)*H ≤ F*H^(S.logPower+1) := by
    apply mul_le_mul _ H3 (by positivity) (by positivity)
    dsimp [F]; linarith
  have F3 : 1≤F*H^(S.logPower+1) := one_le_mul_of_one_le_of_one_le FF (one_le_pow₀ HH)
  have block : -log r-(E:ℝ)*log (scale h d)+log 4 ≤ 10^14*F*H^(S.logPower+1) := by
    rw [pow_succ H S.logPower] at eH F3 ⊢
    nlinarith only [l4,ir,rad,sc,eH,F3]
  have bd := mul_le_mul_of_nonneg_left block (show 0≤(d:ℝ)+1 by positivity)
  have dim := mul_le_mul_of_nonneg_right hd (show 0≤10^14*F*H^(S.logPower+1) by positivity)
  change ((d:ℝ)+1)*(10^14*F*H^(S.logPower+1)) ≤ 10^47*H^(S.rankPower+1)*(10^14*F*H^(S.logPower+1)) at dim
  have finalH : H≤F*H^(exponent S) := by
    calc H ≤ H^(exponent S) := le_self_pow₀ HH (by unfold exponent; omega)
         _ ≤ F*H^(exponent S) := le_mul_of_one_le_left (by positivity) FF
  change log P ≤ 10^65*F*H^(exponent S)
  unfold exponent at finalH ⊢
  rw [pow_add] at finalH ⊢
  nlinarith only [t,rhs,bd,dim,finalH]

private theorem growth {gain : ℝ} {h chunk : ℕ} (hg : 2≤gain^chunk) :
    1<dyadic h*gain^(chunk*(h+1)) := by
  have pp : (2:ℝ)^(h+1) ≤ (gain^chunk)^(h+1) := pow_le_pow_left₀ (by norm_num) hg _
  have eq : dyadic h*2^(h+1)=2 := by
    rw [dyadic,pow_succ,←mul_assoc,←mul_pow]
    norm_num
  rw [pow_mul]
  calc (1:ℝ)<2 := by norm_num
       _ = dyadic h*2^(h+1) := eq.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left pp (dyadic_pos _).le

attribute [local irreducible] dyadic scale rankCost retention

def chunk : ℕ := 10000
def growthFactor : ℝ := 1+1/10000

private theorem blockGrowth : (2:ℝ) ≤ growthFactor^chunk := by
  unfold growthFactor chunk
  calc (2:ℝ) = 1+(10000:ℕ)*(1/10000:ℝ) := by norm_num
       _ ≤ (1+1/10000:ℝ)^(10000:ℕ) := one_add_mul_le_pow (by norm_num) 10000

attribute [local irreducible] chunk growthFactor

theorem dyadic_lifetime (h : ℕ) : 1<dyadic h*growthFactor^(chunk*(h+1)) :=
  growth blockGrowth

set_option linter.constructorNameAsVariable false in
/-- A multiplicative gain costs only linearly many steps in the dyadic exponent. -/
theorem log_bound (A : Finset (ZMod P)) (h E : ℕ)
    (hdens : dyadic h≤(A.card:ℝ)/P) (reg : Finset (ZMod P) → ℝ → Prop)
    (base : reg ∅ 1) (step : Step S A h reg E) :
    log P ≤ 10^65*((E:ℝ)+1)*((h:ℝ)+1)^(exponent S) := by
  let M := chunk*(h+1)
  let H := (h:ℝ)+1
  let F := (E:ℝ)+1
  let gain := growthFactor
  have HH : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have FF : 1≤F := by dsimp [F]; linarith [Nat.cast_nonneg (α:=ℝ) E]
  have gain1 : 1≤gain := by norm_num [gain,growthFactor]
  have gain0 : 0<gain := by norm_num [gain,growthFactor]
  have later : 1<dyadic h*gain^M := by
    exact growth (chunk:=chunk) (h:=h) blockGrowth
  by_contra! bad
  have stage (i : ℕ) (hi : i≤M) :
      ∃ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P),
        Γ.card ≤ i*rankCost S h ∧ 0<r ∧ r≤1 ∧ reg Γ r ∧
        -log r≤(i:ℝ)*(10^9*F*H^S.logPower) ∧ dyadic h*gain^i ≤ avg A (bohr Γ r) x := by
    induction i with
    | zero => exact ⟨∅,1,0,by simp,by norm_num,le_rfl,base,by simp,by simpa [Erdos142BohrIteration.avg_full] using hdens⟩
    | succ i ih =>
      obtain ⟨Γ,r,x,hlen,hr,hr1,hreg,hbudget,hden⟩ := ih (by omega)
      have ih' : (i:ℝ)≤10000*H := by
        dsimp [H]; exact_mod_cast (show i≤10000*(h+1) by change i+1≤chunk*(h+1) at hi; rw [chunk] at hi; omega)
      have hd : (Γ.card:ℝ)+1≤10^47*H^(S.rankPower+1) := by
        have t : (Γ.card:ℝ)≤(i:ℝ)*((S.rankFactor:ℝ)*H^S.rankPower) := by
          dsimp [H]; unfold rankCost at hlen; exact_mod_cast hlen
        have sf : (S.rankFactor:ℝ) ≤ 10^42 := by exact_mod_cast S.factor_le
        have t' := mul_le_mul ih' (mul_le_mul_of_nonneg_right sf (show 0≤H^S.rankPower by positivity))
          (show 0≤(S.rankFactor:ℝ)*H^S.rankPower by positivity) (by positivity)
        have hp := one_le_pow₀ HH (n:=S.rankPower+1)
        rw [pow_succ H S.rankPower] at hp ⊢
        nlinarith only [t,t',hp]
      have hl : dyadic h ≤ dyadic h*gain^i := le_mul_of_one_le_right (dyadic_pos _).le (one_le_pow₀ gain1)
      rcases step Γ r x _ hr hr1 hl (hden.trans (avg_le_one _ _ _)) hreg hden with
        sm | ⟨Γ',r',x',hd',sh,rr,reg',den'⟩
      · exact False.elim (bad.not_ge (cutoff S hr hd ih' hbudget sm))
      · have pp : 0<r*retention S h Γ.card E := mul_pos hr (ret_pos S h Γ.card E)
        have ls := log_le_log (x:=r*retention S h Γ.card E) (y:=r') pp sh
        rw [log_mul hr.ne' (ret_pos S _ _ _).ne'] at ls
        have ss := retention_log S E hd
        change -log (retention S h Γ.card E) ≤ 10^9*F*H^S.logPower at ss
        refine ⟨Γ',r',x',by rw [Nat.succ_mul]; omega,pp.trans_le sh,rr,reg',?_,?_⟩
        · push_cast; linarith
        · rw [show (1+1/10000:ℝ)=gain by simp only [gain,growthFactor]] at den'
          convert den' using 1
          rw [pow_succ]; ring
  obtain ⟨Γ,r,x,_,_,_,_,_,endden⟩ := stage M le_rfl
  exact later.not_ge (endden.trans (avg_le_one _ _ _))


theorem choose_dyadic {u : ℝ} (hu1 : 1≤u) :
    ∃ h : ℕ, 1≤h ∧ dyadic h≤u⁻¹ ∧ (h:ℝ)+1≤3*(1+log u) := by
  have hu : 0<u := by linarith
  have lu := log_nonneg hu1
  let h := ⌈2*log u⌉₊+1
  have hlow : 2*log u ≤ (h:ℝ) := by
    have t := Nat.le_ceil (2*log u)
    dsimp [h]; push_cast; linarith
  have hhigh : (h:ℝ)+1 ≤ 3*(1+log u) := by
    have t := Nat.ceil_lt_add_one (show 0≤2*log u by positivity)
    dsimp [h]; push_cast; linarith
  refine ⟨h,by dsimp [h]; omega,?_,hhigh⟩
  apply (log_le_log_iff (dyadic_pos h) (inv_pos.mpr hu)).mp
  rw [log_dyadic,log_inv]
  have l2 : (1/2:ℝ)≤log 2 := by linarith only [Real.log_two_gt_d9]
  have lt2 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) h)
  linarith

/-- The scale is chosen from the initial density after the local hypotheses are supplied. -/
theorem cap_of_steps (A : Finset (ZMod P)) (ne : A.Nonempty) (E : ℕ)
    (steps : ∀ h : ℕ, 1≤h → dyadic h≤(A.card:ℝ)/P →
      ∃ reg : Finset (ZMod P) → ℝ → Prop, reg ∅ 1 ∧ Step S A h reg E) :
    log P ≤ 10^75*((E:ℝ)+1)*(1+log ((P:ℝ)/A.card))^(exponent S) := by
  let u := (P:ℝ)/A.card
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have ha : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have hu : 0<u := div_pos hp ha
  have hu1 : 1≤u := (one_le_div ha).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have lu := log_nonneg hu1
  obtain ⟨h,hone,hs,hhigh⟩ := choose_dyadic hu1
  have hdens : dyadic h≤(A.card:ℝ)/P := by simpa only [u,inv_div] using hs
  obtain ⟨reg,base,step⟩ := steps h hone hdens
  have key := log_bound S A h E hdens reg base step
  have pw := pow_le_pow_left₀ (by positivity : 0≤(h:ℝ)+1) hhigh (exponent S)
  rw [mul_pow] at pw
  have scaled := mul_le_mul_of_nonneg_left pw (show 0≤10^65*((E:ℝ)+1) by positivity)
  change log P ≤ 10^75*((E:ℝ)+1)*(1+log u)^(exponent S)
  calc log P ≤ _ := key.trans scaled
       _ ≤ _ := by
         calc _ = (10^65*3^(exponent S))*(((E:ℝ)+1)*(1+log u)^(exponent S)) := by ring
              _ ≤ 10^75*(((E:ℝ)+1)*(1+log u)^(exponent S)) := by
                have hn : exponent S≤12 := by unfold exponent; have := S.rank_le; have := S.log_le; omega
                have h3 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hn
                gcongr
                calc (10:ℝ)^65*3^(exponent S) ≤ 10^65*3^12 := by gcongr
                     _ ≤ _ := by norm_num
              _ = _ := by ring

def CapBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ P : ℕ, P.Prime → 2<P → ∀ A : Finset (ZMod P), A.Nonempty →
    ThreeAPFree (A : Set (ZMod P)) → log P≤C*(1+log ((P:ℝ)/A.card))^n

/-- Inverting the power produces a stretched exponential with an explicit prefactor. -/
theorem invert {n : ℕ} (hn : 0<n) {L C u : ℝ} (hL : 0≤L) (hC : 0<C) (hu : 1≤u)
    (bound : L≤C*(1+log u)^n) :
    u⁻¹ ≤ exp (1-L^((n:ℝ)⁻¹)/C^((n:ℝ)⁻¹)) := by
  have hlu := log_nonneg hu
  have t : L^((n:ℝ)⁻¹)/C^((n:ℝ)⁻¹) ≤ 1+log u := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by linarith)
    rw [div_pow]
    have pL := rpow_inv_natCast_pow (n:=n) hL hn.ne'
    have pC := rpow_inv_natCast_pow (n:=n) hC.le hn.ne'
    rw [pL,pC,div_le_iff₀ hC]
    simpa only [mul_comm] using bound
  rw [←exp_log (inv_pos.mpr (by linarith : 0<u)),log_inv]
  apply exp_le_exp.mpr
  linarith

theorem cyclic_bound {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0<C) (cap : CapBound n C)
    (P : ℕ) (hp : P.Prime) (hP : 2<P) (A : Finset (ZMod P))
    (ne : A.Nonempty) (free : ThreeAPFree (A : Set (ZMod P))) :
    (A.card:ℝ) ≤ P*exp (1-(log P)^((n:ℝ)⁻¹)/C^((n:ℝ)⁻¹)) := by
  let : NeZero P := ⟨hp.ne_zero⟩
  have ha : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have pp : (0:ℝ)<P := by exact_mod_cast hp.pos
  have hu : (1:ℝ)≤(P:ℝ)/A.card :=
    (one_le_div ha).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have est := invert hn (log_nonneg (by exact_mod_cast (show 1≤P by omega))) hC hu (cap P hp hP A ne free)
  rw [inv_div] at est
  simpa only [mul_comm] using (div_le_iff₀ pp).mp est

theorem r_three_bound {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0<C) (cap : CapBound n C) {N : ℕ} (hN : 0<N) :
    (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-(log N)^((n:ℝ)⁻¹)/C^((n:ℝ)⁻¹)) := by
  obtain ⟨P,hP,hl,hh,A,ne,hcard,free⟩ := Erdos142BohrUpper.exists_prime_cap N hN
  have Npos : (0:ℝ)<N := by exact_mod_cast hN
  have hlN : 0≤log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hpow := rpow_le_rpow hlN (log_le_log (y:=(P:ℝ)) Npos (by exact_mod_cast (show N≤P by omega))) (by positivity : 0≤(n:ℝ)⁻¹)
  have rat := div_le_div_of_nonneg_right hpow (rpow_nonneg hC.le (n:ℝ)⁻¹)
  rw [Erdos142BohrUpper.r_three_eq_roth,←hcard]
  exact (cyclic_bound hn hC cap P hP (by omega) A ne free).trans
    (mul_le_mul (by exact_mod_cast hh) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity))

theorem eventually_r_three {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0<C) (cap : CapBound n C) :
    ∀ᶠ N : ℕ in atTop, (Erdos142General.r 3 N:ℝ) ≤
      N*exp (-((2*C^((n:ℝ)⁻¹))⁻¹)*(log N)^((n:ℝ)⁻¹)) := by
  let D := C^((n:ℝ)⁻¹)
  have hD : 0<D := rpow_pos_of_pos hC _
  have ht : Tendsto (fun N : ℕ => (log (N:ℝ))^((n:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop ((2*D)*(1+log 4))] with N hN hlarge
  have est := r_three_bound hn hC cap (by omega : 0<N)
  let t := (log (N:ℝ))^((n:ℝ)⁻¹)
  change 2*D*(1+log 4)≤t at hlarge
  have hbig : 1+log 4 ≤ t/(2*D) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have eq : t/D = t/(2*D) + t/(2*D) := by field_simp; ring
  have sharp : log 4+(1-t/D) ≤ -((2*D)⁻¹)*t := by rw [eq]; simp only [div_eq_mul_inv] at *; linarith
  calc (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-t/D) := est
       _ = (N:ℝ)*exp (log 4+(1-t/D)) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<4)]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr sharp) (by positivity)

end Erdos142KMBudget
