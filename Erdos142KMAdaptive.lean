import Erdos142KMBudget

/-! Iteration with a logarithmic radius cost charged to the density gain. -/

noncomputable section
namespace Erdos142KMAdaptive
open Real Finset Filter Erdos142KMBudget Erdos142BohrGeometry Erdos142Bohr
open scoped Topology
variable {P : ℕ} [NeZero P]

def Step (A : Finset (ZMod P)) (h : ℕ) (reg : Finset (ZMod P) → ℝ → Prop) (C : ℕ) : Prop :=
  ∀ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
    0<r → r≤1 → dyadic h≤α → α≤1 → reg Γ r → α≤avg A (bohr Γ r) x →
    (r/(10^C*((Γ.card:ℝ)+1)^C))^(Γ.card+1)*(P:ℝ) ≤ 10^C/(dyadic h)^2 ∨
    ∃ (Λ : Finset (ZMod P)) (b : ℝ) (y : ZMod P) (σ : ℝ),
      1+1/10000≤σ ∧ Λ.card≤Γ.card+10^C*(h+1)^4 ∧
      r*(1/(((Γ.card:ℝ)+1)*10^C*((h:ℝ)+1)^C))^((C:ℝ)*(1+log σ))≤b ∧
      b≤1 ∧ reg Λ b ∧ σ*α≤avg A (bohr Λ b) y

private def cost (C : ℕ) (H : ℝ) := 100*((C:ℝ)+1)^2*(1+log H)

private theorem cost_pos (C : ℕ) {H : ℝ} (hH : 1≤H) : 0<cost C H := by
  have := log_nonneg hH
  unfold cost
  positivity

private theorem scale_bounds {C d : ℕ} {H : ℝ} (hH : 1≤H)
    (hd : (d:ℝ)+1 ≤ 10^(C+5)*H^5) :
    (C:ℝ)*log (((d:ℝ)+1)*10^C*H^C) ≤ cost C H ∧
    log ((10:ℝ)^C*((d:ℝ)+1)^C) ≤ cost C H := by
  have dl := log_le_log (by positivity) hd
  rw [log_mul (by positivity) (by positivity : H^5≠0),log_pow,log_pow] at dl
  push_cast at dl
  have t10 := log_le_self (by norm_num : 0≤(10:ℝ))
  have h10 := mul_le_mul_of_nonneg_left t10 (show 0≤(C:ℝ)+5 by positivity)
  have hm := mul_le_mul_of_nonneg_left t10 (Nat.cast_nonneg (α:=ℝ) C)
  have lh := log_nonneg hH
  have hlog : log ((d:ℝ)+1) ≤ 10*((C:ℝ)+5)+5*log H := by nlinarith only [dl,h10]
  have cdim := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) C)
  have cc10 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) C)
  have c0 := Nat.cast_nonneg (α:=ℝ) C
  have cl := mul_nonneg c0 lh
  have ccl := mul_nonneg c0 cl
  unfold cost
  constructor
  · rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
    nlinarith only [cdim,cc10,c0,cl,ccl,lh,sq_nonneg (C:ℝ)]
  · rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    nlinarith only [cdim,hm,c0,cl,ccl,lh,sq_nonneg (C:ℝ)]

private theorem cutoff {C h d i : ℕ} {r α : ℝ} (hr : 0<r) (hα : 0<α) (h1 : α≤1)
    (hd : (d:ℝ)+1 ≤ 10^(C+5)*((h:ℝ)+1)^5) (hi : (i:ℝ)≤10000*((h:ℝ)+1))
    (radius : -log r≤((i:ℝ)+log α-log (dyadic h))*cost C ((h:ℝ)+1))
    (sm : (r/(10^C*((d:ℝ)+1)^C))^(d+1)*(P:ℝ) ≤ 10^C/(dyadic h)^2) :
    log P ≤ 10^(C+20)*((C:ℝ)+1)^2*((h:ℝ)+1)^6*(1+log ((h:ℝ)+1)) := by
  let H := (h:ℝ)+1
  let D := (C:ℝ)+1
  let L := 1+log H
  have hH : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hD : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) C]
  have hL : 1≤L := by dsimp [L]; linarith [log_nonneg hH]
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have hden := (scale_bounds hH hd).2
  have lh2 := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(2:ℝ))) (Nat.cast_nonneg (α:=ℝ) h)
  have hla := log_le_log hα h1
  rw [log_one] at hla
  have geo : (i:ℝ)+log α-log (dyadic h) ≤ 10002*H := by
    rw [log_dyadic]; dsimp [H] at hi ⊢; linarith
  have use := mul_le_mul_of_nonneg_right geo (cost_pos C hH).le
  have den : -log r+log ((10:ℝ)^C*((d:ℝ)+1)^C) ≤ 10^7*D^2*H*L := by
    have hcost : cost C H ≤ H*cost C H := le_mul_of_one_le_left (cost_pos C hH).le hH
    change -log r ≤ ((i:ℝ)+log α-log (dyadic h))*cost C H at radius
    change (i:ℝ)+log α-log (dyadic h) ≤ 10002*H at geo
    change log ((10:ℝ)^C*((d:ℝ)+1)^C) ≤ cost C H at hden
    have th := radius.trans use
    change -log r ≤ 10002*H*(100*D^2*L) at th
    change log ((10:ℝ)^C*((d:ℝ)+1)^C) ≤ 100*D^2*L at hden
    change 100*D^2*L ≤ H*(100*D^2*L) at hcost
    nlinarith only [th,hden,hcost,show 0≤ D^2*H*L by positivity]
  have st := log_le_log (by positivity) sm
  rw [log_mul (by positivity) hp.ne',log_pow,log_div hr.ne' (by positivity),
    log_div (by positivity) (by positivity [dyadic_pos h]),log_pow,log_pow,log_dyadic] at st
  push_cast at st
  have ht := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(10:ℝ))) (Nat.cast_nonneg (α:=ℝ) C)
  have lo : (C:ℝ)*log 10+2*((h:ℝ)*log 2) ≤ 20*D*H := by
    dsimp [H,D]; nlinarith only [ht,lh2,Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) C,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_nonneg (α:=ℝ) C)]
  have dom := mul_le_mul_of_nonneg_left den (show 0≤(d:ℝ)+1 by positivity)
  have fn := mul_le_mul_of_nonneg_right hd (show 0≤10^7*D^2*H*L by positivity)
  change ((d:ℝ)+1)*(10^7*D^2*H*L) ≤ 10^(C+5)*H^5*(10^7*D^2*H*L) at fn
  have small : D*H ≤ 10^C*D^2*H^6*L := by
    have f1 : D≤(10:ℝ)^C*D^2 := (le_self_pow₀ hD (by decide : 2≠0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    calc D*H ≤ (10:ℝ)^C*D^2*H^6 := mul_le_mul f1 (le_self_pow₀ hH (by decide)) (by positivity) (by positivity)
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  change log P ≤ 10^(C+20)*D^2*H^6*L
  rw [pow_add (10:ℝ) C 5] at fn
  rw [pow_add (10:ℝ) C 20]
  nlinarith only [st,lo,dom,fn,small,show 0≤(10:ℝ)^C*D^2*H^6*L by positivity]

attribute [local irreducible] chunk growthFactor

/-- The total logarithm of the density gains telescopes over all increments. -/
theorem log_bound (A : Finset (ZMod P)) (h C : ℕ) (hdens : dyadic h≤(A.card:ℝ)/P)
    (reg : Finset (ZMod P) → ℝ → Prop) (base : reg ∅ 1) (step : Step A h reg C) :
    log P ≤ 10^(C+20)*((C:ℝ)+1)^2*((h:ℝ)+1)^6*(1+log ((h:ℝ)+1)) := by
  let M := chunk*(h+1)
  let H := (h:ℝ)+1
  have hH : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have ap := dyadic_pos h
  have gf : 1≤growthFactor := by norm_num [growthFactor]
  have later := dyadic_lifetime h
  by_contra! bad
  have state (i : ℕ) (hi : i≤M) : ∃ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
      Γ.card ≤ i*(10^C*(h+1)^4) ∧ 0<r ∧ r≤1 ∧ reg Γ r ∧ dyadic h*growthFactor^i≤α ∧
      -log r≤((i:ℝ)+log α-log (dyadic h))*cost C H ∧ α≤avg A (bohr Γ r) x := by
    induction i with
    | zero => exact ⟨∅,1,0,dyadic h,by simp,by norm_num,le_rfl,base,by simp,by simp,
        by simpa only [Erdos142BohrIteration.avg_full] using hdens⟩
    | succ i ih =>
      obtain ⟨Γ,r,x,α,hd,hr,hr1,hreg,hgrow,hrad,havg⟩ := ih (by omega)
      have hα := (le_mul_of_one_le_right ap.le (one_le_pow₀ gf (n:=i))).trans hgrow
      have αp := ap.trans_le hα
      have α1 := havg.trans (avg_le_one _ _ _)
      have ib : (i:ℝ)≤10000*H := by
        dsimp [H]; exact_mod_cast (show i≤10000*(h+1) by change i+1≤chunk*(h+1) at hi; rw [chunk] at hi; omega)
      have db : (Γ.card:ℝ)+1 ≤ 10^(C+5)*H^5 := by
        have hdc : (Γ.card:ℝ)≤(i:ℝ)*(10^C*H^4) := by dsimp [H]; exact_mod_cast hd
        have ti := mul_le_mul_of_nonneg_right ib (show 0≤(10:ℝ)^C*H^4 by positivity)
        have q : 1≤(10:ℝ)^C*H^5 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hH)
        rw [pow_add (10:ℝ) C 5]
        nlinarith only [hdc,ti,q]
      rcases step Γ r x α hr hr1 hα α1 hreg havg with sm | ⟨Λ,b,y,σ,σg,d',b',b1,reg',avg'⟩
      · exact False.elim (bad.not_ge (cutoff hr αp α1 db ib hrad sm))
      · have σ1 : 1≤σ := by linarith only [σg]
        have σp : 0<σ := by linarith
        have lp : 0≤1+log σ := by linarith [log_nonneg σ1]
        let T := ((Γ.card:ℝ)+1)*10^C*H^C
        have tp : 0<T := by dsimp [T]; positivity
        have bp : 0<r*(1/T)^((C:ℝ)*(1+log σ)) := mul_pos hr (rpow_pos_of_pos (by positivity) _)
        have lb := log_le_log bp b'
        rw [log_mul hr.ne' (by positivity),log_rpow (by positivity),one_div,log_inv] at lb
        have lc := mul_le_mul_of_nonneg_right (scale_bounds hH db).1 lp
        change (C:ℝ)*log T*(1+log σ)≤cost C H*(1+log σ) at lc
        refine ⟨Λ,b,y,σ*α,by rw [Nat.succ_mul]; omega,bp.trans_le b',b1,reg',?_,?_,avg'⟩
        · rw [pow_succ,mul_comm σ α]
          rw [←mul_assoc]
          exact mul_le_mul hgrow (by simpa only [growthFactor] using σg) (by norm_num [growthFactor]) αp.le
        · rw [log_mul σp.ne' αp.ne']
          push_cast
          linarith only [lb,lc,hrad]
  obtain ⟨Γ,r,x,α,_,_,_,_,gr,_,v⟩ := state M le_rfl
  exact later.not_ge (gr.trans (v.trans (avg_le_one _ _ _)))


def CapBound (K : ℝ) : Prop :=
  ∀ P : ℕ, P.Prime → 2<P → ∀ A : Finset (ZMod P), A.Nonempty →
    ThreeAPFree (A : Set (ZMod P)) →
      let V := 1+log ((P:ℝ)/A.card)
      log P ≤ K*V^6*(1+log V)

theorem cap_of_steps (A : Finset (ZMod P)) (ne : A.Nonempty) (C : ℕ)
    (steps : ∀ h : ℕ, 1≤h → dyadic h≤(A.card:ℝ)/P →
      ∃ reg : Finset (ZMod P) → ℝ → Prop, reg ∅ 1 ∧ Step A h reg C) :
    let V := 1+log ((P:ℝ)/A.card)
    log P ≤ (10^(C+24)*((C:ℝ)+1)^2)*V^6*(1+log V) := by
  let u := (P:ℝ)/A.card
  let V := 1+log u
  have ha : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have hu : 1≤u := (one_le_div ha).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have v1 : 1≤V := by dsimp [V]; linarith [log_nonneg hu]
  obtain ⟨h,hpos,hda,hs⟩ := choose_dyadic hu
  change (h:ℝ)+1≤3*V at hs
  have hd : dyadic h≤(A.card:ℝ)/P := by simpa only [u,inv_div] using hda
  obtain ⟨reg,base,step⟩ := steps h hpos hd
  have key := log_bound A h C hd reg base step
  have lh := log_le_log (by positivity) hs
  rw [log_mul (by norm_num : (3:ℝ)≠0) (by linarith)] at lh
  have sl : 1+log ((h:ℝ)+1) ≤ 4*(1+log V) := by
    linarith [log_le_self (by norm_num : 0≤(3:ℝ)),log_nonneg v1]
  have square := pow_le_pow_left₀ (by positivity : 0≤(h:ℝ)+1) hs 6
  rw [mul_pow] at square
  have hh : 1≤(h:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  have product := mul_le_mul square sl (by linarith [log_nonneg hh]) (by positivity : 0≤(3:ℝ)^6*V^6)
  have sp := mul_le_mul_of_nonneg_left product (show 0≤10^(C+20)*((C:ℝ)+1)^2 by positivity)
  change log P ≤ 10^(C+24)*((C:ℝ)+1)^2*V^6*(1+log V)
  rw [pow_add (10:ℝ) C 24]
  rw [pow_add (10:ℝ) C 20] at key sp
  have p : 0≤(10:ℝ)^C*((C:ℝ)+1)^2*V^6*(1+log V) := by have := log_nonneg v1; positivity
  nlinarith only [key,sp,p]

/-- If the inverse density exceeds the interval scale the logarithmic correction
is automatic. Otherwise its logarithm can be bounded at that scale. -/
theorem invert {L K u : ℝ} (hL : 1≤L) (hK : 1≤K) (hu : 1≤u)
    (bound : L≤K*(1+log u)^6*(1+log (1+log u))) :
    u⁻¹ ≤ exp (1-(L/(1+log L))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹)) := by
  let V := 1+log u
  have v1 : 1≤V := by dsimp [V]; linarith [log_nonneg hu]
  have l1 : 1≤1+log L := by linarith [log_nonneg hL]
  have geom : L≤K*V^6*(1+log L) := by
    by_cases hv : V≤L
    · exact bound.trans (mul_le_mul_of_nonneg_left (by linarith [log_le_log (by linarith : 0<V) hv]) (by positivity))
    · calc L ≤ V := le_of_not_ge hv
           _ ≤ V^6 := le_self_pow₀ v1 (by decide)
           _ ≤ K*V^6 := le_mul_of_one_le_left (by positivity) hK
           _ ≤ _ := le_mul_of_one_le_right (by positivity) l1
  have t := (div_le_iff₀ (by linarith : 0<1+log L)).mpr geom
  change L/(1+log L)≤K*(1+log u)^6 at t
  exact Erdos142KMBudget.invert (by decide : 0<6) (by positivity) (by linarith) hu t

theorem r_three_bound {K : ℝ} (hK : 1≤K) (cap : CapBound K) {N : ℕ} (hN : 3≤N) :
    (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-
      (log N/(1+log (log N)))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹)) := by
  obtain ⟨P,pr,lo,hi,A,ne,card,free⟩ := Erdos142BohrUpper.exists_prime_cap N (by omega)
  let : NeZero P := ⟨pr.ne_zero⟩
  have ap : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have pp : (0:ℝ)<P := by exact_mod_cast pr.pos
  have ll : 1≤log (N:ℝ) :=
    (le_log_iff_exp_le np).mpr (exp_one_lt_three.le.trans (by exact_mod_cast hN))
  have u1 : (1:ℝ)≤(P:ℝ)/A.card :=
    (one_le_div ap).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have m := (log_le_log (y:=(P:ℝ)) np (by exact_mod_cast (show N≤P by omega))).trans (cap P pr (by omega) A ne free)
  have est := invert ll hK u1 m
  rw [inv_div] at est
  rw [Erdos142BohrUpper.r_three_eq_roth,←card]
  exact ((div_le_iff₀ pp).mp est).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (exp_pos _).le)

theorem eventually_r_three {K : ℝ} (hK : 1≤K) (cap : CapBound K) :
    ∀ᶠ N : ℕ in atTop, (Erdos142General.r 3 N:ℝ) ≤
      N*exp (-(log N/(1+log (log N)))^((6:ℝ)⁻¹)/(2*K^((6:ℝ)⁻¹))) := by
  let D := K^((6:ℝ)⁻¹)
  have hD : 0<D := rpow_pos_of_pos (by linarith) _
  have hinv : Tendsto (fun x : ℝ => (1+log x)/x) atTop (𝓝 0) := by
    have a := tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have b := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [pow_zero,pow_one,one_mul,add_zero,Pi.add_apply,zero_add,add_div] using a.add b
  have hyp : Tendsto (fun x : ℝ => (1+log x)/x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hinv,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    change 0<(1+log x)/x
    exact div_pos (by linarith [log_nonneg hx]) (by linarith)
  have hT : Tendsto (fun x : ℝ => x/(1+log x)) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hyp
  have ht : Tendsto (fun N : ℕ => (log N/(1+log (log N)))^((6:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (hT.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 3,ht.eventually_ge_atTop ((2*D)*(1+log 4))] with N hn hlarge
  let t := (log N/(1+log (log N)))^((6:ℝ)⁻¹)
  change 2*D*(1+log 4)≤t at hlarge
  have hbig : 1+log 4 ≤ t/(2*D) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have eq : t/D=t/(2*D)+t/(2*D) := by field_simp; ring
  have sharp : log 4+(1-t/D) ≤ -t/(2*D) := by rw [eq,neg_div]; linarith
  calc (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-t/D) := r_three_bound hK cap hn
       _ = (N:ℝ)*exp (log 4+(1-t/D)) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<4)]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr sharp) (by positivity)



/-- A fixed density gain and integer-power radius bound suffice for the adaptive iteration. -/
def FixedStep (A : Finset (ZMod P)) (h : ℕ) (reg : Finset (ZMod P) → ℝ → Prop) (C : ℕ) : Prop :=
  ∀ (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ),
    0<r → r≤1 → dyadic h≤α → α≤1 → reg Γ r → α≤avg A (bohr Γ r) x →
    (r/(10^C*((Γ.card:ℝ)+1)^16))^(Γ.card+1)*(P:ℝ) ≤ 10^5/(dyadic h)^2 ∨
    ∃ (Λ : Finset (ZMod P)) (b : ℝ) (y : ZMod P),
      Λ.card≤Γ.card+10^C*(h+1)^4 ∧ r/(((Γ.card:ℝ)+1)^17*10^C*((h:ℝ)+1)^4)≤b ∧
      b≤1 ∧ reg Λ b ∧ (1+1/10000)*α≤avg A (bohr Λ b) y

theorem of_fixed {A : Finset (ZMod P)} {h C : ℕ} {reg : Finset (ZMod P) → ℝ → Prop}
    (hC : 17≤C) (fixed : FixedStep A h reg C) : Step A h reg C := by
  intro Γ r x α hr hr1 had ha1 reg0 avg0
  let D := (Γ.card:ℝ)+1
  let H := (h:ℝ)+1
  let T := D*10^C*H^C
  have d1 : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) Γ.card]
  have h1 : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have x1 : (1:ℝ)≤10^C := one_le_pow₀ (by norm_num)
  have t1 : 1≤T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le d1 x1) (one_le_pow₀ h1)
  rcases fixed Γ r x α hr hr1 had ha1 reg0 avg0 with stop | ⟨Λ,b,y,sz,bnd,b1,rg,ag⟩
  · left
    calc (r/(10^C*D^C))^(Γ.card+1)*(P:ℝ) ≤ (r/(10^C*D^16))^(Γ.card+1)*P := by
           gcongr
           omega
         _ ≤ 10^5/(dyadic h)^2 := stop
         _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by omega : 5≤C)) (sq_nonneg _)
  · right
    let σ := (1+1/10000:ℝ)
    refine ⟨Λ,b,y,σ,by rfl,sz,?_,b1,rg,ag⟩
    have σ1 : 1≤σ := by norm_num [σ]
    have e : (C:ℝ)≤C*(1+log σ) := le_mul_of_one_le_right (by positivity) (by linarith [log_nonneg σ1])
    have tn : 0<T := by linarith
    have tinv : 1/T≤1 := (div_le_one tn).mpr t1
    have ea : (1/T)^((C:ℝ)*(1+log σ))≤(1/T)^(C:ℝ) := rpow_le_rpow_of_exponent_ge (by positivity) tinv e
    rw [rpow_natCast,div_pow,one_pow] at ea
    have hdom : D^17*10^C*H^4 ≤ T^C := by
      dsimp only [T]; rw [mul_pow,mul_pow]
      have h4 : H^4 ≤ (H^C)^C :=
        (pow_le_pow_right₀ h1 (by omega : 4≤C)).trans (le_self_pow₀ (one_le_pow₀ h1) (by omega))
      exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ d1 hC) (le_self_pow₀ x1 (by omega))
        (by positivity) (by positivity)) h4 (by positivity) (by positivity)
    have q := ea.trans (one_div_le_one_div_of_le (by positivity) hdom)
    change r*(1/T)^((C:ℝ)*(1+log σ))≤b
    calc _ ≤ r*(1/(D^17*10^C*H^4)) := mul_le_mul_of_nonneg_left q hr.le
         _ = _ := by rw [mul_one_div]
         _ ≤ b := bnd


theorem cyclic_card {K : ℝ} (hK : 1≤K) (cap : CapBound K)
    (P : ℕ) (hp : P.Prime) (hP : 2<P) (A : Finset (ZMod P))
    (free : ThreeAPFree (A : Set (ZMod P))) :
    (A.card:ℝ) ≤ P*exp (1-(log P/(1+log (log P)))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹)) := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · simp only [card_empty,Nat.cast_zero]; positivity
  let : NeZero P := ⟨hp.ne_zero⟩
  have ap : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have pp : (0:ℝ)<P := by exact_mod_cast hp.pos
  have ll : 1≤log (P:ℝ) :=
    (le_log_iff_exp_le pp).mpr (exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤P by omega)))
  have u1 : (1:ℝ)≤(P:ℝ)/A.card :=
    (one_le_div ap).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have ep := invert ll hK u1 (cap P hp hP A ne free)
  rw [inv_div] at ep
  simpa only [mul_comm] using (div_le_iff₀ pp).mp ep

theorem small_ratio : (log 2/(1+log (log 2)))^((6:ℝ)⁻¹) ≤ 2 := by
  let L := log 2
  have L0 : 0<L := log_pos (by norm_num : (1:ℝ)<2)
  have L1 : L≤1 := by dsimp [L]; linarith only [log_two_lt_d9]
  have ll : -L≤log L := by
    have h := log_le_log (by norm_num : (0:ℝ)<1/2)
      (show (1/2:ℝ)≤L by dsimp [L]; linarith only [log_two_gt_d9])
    simpa only [one_div,log_inv] using h
  have den : 1/4≤1+log L := by dsimp [L] at ll ⊢; linarith only [ll,log_two_lt_d9]
  have rat : L/(1+log L) ≤ 64 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have u0 : 0≤L/(1+log L) := div_nonneg L0.le (by linarith)
  have root : (L/(1+log L))^((6:ℝ)⁻¹) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 6≠0) (by norm_num)
    have eq := rpow_inv_natCast_pow (n:=6) u0 (by decide)
    norm_num only [Nat.cast_ofNat] at eq
    rw [one_div] at eq
    rw [eq]; norm_num; exact rat
  exact root

set_option maxHeartbeats 600000 in
theorem r_three_all {K : ℝ} (hK : 1≤K) (cap : CapBound K) (N : ℕ) :
    (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-
      (log N/(1+log (log N)))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹)) := by
  by_cases hN : 3≤N
  · exact r_three_bound hK cap hN
  have bound : (Erdos142General.r 3 N:ℝ)≤N := by
    obtain ⟨S,sub,_,sz⟩ := Erdos142General.r_spec (by decide : 0<3) N
    exact_mod_cast (show Erdos142General.r 3 N≤N by simpa only [←sz,card_range] using card_le_card sub)
  apply bound.trans
  have h0 : N≤2 := by omega
  interval_cases N
  · simp
  · have e := Real.add_one_le_exp (1:ℝ)
    norm_num [Real.zero_rpow (by norm_num : (6:ℝ)⁻¹≠0)] at e ⊢
    linarith
  · simp only [Nat.cast_ofNat]
    let L := log 2
    have root : (L/(1+log L))^((6:ℝ)⁻¹) ≤ 2 := small_ratio
    have kr := one_le_rpow hK (by positivity : 0≤(6:ℝ)⁻¹)
    have rt : (L/(1+log L))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have ee : exp (-1) ≤ exp (1-(L/(1+log L))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹)) := exp_le_exp.mpr (by linarith)
    have e4 : 1≤4*exp (-1) := by
      rw [exp_neg,←div_eq_mul_inv]
      apply (one_le_div (exp_pos _)).mpr
      linarith only [exp_one_lt_three]
    change (2:ℝ)≤4*2*exp (1-(L/(1+log L))^((6:ℝ)⁻¹)/K^((6:ℝ)⁻¹))
    linarith only [e4,ee]

end Erdos142KMAdaptive
