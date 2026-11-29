import Erdos142OrbitApproximation

/-! Lower bounds for a prime-field phase cell with narrow active arcs and
sparse forbidden arcs at the other sites. -/
noncomputable section
namespace Erdos142OrbitGuard
open Finset Erdos142OrbitApproximation ZMod
open scoped Classical ComplexConjugate
variable {p : ℕ} [NeZero p]

private def trimmed (K M : ℕ) (θ : ℂ) (r : Fin (K+1)) : ℂ :=
  if r.val<M then (conj θ)^r.val else 0

private theorem truncate {R : Type*} [AddCommMonoid R] {K M : ℕ} (fit : M≤K)
    (f : ℕ→R) : (∑r:Fin (K+1), if r.val<M then f r.val else 0)=∑j∈range M,f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<M then f j else 0)]
  rw [←sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

private def probe (M : ℕ) (θ z : ℂ) : ℂ := ∑j∈range M,(conj θ*z)^j

private theorem trim_eval {K M : ℕ} (fit : M≤K) (θ z : ℂ) :
    poly (trimmed K M θ) z=probe M θ z := by
  simp only [poly,trimmed,ite_mul,zero_mul,←mul_pow,probe]
  exact truncate fit _

private theorem trim_energy {K M : ℕ} (fit : M≤K) (θ : ℂ) (u : ‖θ‖=1) :
    (∑r,‖trimmed K M θ r‖^2)=(M:ℝ) := by
  simp only [trimmed,apply_ite,ite_pow,norm_zero,zero_pow (by decide : 2≠0),norm_pow,Complex.norm_conj,u,one_pow]
  rw [truncate fit (fun _ => (1:ℝ))]; simp

private theorem probe_upper (M : ℕ) {θ z : ℂ} (ut : ‖θ‖=1) (uz : ‖z‖=1) :
    ‖probe M θ z‖≤M := by
  exact (norm_sum_le ..).trans (by simp [norm_pow,ut,uz])

private theorem probe_lower (M : ℕ) (mp : 0<M) {θ z : ℂ} (ut : ‖θ‖=1) (uz : ‖z‖=1)
    (close : ‖z-θ‖≤1/(2*(M:ℝ))) : (M:ℝ)/2≤‖probe M θ z‖ := by
  let v := conj θ*z
  have tm : conj θ*θ=1 := by rw [Complex.conj_mul',ut]; norm_num
  have near : ‖v-1‖=‖z-θ‖ := by
    rw [show v-1=conj θ*(z-θ) by rw [mul_sub,tm]]
    simp [ut]
  have vp : ‖v‖=1 := by simp [v,ut,uz]
  have powle (j : ℕ) : ‖v^j-1‖≤(j:ℝ)*‖z-θ‖ := by
    rw [←geom_sum_mul, norm_mul,near]
    gcongr
    exact (norm_sum_le ..).trans (by simp [norm_pow,vp])
  have mr : 0<(M:ℝ) := by exact_mod_cast mp
  have ind (j : ℕ) (hj : j∈range M) : ‖v^j-1‖≤1/2 := by
    apply (powle j).trans
    calc
      _ ≤ (M:ℝ)*(1/(2*(M:ℝ))) := mul_le_mul (by exact_mod_cast (mem_range.mp hj).le) close (norm_nonneg _) mr.le
      _ = _ := by field_simp
  have sumle := (norm_sum_le (range M) (fun j => v^j-1)).trans (sum_le_sum ind)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at sumle
  have tri := norm_sub_norm_le (M:ℂ) (probe M θ z)
  rw [Complex.norm_natCast,norm_sub_rev] at tri
  change ‖probe M θ z-(M:ℂ)‖≤_ at sumle
  linarith

private theorem inactive_moment {d K M : ℕ} (freq : Fin d → ZMod p) (θ : Fin d→ℂ)
    (unit : ∀i,‖θ i‖=1) {η : ZMod p} (joint : IndependentTo (Fin.snoc freq η) K)
    (fit : M≤K) (τ : ℂ) (uτ : ‖τ‖=1) :
    (∑x,‖probe M τ (stdAddChar (η*x))‖^2*fejer freq K θ x)=(M:ℝ)*((p:ℝ)*K^d) := by
  let w : Fin (d+1) → Fin (K+1) → ℂ := Fin.snoc (α:=fun _ => Fin (K+1) → ℂ) (fun i : Fin d => bulk K (θ i)) (trimmed K M τ)
  have e := product_parseval joint w
  simp only [Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,w,trim_eval fit,trim_energy fit τ uτ,
    bulk_energy K _ (unit _),prod_const,card_univ,Fintype.card_fin] at e
  simpa only [fejer,mul_comm,mul_left_comm,mul_assoc] using e

private theorem fejer_upper {d K : ℕ} (freq : Fin d→ZMod p) (θ : Fin d→ℂ)
    (unit : ∀i,‖θ i‖=1) (x : ZMod p) : fejer freq K θ x≤((K:ℝ)^2)^d := by
  calc
    _ ≤ ∏_i:Fin d,(K:ℝ)^2 := by
      apply prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => ?_)
      rw [bulk_eval]
      exact pow_le_pow_left₀ (norm_nonneg _) (probe_upper K (unit i) (AddChar.norm_apply ..)) _
    _ = _ := by simp

/-- An active phase cell costs a factor polynomial in the bandwidth for each
active site. All excluded arcs together consume at most a quarter of its
Fejér mass as soon as M is at least sixteen times their number. -/
theorem guarded_family {κ : Type*} {d K M : ℕ} (freq : Fin d → ZMod p) (θ : Fin d→ℂ)
    (inactive : Finset (ZMod p)) (taboo : Finset κ) (target : ZMod p→κ→ℂ) (unit : ∀i,‖θ i‖=1)
    (ut : ∀η∈inactive,∀τ∈taboo,‖target η τ‖=1) (ind : IndependentTo freq K)
    (joint : ∀η∈inactive,IndependentTo (Fin.snoc freq η) K)
    {ρ : ℝ} (rp : 0<ρ) (mp : 0<M) (fit : M≤K)
    (activeWidth : 8*(d:ℝ)≤K*ρ^2) (budget : 16*inactive.card*taboo.card≤M) :
    ∃B : Finset (ZMod p), p≤2*K^d*B.card ∧ ∀x∈B,
      (∀i,‖stdAddChar (freq i*x)-θ i‖≤ρ) ∧
      (∀η∈inactive,∀τ∈taboo,1/(2*(M:ℝ))<‖stdAddChar (η*x)-target η τ‖) := by
  classical
  let W := fejer freq K θ
  let mass := (p:ℝ)*K^d
  let e (i : Fin d) (x : ZMod p) := ‖stdAddChar (freq i*x)-θ i‖^2 /ρ^2
  let b (η : ZMod p) (τ : κ) (x : ZMod p) := 4*‖probe M (target η τ) (stdAddChar (η*x))‖^2/(M:ℝ)^2
  let cost (x : ZMod p) := (∑i,e i x)+∑η∈inactive,∑τ∈taboo,b η τ x
  let B := univ.filter (fun x => (∀i,‖stdAddChar (freq i*x)-θ i‖≤ρ) ∧
    ∀η∈inactive,∀τ∈taboo,1/(2*(M:ℝ))<‖stdAddChar (η*x)-target η τ‖)
  refine ⟨B,?_,fun x hx=> (mem_filter.mp hx).2⟩
  have kp := mp.trans_le fit
  have kr : (0:ℝ)<K := by exact_mod_cast kp
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have pr : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have w0 (x) : 0≤W x := prod_nonneg (fun _ _ => sq_nonneg _)
  have ms : ∑x,W x=mass := fejer_mass ind θ unit
  have m0 : 0 ≤ mass := by dsimp [mass]; positivity
  have ea (i : Fin d) : (∑x,e i x*W x)=2*mass/(K*ρ^2) := by
    have h := fejer_moment kp ind θ unit i
    change (K:ℝ)*_ = 2*∑x,W x at h
    rw [ms] at h
    simp only [e,div_mul_eq_mul_div,←sum_div]
    field_simp [kr.ne',rp.ne'] at h ⊢
    nlinarith only [h]
  have eb (η) (hη : η∈inactive) (τ) (hτ : τ∈taboo) :
      (∑x,b η τ x*W x)=4*mass/M := by
    have h := inactive_moment freq θ unit (joint η hη) fit (target η τ) (ut η hη τ hτ)
    change (∑x,‖probe M (target η τ) (stdAddChar (η*x))‖^2*W x)=(M:ℝ)*mass at h
    simp only [b,div_mul_eq_mul_div,←sum_div,mul_assoc,←mul_sum,h]
    field_simp
  have weighted : (∑x,cost x *W x)≤ mass/2 := by
    have hsum : (∑x,cost x*W x)= (d:ℝ)*(2*mass/(K*ρ^2))+
        (inactive.card:ℝ)*(taboo.card:ℝ)*(4*mass/M) := by
      simp only [cost,add_mul,sum_add_distrib,sum_mul]
      conv_lhs => lhs; rw [sum_comm]
      conv_lhs => rhs; rw [sum_comm]
      simp_rw [ea]
      have je (η) (hη : η∈inactive) : (∑x,∑τ∈taboo,b η τ x*W x)=
          (taboo.card:ℝ)*(4*mass/M) := by
        rw [sum_comm,sum_congr rfl (fun τ ht => eb η hη τ ht)]; simp
      rw [sum_congr rfl je]
      simp [mul_assoc]
    rw [hsum]
    have bdr : 16*(inactive.card:ℝ)*taboo.card≤M := by exact_mod_cast budget
    have boundA := mul_le_mul_of_nonneg_right activeWidth m0
    have boundB := mul_le_mul_of_nonneg_right bdr m0
    have ha : (d:ℝ)*(2*mass/(K*ρ^2))≤ mass/4 := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [boundA]
    have hb : (inactive.card:ℝ)*taboo.card*(4*mass/M)≤ mass/4 := by
      rw [←mul_div_assoc,div_le_div_iff₀ mr (by norm_num)]; nlinarith only [boundB]
    linarith
  have en (i x) : 0≤e i x := by dsimp [e]; positivity
  have bn (η τ x) : 0≤b η τ x := by dsimp [b]; positivity
  have enter (x : ZMod p) (hb : x∉B) : 1≤ cost x := by
    by_contra! low
    apply hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · intro i
      have all : e i x≤ cost x := (single_le_sum (s:=univ) (fun j _ => en j x) (mem_univ i)).trans
        (le_add_of_nonneg_right (sum_nonneg (fun η _ => sum_nonneg (fun τ _ => bn η τ x))))
      have q := (div_lt_one (sq_pos_of_pos rp)).mp (all.trans_lt low)
      nlinarith [norm_nonneg (stdAddChar (freq i*x)-θ i)]
    · intro η hη τ hτ
      by_contra! small
      have lb := probe_lower M mp (ut η hη τ hτ) (AddChar.norm_apply ..) small
      have all : b η τ x≤ cost x := by
        exact (single_le_sum (fun u _ => bn η u x) hτ).trans ((single_le_sum (fun v _ =>
          sum_nonneg (fun u _ => bn v u x)) hη).trans (le_add_of_nonneg_left (sum_nonneg (fun i _=>en i x))))
      have q := (div_lt_one (sq_pos_of_pos mr)).mp (all.trans_lt low)
      nlinarith [sq_le_sq₀ (show 0≤(M:ℝ)/2 by positivity) (norm_nonneg _ ) |>.mpr lb]
  have upper (x : ZMod p) : W x≤ cost x*W x + (if x∈B then ((K:ℝ)^2)^d else 0) := by
    split_ifs with h
    · have cn : 0≤ cost x := add_nonneg (sum_nonneg (fun i _=>en i x))
        (sum_nonneg (fun η _ => sum_nonneg (fun τ _ => bn η τ x)))
      exact (fejer_upper freq θ unit x).trans (le_add_of_nonneg_left (mul_nonneg cn (w0 x)))
    · simpa using mul_le_mul_of_nonneg_right (enter x h) (w0 x)
  have total := sum_le_sum (s:=univ) (fun x _ => upper x)
  rw [ms,sum_add_distrib] at total
  simp only [sum_ite,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at total
  have final : (p:ℝ)≤2*(K:ℝ)^d*B.card := by
    apply (mul_le_mul_iff_left₀ (pow_pos kr d)).mp
    dsimp only [mass] at total weighted
    rw [←pow_mul,Nat.mul_comm, pow_mul] at total
    nlinarith only [total,weighted]
  exact_mod_cast final

theorem guarded {d K M : ℕ} (freq : Fin d → ZMod p) (θ : Fin d→ℂ)
    (inactive : Finset (ZMod p)) (taboo : Finset ℂ) (unit : ∀i,‖θ i‖=1)
    (ut : ∀τ∈taboo,‖τ‖=1) (ind : IndependentTo freq K)
    (joint : ∀η∈inactive,IndependentTo (Fin.snoc freq η) K)
    {ρ : ℝ} (rp : 0<ρ) (mp : 0<M) (fit : M≤K)
    (activeWidth : 8*(d:ℝ)≤K*ρ^2) (budget : 16*inactive.card*taboo.card≤M) :
    ∃B : Finset (ZMod p), p≤2*K^d*B.card ∧ ∀x∈B,
      (∀i,‖stdAddChar (freq i*x)-θ i‖≤ρ) ∧
      (∀η∈inactive,∀τ∈taboo,1/(2*(M:ℝ))<‖stdAddChar (η*x)-τ‖) := by
  exact guarded_family freq θ inactive taboo (fun _ τ=>τ) unit (fun _ _=>ut) ind joint rp mp fit activeWidth budget

omit [NeZero p] in
private theorem restrict_independent {d n K : ℕ} {f : Fin n→ZMod p} (hi : IndependentTo f K)
    (e : Fin d→Fin n) (inj : Function.Injective e) : IndependentTo (f ∘e) K := by
  intro c bound eq
  let c' (i : Fin n) : ℤ := if h : ∃j,e j=i then c h.choose else 0
  have pull (j : Fin d) : c' (e j)=c j := by
    have hit : ∃b,e b=e j := ⟨j,rfl⟩
    simp only [c',dite_eq_left hit,inj hit.choose_spec]
  have non (i : Fin n) (no : i∉univ.image e) : c' i=0 := by
    have out : ¬∃j,e j=i := fun ⟨j,h⟩ => no (mem_image.mpr ⟨j,mem_univ _,h⟩)
    simp [c',out]
  have bd (i) : (c' i).natAbs≤K := by dsimp [c']; split_ifs <;> simp [bound]
  have eq' : ∑i,(c' i:ZMod p)*f i=0 := by
    rw [←sum_subset (subset_univ (univ.image e)) (fun i _ no => by rw [non i no]; simp)]
    rw [sum_image (fun _ _ _ _ last => inj last)]
    simpa only [pull,Function.comp_apply] using eq
  intro j
  simpa only [pull] using hi c' bd eq' (e j)

omit [NeZero p] in
/-- Any proper subsystem of a prime-order orbit inherits bounded independence,
including one inactive site adjoining the chosen active frequencies. -/
theorem prime_independent {h d K : ℕ} [Fact p.Prime] (hh : h.Prime) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (site : Fin d→ZMod h) (distinct : Function.Injective site)
    (proper : d<h) (large : ((h-1)*K)^(h-1)<p) :
    IndependentTo (fun i=>g^(site i).val) K := by
  classical
  let _ : NeZero h := ⟨hh.ne_zero⟩
  have small : (univ.image site).card<h := (by simpa using (card_image_le (s:=univ) (f:=site)) :
    (univ.image site).card≤d).trans_lt proper
  obtain ⟨unused,_,omitted⟩ := exists_mem_notMem_of_card_lt_card (s:=univ.image site)
    (t:=(univ : Finset (ZMod h))) (by simpa using small)
  let shift : ZMod h := ((h-1:ℕ):ZMod h)-unused
  have short (i) : (site i+shift).val<h-1 := by
    have lt := val_lt (site i+shift)
    have hp := hh.pos
    by_contra! big
    have eq : (site i+shift).val=h-1 := by omega
    have last : site i+shift=((h-1:ℕ):ZMod h) := by rw [←eq,natCast_zmod_val]
    have same : site i=unused := by dsimp only [shift] at last; linear_combination last
    exact omitted (mem_image.mpr ⟨i,mem_univ _,same⟩)
  let e (i : Fin d) : Fin (h-1) := ⟨(site i+shift).val,short i⟩
  have ei : Function.Injective e := by
    intro i j same
    exact distinct (add_right_cancel (ZMod.val_injective h (congrArg Fin.val same)))
  have base : IndependentTo (fun i : Fin (h-1) => g^i.val) K := by
    apply Erdos142OrbitIndependence.bounded_independent hh.pos hg (le_of_eq (Nat.totient_prime hh).symm)
    rwa [Nat.totient_prime hh]
  have align (i) : g^(e i).val=g^(site i).val*g^shift.val := by
    dsimp only [e]
    rw [val_add,←pow_add]
    simpa only [←hg.eq_orderOf] using pow_mod_orderOf g ((site i).val+shift.val)
  intro c bound eq
  apply restrict_independent base e ei c bound
  simp only [Function.comp_apply,align,←mul_assoc,←sum_mul,eq,zero_mul]

/-- Prime-order version indexed by the original orbit labels. The bandwidth
only enters the density bound through the number of active labels. -/
theorem prime_guarded_family {κ : Type*} {h K M : ℕ} [Fact p.Prime] (hh : h.Prime) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (sites : Finset (ZMod h)) (θ : sites→ℂ)
    (taboo : Finset κ) (target : ZMod p→κ→ℂ) (unit : ∀i,‖θ i‖=1) (ut : ∀η,∀τ∈taboo,‖target η τ‖=1)
    (room : sites.card+1<h) (large : ((h-1)*K)^(h-1)<p)
    {ρ : ℝ} (rp : 0<ρ) (mp : 0<M) (fit : M≤K)
    (activeWidth : 8*(sites.card:ℝ)≤K*ρ^2) (budget : 16*h*taboo.card≤M) :
    ∃B : Finset (ZMod p), p≤2*K^sites.card*B.card ∧ ∀x∈B,
      (∀i : sites,‖stdAddChar (g^i.val.val*x)-θ i‖≤ρ) ∧
      (∀i : ZMod h,i∉sites→∀τ∈taboo,1/(2*(M:ℝ))<‖stdAddChar (g^i.val*x)-target (g^i.val) τ‖) := by
  classical
  let _ : NeZero h := ⟨hh.ne_zero⟩
  let e : sites≃Fin sites.card := (Fintype.equivFin _).trans (finCongr (by simp))
  let slot (i : Fin sites.card) := (e.symm i).val
  let freq (i : Fin sites.card) : ZMod p := g^(slot i).val
  let I := (univ\sites).image (fun i : ZMod h=>g^i.val)
  have slots : Function.Injective slot := Subtype.val_injective.comp e.symm.injective
  have indep : IndependentTo freq K := prime_independent hh hg slot slots (by omega) large
  have joint (η) (hi : η∈I) : IndependentTo (Fin.snoc freq η) K := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have out : v∉Set.range slot := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp hv).2 (e.symm j).property
    let extra : Fin (sites.card+1)→ZMod h := Fin.snoc slot v
    have ei : Function.Injective extra := Fin.snoc_injective_of_injective slots out
    have ind := prime_independent hh hg extra ei room large
    convert ind using 1
    funext j
    induction j using Fin.lastCases <;> simp [extra,freq]
  have ic : I.card≤h := card_image_le.trans ((card_le_card (sdiff_subset (s:=(univ : Finset (ZMod h))) (t:=sites))).trans_eq (by simp))
  obtain ⟨B,big,keep⟩ := guarded_family freq (θ∘e.symm) I taboo target (fun i=>unit _) (fun η _=>ut η) indep joint rp mp fit activeWidth
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ic)).trans budget)
  refine ⟨B,big,fun x hx => ⟨?_,?_⟩⟩
  · intro i
    simpa [freq,slot] using (keep x hx).1 (e i)
  · intro i hi τ hτ
    exact (keep x hx).2 _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)) τ hτ

theorem prime_guarded {h K M : ℕ} [Fact p.Prime] (hh : h.Prime) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (sites : Finset (ZMod h)) (θ : sites→ℂ)
    (taboo : Finset ℂ) (unit : ∀i,‖θ i‖=1) (ut : ∀τ∈taboo,‖τ‖=1)
    (room : sites.card+1<h) (large : ((h-1)*K)^(h-1)<p)
    {ρ : ℝ} (rp : 0<ρ) (mp : 0<M) (fit : M≤K)
    (activeWidth : 8*(sites.card:ℝ)≤K*ρ^2) (budget : 16*h*taboo.card≤M) :
    ∃B : Finset (ZMod p), p≤2*K^sites.card*B.card ∧ ∀x∈B,
      (∀i : sites,‖stdAddChar (g^i.val.val*x)-θ i‖≤ρ) ∧
      (∀i : ZMod h,i∉sites→∀τ∈taboo,1/(2*(M:ℝ))<‖stdAddChar (g^i.val*x)-τ‖) := by
  exact prime_guarded_family hh hg sites θ taboo (fun _ τ=>τ) unit (fun _=>ut) room large rp mp fit activeWidth budget

end Erdos142OrbitGuard
