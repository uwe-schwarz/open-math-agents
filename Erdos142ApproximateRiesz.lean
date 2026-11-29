import Erdos142OrbitSpectrum

/-! A Riesz product estimate for a family of unit complex phases whose
nontrivial signed products have small complete means. -/
noncomputable section
namespace Erdos142ApproximateRiesz
open Finset Real
open scoped Classical ComplexConjugate

variable {G : Type*} [Fintype G] [Nonempty G] {n : ℕ}

def signPhase (j : Fin 3) (z : ℂ) : ℂ := if j=0 then 1 else if j=1 then z else conj z
private def amp (d : ℂ) (j : Fin 3) : ℂ :=
  if j=0 then ((1+‖d‖^2:ℝ):ℂ) else if j=1 then d/2 else conj d/2

def joint (φ : Fin n→G→ℂ) (w : Fin n→Fin 3) (x : G) :=
  ∏i,signPhase (w i) (φ i x)

def mean (z : G→ℂ) : ℂ := (∑x,z x)/(Fintype.card G:ℂ)

private theorem factor (d z : ℂ) :
    (∑j:Fin 3,amp d j*signPhase j z) = ((1+‖d‖^2+(d*z).re:ℝ):ℂ) := by
  rw [Fin.sum_univ_three]
  change ((1+‖d‖^2:ℝ):ℂ)*1+d/2*z+conj d/2*conj z=_
  simp only [mul_one,Complex.ofReal_add,Complex.re_eq_add_conj,map_mul]
  ring

private lemma lead_norm (d : ℂ) : ‖amp d 0‖=1+‖d‖^2 := by
  change ‖((1+‖d‖^2:ℝ):ℂ)‖=_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem weight (d : ℂ) (bd : ‖d‖≤1/2) : (∑j:Fin 3,‖amp d j‖)≤2 := by
  rw [Fin.sum_univ_three,lead_norm]
  change 1+‖d‖^2+‖d/2‖+‖conj d/2‖≤2
  simp only [norm_div,Complex.norm_conj,Complex.norm_ofNat]
  nlinarith [norm_nonneg d,mul_self_le_mul_self (norm_nonneg d) bd]

/-- The expected tilted product is at most the trivial monomial plus
the full coefficient mass times the error in a signed phase product. -/
theorem product_mean (φ : Fin n→G→ℂ) (d : ℂ) (bd : ‖d‖≤1/2) {δ : ℝ} (dp : 0≤δ)
    (small : ∀w:Fin n→Fin 3, w≠0 → ‖mean (joint φ w)‖≤δ) :
    (∑x:G,∏i:Fin n,(1+‖d‖^2+(d*φ i x).re))/(Fintype.card G:ℝ)
      ≤ (1+‖d‖^2)^n+δ*(2:ℝ)^n := by
  let W (w : Fin n→Fin 3) := ∏i,amp d (w i)
  let F (x : G) : ℝ := ∏i:Fin n,(1+‖d‖^2+(d*φ i x).re)
  have rep (x : G) : (F x:ℂ)=∑w,W w*joint φ w x := by
    dsimp only [F,W,joint]
    rw [Complex.ofReal_prod]
    simp_rw [←factor,Fintype.prod_sum,prod_mul_distrib]
  have combine : ((∑x:G,F x:ℝ)/(Fintype.card G:ℝ):ℂ)=∑w,W w*mean (joint φ w) := by
    push_cast
    simp_rw [rep]
    rw [sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro w _
    rw [←mul_sum,mean]
    ring
  have weighted : (∑w,‖W w‖)≤(2:ℝ)^n := by
    simp only [W,norm_prod]
    rw [←Fintype.prod_sum (fun (_ : Fin n) (j : Fin 3) => ‖amp d j‖)]
    simpa using pow_le_pow_left₀ (sum_nonneg (fun j _ => norm_nonneg (amp d j))) (weight d bd) n
  have zero : ‖W 0‖=(1+‖d‖^2)^n := by
    rw [show W 0=(amp d 0)^n by simp [W],norm_pow,lead_norm]
  have zeromean : mean (joint φ 0)=1 := by
    simp [mean,joint,signPhase,Fintype.card_ne_zero]
  have item (w : Fin n→Fin 3) : ‖W w*mean (joint φ w)‖≤‖W w‖*δ+(if w=0 then ‖W w‖ else 0) := by
    rw [norm_mul]
    by_cases eq : w=0
    · rw [eq,zeromean,norm_one,ite_eq_left rfl,mul_one]
      linarith [mul_nonneg (norm_nonneg (W 0)) dp]
    · rw [ite_eq_right eq,add_zero]
      exact mul_le_mul_of_nonneg_left (small w eq) (norm_nonneg _)
  have tri := norm_sum_le (univ : Finset (Fin n→Fin 3)) (fun w => W w*mean (joint φ w))
  have all := sum_le_sum (s:=univ) (fun w _ => item w)
  rw [sum_add_distrib,←sum_mul] at all
  simp only [sum_ite_eq',mem_univ,ite_true,zero] at all
  have z := mul_le_mul_of_nonneg_right weighted dp
  have lower : (∑x,F x)/(Fintype.card G:ℝ)≤‖∑w,W w*mean (joint φ w)‖ := by
    rw [←combine]
    rw [←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  change (∑x,F x)/_≤_
  linarith only [lower,tri,all,z]

/-- A simultaneous mean b on A costs n times its squared magnitude when
all nontrivial signed products have complete mean at most 2^{-n}. -/
theorem flat (φ : Fin n→G→ℂ) (unit : ∀i x,‖φ i x‖=1)
    (A : Finset G) (ha : A.Nonempty) (b : ℂ) (bn : ‖b‖≤1)
    (common : ∀i,(∑x∈A,φ i x)=b*A.card)
    (small : ∀w:Fin n→Fin 3, w≠0 → ‖mean (joint φ w)‖≤1/(2:ℝ)^n) :
    (n:ℝ)*‖b‖^2≤4*log (2*(Fintype.card G:ℝ)/A.card) := by
  let d := conj b/2
  have dn : ‖d‖=‖b‖/2 := by simp [d]
  have db : ‖d‖≤1/2 := by rw [dn]; linarith
  have gp : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
  let X (x : G) := ∑i:Fin n,(d*φ i x).re
  let q := (n:ℝ)*‖b‖^2/4
  have ave : ∑x∈A,X x=A.card*(2*q) := by
    dsimp only [X]
    rw [sum_comm]
    have one (i : Fin n) : ∑x∈A,(d*φ i x).re = (A.card:ℝ)*‖b‖^2/2 := by
      rw [←Complex.re_sum,←mul_sum,common]
      dsimp only [d]
      rw [show conj b/2*(b*A.card)=(conj b*b)*((A.card:ℂ)/2) by ring,Complex.conj_mul']
      rw [←Complex.ofReal_pow,←Complex.ofReal_natCast,←Complex.ofReal_ofNat,←Complex.ofReal_div,
        ←Complex.ofReal_mul,Complex.ofReal_re]
      ring
    simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q]
    ring
  have each (i : Fin n) (x : G) : exp ((d*φ i x).re)≤1+‖d‖^2+(d*φ i x).re := by
    have z : |(d*φ i x).re|≤‖d‖ := by
      simpa [norm_mul,unit] using Complex.abs_re_le_norm (d*φ i x)
    have error := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le (z.trans (by linarith : ‖d‖≤1)))
    have sq := mul_self_le_mul_self (abs_nonneg _) z
    rw [←pow_two,sq_abs] at sq
    nlinarith
  have dom (x : G) : exp (X x)≤∏i:Fin n,(1+‖d‖^2+(d*φ i x).re) := by
    dsimp only [X]
    rw [exp_sum]
    exact prod_le_prod₀ (fun i _ => (exp_pos _).le) (fun i _ => each i x)
  have bound := product_mean φ d db (by positivity) small
  rw [one_div_mul_cancel (by positivity : (2:ℝ)^n≠0)] at bound
  have pow : (1+‖d‖^2)^n≤exp q := by
    have a := pow_le_pow_left₀ (by positivity : 0≤1+‖d‖^2) (by simpa [add_comm] using add_one_le_exp (‖d‖^2)) n
    rw [←Real.exp_nat_mul,dn] at a
    rw [dn]
    apply a.trans_eq
    congr 1
    dsimp only [q]
    ring
  have moment : (∑x,exp (X x))≤(Fintype.card G:ℝ)*(2*exp q) := by
    have u := (div_le_iff₀ gp).mp bound
    have qn : 0≤q := by dsimp only [q]; positivity
    have e := Real.one_le_exp qn
    have s := sum_le_sum (s:=univ) (fun x _ => dom x)
    nlinarith only [s,u,mul_le_mul_of_nonneg_left pow gp.le,mul_le_mul_of_nonneg_left e gp.le]
  have tangent (x : G) : exp (2*q)*(1+(X x-2*q))≤exp (X x) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (X x-2*q)) (exp_pos (2*q)).le
    rw [←exp_add,add_sub_cancel] at t
    simpa [add_comm] using t
  have t := sum_le_sum (s:=A) (fun x _ => tangent x)
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,ave] at t
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_self,add_zero] at t
  have sub := sum_le_sum_of_subset_of_nonneg (A.subset_univ) (fun x _ _ => (exp_pos (X x)).le)
  have cmp := t.trans (sub.trans moment)
  rw [two_mul,exp_add] at cmp
  have mid : exp q≤2*(Fintype.card G:ℝ)/A.card := (le_div_iff₀ ap).mpr
    ((mul_le_mul_iff_left₀ (exp_pos q)).mp (by simpa [mul_assoc,mul_comm,mul_left_comm] using cmp))
  have l := log_le_log (exp_pos q) mid
  rw [log_exp] at l
  dsimp [q] at l
  linarith

end Erdos142ApproximateRiesz
