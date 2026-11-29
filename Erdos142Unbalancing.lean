import Erdos142FourierPairs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Unbalancing a weighted even moment

The nonnegative Fourier hypothesis makes every signed weighted moment
nonnegative. A single binomial coefficient then gives an explicit form of
Bloom and Sisask's Lemma 7, with output exponent at most 17p/ε.
-/

noncomputable section
namespace Erdos142Unbalancing
open Finset ZMod Erdos142FourierPairs
open scoped ComplexConjugate

/-- Weighted signed moments, with counting measure on the finite type. -/
def moment {X : Type*} [Fintype X] (ν f : X → ℝ) (p : ℕ) : ℝ := ∑ x, ν x * f x ^ p

private theorem block_choose (m j p : ℕ) : (m.choose j)^p ≤ (m*p).choose (j*p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right _ ih).trans
    exact single_le_sum (f:=fun ij : ℕ × ℕ => (m*p).choose ij.1*m.choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (j*p,j) ∈ antidiagonal (j*p+j) by simp)

private theorem scale_choose {m n : ℕ} {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1)
    (hn : n≤ε*(m:ℝ)) (j : ℕ) (hj : j≤n) :
    (n.choose j : ℝ) ≤ (m.choose j : ℝ)*ε^j := by
  have hnm : n≤ m := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact hn.trans (by simpa using mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg (α:=ℝ) m))
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j≤n := by omega
    have hjm : j≤ m := hjn.trans hnm
    have h1 := ih hjn
    have h2 : (n:ℝ)-j ≤ ε*((m:ℝ)-j) := by
      nlinarith only [hn,mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg (α:=ℝ) j)]
    have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr (by exact_mod_cast hjn) : 0≤(n:ℝ)-j)
      (by positivity : 0≤(m.choose j:ℝ)*ε^j)
    have C (l : ℕ) (hl : j≤l) : ((l.choose (j+1):ℕ):ℝ)*((j:ℝ)+1) =
        (l.choose j:ℝ)*((l:ℝ)-j) := by
      exact_mod_cast (Nat.choose_succ_right_eq l j)
    apply (mul_le_mul_iff_left₀ (by positivity : 0<(j:ℝ)+1)).mp
    rw [C n hjn,pow_succ]
    nlinarith only [h3,congrArg (fun v : ℝ => v*ε^j*ε) (C m hjm)]

/-- A single term of the expected binomial expansion. -/
private theorem expansion {X : Type*} [Fintype X] (ν f : X → ℝ)
    (hpos : ∀ j, 0≤ moment ν f j) (m j : ℕ) (hj : j≤ m) :
    (m.choose j:ℝ)*moment ν f j ≤ moment ν (fun x => 1+f x) m := by
  have id : moment ν (fun x => 1+f x) m =
      ∑ i ∈ range (m+1), (m.choose i:ℝ)*moment ν f i := by
    unfold moment
    simp_rw [add_comm (1:ℝ),add_pow,mul_sum,one_pow,mul_one]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro x hx
    ring
  rw [id]
  exact single_le_sum (fun i _ => mul_nonneg (by positivity) (hpos i)) (mem_range.mpr (by omega))

private theorem coeff_bound {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    let m := ⌈16/ε⌉₊
    (1+ε/2)^m ≤ (m.choose 8:ℝ)*ε^8 := by
  let m := ⌈16/ε⌉₊
  have h₁ : 16 ≤ ε*(m:ℝ) := by
    have := (div_le_iff₀ hε).mp (Nat.le_ceil (16/ε))
    linarith
  have h₂ : ε*(m:ℝ) ≤ 17 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0≤16/ε)) hε
    rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at h
    dsimp [m]
    linarith
  have hb := scale_choose (n:=16) hε hε1 (by exact_mod_cast h₁ : (16:ℝ) ≤ ε*m) 8 (by decide)
  change (1+ε/2)^m ≤ _
  apply le_trans _ hb
  have ex : (1+ε/2)^m ≤ Real.exp 9 := by
    calc
      (1+ε/2)^m ≤ (Real.exp (ε/2))^m :=
        pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (ε/2)]) _
      _ = Real.exp ((m:ℝ)*(ε/2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 9 := Real.exp_le_exp.mpr (by nlinarith)
  apply ex.trans
  have h9 : Real.exp 9 = (Real.exp 1)^9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤11/4)) 9).trans
  norm_num [Nat.choose]

/-- A signed-moment criterion applicable to any finite weighted probability space. -/
theorem of_moments {X : Type*} [Fintype X] (ν f : X → ℝ)
    (hw : ∀x,0≤ν x) (ht : ∑x,ν x=1) (hpos : ∀j,0≤ moment ν f j)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) (p : ℕ) (hlarge : ε^p ≤ moment ν f p) :
    (1+ε/2)^(⌈16/ε⌉₊*p) ≤ moment ν (fun x => 1+f x) (⌈16/ε⌉₊*p) := by
  let m := ⌈16/ε⌉₊
  have hmp : 8≤ m := by
    have hm := Nat.le_ceil (16/ε)
    have hb : (8:ℝ)≤16/ε := (le_div_iff₀ hε).mpr (by linarith)
    exact_mod_cast hb.trans hm
  have hm := Real.pow_arith_mean_le_arith_mean_pow_of_even (univ : Finset X)
    ν (fun x => f x ^ p) (fun x _ => hw x) ht (by decide : Even 8)
  have hh : (ε^(8*p)) ≤ moment ν f (8*p) := by
    have hlarge' := pow_le_pow_left₀ (by positivity : 0≤ε^p) hlarge 8
    simp only [moment] at hlarge' ⊢
    simpa only [←pow_mul, Nat.mul_comm p 8] using hlarge'.trans hm
  have hb := pow_le_pow_left₀ (by positivity : 0≤(1+ε/2)^m) (coeff_bound hε hε1) p
  calc
    (1+ε/2)^(m*p) = ((1+ε/2)^m)^p := pow_mul _ _ _
    _ ≤ ((m.choose 8:ℝ)*ε^8)^p := hb
    _ = ((m.choose 8:ℝ)^p)*ε^(8*p) := by rw [mul_pow,pow_mul]
    _ ≤ ((m*p).choose (8*p):ℝ)*moment ν f (8*p) := by
      apply mul_le_mul _ hh (by positivity) (by positivity)
      exact_mod_cast block_choose m 8 p
    _ ≤ _ := expansion ν f hpos _ _ (Nat.mul_le_mul_right _ hmp)

/-- Every Fourier coefficient is real and nonnegative. -/
def Spectral {q : ℕ} [NeZero q] (f : ZMod q → ℝ) : Prop :=
  ∀ k, ∃ a : ℝ, 0≤a ∧ dft (fun x => (f x : ℂ)) k = a

variable {q : ℕ} [NeZero q]

theorem dft_product (f g : ZMod q → ℂ) :
    conv (dft f) (dft g) = fun k => (q:ℂ)*dft (fun x => f x*g x) k := by
  apply (dft (N:=q)).injective
  funext k
  rw [dft_conv]
  simp only [dft_dft, dft_const_mul, smul_eq_mul]
  ring

theorem spectral_mul {f g : ZMod q → ℝ} (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun x => f x*g x) := by
  choose a ha ea using hf
  choose b hb eb using hg
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  intro k
  refine ⟨(∑ i, a i*b (k-i))/(q:ℝ),div_nonneg (sum_nonneg (fun i _ => mul_nonneg (ha i) (hb _))) (Nat.cast_nonneg _),?_⟩
  have h := congrFun (dft_product (fun x => (f x:ℂ)) (fun x => (g x:ℂ))) k
  simp only [conv,ea,eb] at h
  push_cast
  rw [eq_div_iff hq]
  simpa only [Complex.ofReal_mul,
    mul_comm (q:ℂ)] using h.symm

theorem moments_nonneg {ν f : ZMod q → ℝ} (hν : Spectral ν) (hf : Spectral f) :
    ∀j,0≤ moment ν f j := by
  have hm (j : ℕ) : Spectral (fun x => ν x*f x^j) := by
    induction j with
    | zero => simpa using hν
    | succ j ih =>
      simpa only [pow_succ,mul_assoc] using spectral_mul ih hf
  intro j
  obtain ⟨a,ha,he⟩ := hm j 0
  rw [dft_apply_zero] at he
  have h : moment ν f j = a := by exact_mod_cast he
  rw [h]
  exact ha

/-- Unbalance an even moment at a prescribed finite exponent. -/
theorem unbalance {ν f : ZMod q → ℝ} (hν : Spectral ν) (hf : Spectral f)
    (hw : ∀x,0≤ν x) (ht : ∑x,ν x=1) {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1)
    {p : ℕ} (hp : Even p) (hlarge : ε^p ≤ ∑x,ν x*|f x|^p) :
    (1+ε/2)^(⌈16/ε⌉₊*p) ≤ ∑x,ν x*|1+f x|^(⌈16/ε⌉₊*p) := by
  have he := of_moments ν f hw ht (moments_nonneg hν hf) hε hε1 p
    (by simpa [moment,hp.pow_abs] using hlarge)
  have hev := hp.mul_left ⌈16/ε⌉₊
  simpa [moment,hev.pow_abs] using he


/-- Unnormalized difference correlation on the cyclic group. -/
def corr (f g : ZMod q → ℝ) (t : ZMod q) : ℝ := ∑ y, f y*g (y-t)

theorem dft_autocorr (f : ZMod q → ℝ) (k : ZMod q) :
    dft (fun x => ((corr f f x):ℂ)) k = (‖dft (fun x => (f x:ℂ)) k‖^2:ℝ) := by
  let F : ZMod q → ℂ := fun x => f x
  have hadj (k : ZMod q) : dft (fun x => F (-x)) k = conj (dft F k) := by
    simp only [dft_apply,smul_eq_mul,map_sum,map_mul]
    apply Fintype.sum_equiv (Equiv.neg _) _ _
    intro x
    simp only [Equiv.neg_apply, neg_mul, neg_neg, F, Complex.conj_ofReal]
    rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  have hcorr : (fun x => ((corr f f x):ℂ)) = conv F (fun x => F (-x)) := by
    funext x
    simp [corr,conv,F]
  rw [hcorr,dft_conv,hadj,Complex.mul_conj',Complex.ofReal_pow]

theorem spectral_autocorr (f : ZMod q → ℝ) : Spectral (corr f f) :=
  fun k => ⟨_,sq_nonneg _, dft_autocorr f k⟩

theorem spectral_scale {f : ZMod q → ℝ} (hf : Spectral f) {a : ℝ} (ha : 0≤a) :
    Spectral (fun x => a*f x) := by
  intro k
  obtain ⟨v,hv,he⟩ := hf k
  refine ⟨a*v,mul_nonneg ha hv,?_⟩
  simp only [Complex.ofReal_mul,dft_const_mul,he]

/-- A bounded pointwise error on the support of a probability measure shifts
a lower moment bound by the same amount. -/
theorem perturb {X : Type*} [Fintype X] {ν F v : X → ℝ} {t δ : ℝ} (ht : 0<t)
    (hδ : 0≤δ) (hw : ∀x,0≤ν x) (hsum : ∑x,ν x = 1)
    (hF : ∀x,0≤F x) (herr : ∀x,0<ν x → |v x|≤F x+δ) (n : ℕ)
    (hh : (t+δ)^n≤∑x,ν x*|v x|^n) :
    t^n ≤ moment ν F n := by
  let a := t/(t+δ)
  let b := δ/(t+δ)
  have hd : 0<t+δ := by linarith
  have ha : 0<a := div_pos ht hd
  have hb : 0≤b := div_nonneg hδ hd.le
  have hab : a+b=1 := by dsimp [a,b]; rw [←add_div,div_self hd.ne']
  have point (x : X) : ν x * (|v x|/(t+δ))^n ≤ ν x * (a*(F x/t)^n+b) := by
    by_cases hx : ν x=0
    · simp [hx]
    apply mul_le_mul_of_nonneg_left _ (hw _)
    have h : |v x|/(t+δ) ≤ a*(F x/t)+b*1 := by
      dsimp [a,b]
      rw [show t/(t+δ)*(F x/t) = F x/(t+δ) by field_simp]
      rw [mul_one,← add_div]
      exact div_le_div_of_nonneg_right (herr x (lt_of_le_of_ne (hw _) (Ne.symm hx))) hd.le
    apply (pow_le_pow_left₀ (by positivity) h _).trans
    have hc := (convexOn_pow n).2 (show F x/t ∈ Set.Ici 0 from div_nonneg (hF x) ht.le)
      (show (1:ℝ) ∈ Set.Ici 0 by simp) ha.le hb hab
    simpa only [smul_eq_mul,one_pow,mul_one] using hc
  have hs : 1 ≤ a*(moment ν F n/t^n)+b := by
    have hdiv := (one_le_div (pow_pos hd n)).mpr hh
    calc
      (1:ℝ) ≤ (∑ x, ν x*|v x|^n)/(t+δ)^n := hdiv
      _ = ∑ x, ν x*(|v x|/(t+δ))^n := by simp only [div_pow,sum_div,mul_div_assoc]
      _ ≤ ∑ x, ν x*(a*(F x/t)^n+b) := sum_le_sum (fun x _ => point x)
      _ = a*(moment ν F n/t^n)+b := by
        simp only [mul_add,sum_add_distrib,div_pow,moment,←sum_mul,hsum,one_mul]
        rw [sum_div,mul_sum]
        congr 1
        apply sum_congr rfl
        intro x _
        ring
  apply (one_le_div (pow_pos ht n)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [hs,hab]

/-- The localized form: the offset may differ from one by ε/4 on the support. -/
theorem localized {ν f F : ZMod q → ℝ} (hν : Spectral ν) (hf : Spectral f)
    (hw : ∀x,0≤ν x) (ht : ∑x,ν x=1) {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1)
    {p : ℕ} (hp : Even p) (hlarge : ε^p ≤ ∑x,ν x*|f x|^p)
    (hF : ∀x,0≤F x) (herr : ∀x,0<ν x → |(1+f x)-F x|≤ε/4) :
    (1+ε/4)^(⌈16/ε⌉₊*p) ≤ moment ν F (⌈16/ε⌉₊*p) := by
  apply perturb (v:=fun x => 1+f x) (δ:=ε/4) (by linarith) (by linarith) hw ht hF
  · intro x hx
    have h := abs_add_le ((1+f x)-F x) (F x)
    rw [sub_add_cancel,abs_of_nonneg (hF x)] at h
    linarith only [h,herr x hx]
  · rw [show 1+ε/4+ε/4 = 1+ε/2 by ring]
    exact unbalance hν hf hw ht hε hε1 hp hlarge

end Erdos142Unbalancing
