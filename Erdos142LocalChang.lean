import Erdos142BohrStep

/-! A finite local Chang estimate by averaging a Riesz product along short
arithmetic progressions. The Fourier convention is Mathlib's negative DFT. -/

noncomputable section
namespace Erdos142LocalChang
open Finset Real ZMod Erdos142BohrGeometry Erdos142BohrSpectral
open scoped ComplexConjugate
variable {P : ℕ} [NeZero P]

def phase (k x : ZMod P) : ℂ := stdAddChar (-(k*x))

@[simp] theorem phase_norm (k x : ZMod P) : ‖phase k x‖=1 := by
  simp [phase,stdAddChar_apply]

theorem phase_add (k x z : ZMod P) : phase k (x+z)=phase k x*phase k z := by
  simp [phase,mul_add,AddChar.map_add_eq_mul,mul_comm]

theorem phase_nsmul (k x : ZMod P) (j : ℕ) : phase k (j • x)=(phase k x)^j := by
  induction j with
  | zero => simp [phase]
  | succ j ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem phase_bound {Γ : Finset (ZMod P)} {k z : ZMod P} {r : ℝ}
    (hk : k∈Γ) (hz : z∈bohr Γ r) : ‖phase k z-1‖≤2*π*r := by
  simpa [phase,mul_neg] using character_bound hk (neg_mem.mpr hz)

theorem nsmul_mem {Γ : Finset (ZMod P)} {z : ZMod P} {r : ℝ}
    (hz : z∈bohr Γ r) (j : ℕ) : j • z∈bohr Γ (j*r) := by
  induction j with
  | zero => simp [coord]
  | succ j ih =>
    simpa only [succ_nsmul,Nat.cast_succ,add_mul,one_mul] using add_mem ih hz

/-- A short geometric sum kills any character separated from one on its step. -/
theorem sum_powers {w : ℂ} (hw : ‖w‖=1) {ν : ℝ} (hν : 0<ν) (hbad : ν≤‖w-1‖) (m : ℕ) :
    ‖∑ j∈range m, w^j‖≤2/ν := by
  have e := congrArg norm (geom_sum_mul w m)
  rw [norm_mul] at e
  have b : ‖w^m-1‖≤2 := by simpa [hw,one_add_one_eq_two] using norm_sub_le (w^m) (1:ℂ)
  apply (le_div_iff₀ hν).mpr
  exact (mul_le_mul_of_nonneg_left hbad (norm_nonneg _)).trans (e.le.trans b)

/-- A single positive factor of the Riesz product. -/
def weight (k : ZMod P) (c : ℂ) (x : ZMod P) : ℝ := 1+(c*phase k x).re/4

theorem re_bounds (k x : ZMod P) {c : ℂ} (hc : ‖c‖=1) :
    -1≤(c*phase k x).re ∧ (c*phase k x).re≤1 := by
  simpa only [norm_mul,hc,phase_norm,mul_one] using abs_le.mp (Complex.abs_re_le_norm (c*phase k x))

theorem weight_lower (k x : ZMod P) {c : ℂ} (hc : ‖c‖=1) : 3/4 ≤ weight k c x := by
  unfold weight
  linarith [(re_bounds k x hc).1]

private theorem log_lower {y : ℝ} (hy : -1/4≤y) (hy' : y≤1/4) :
    y-1/12 ≤ log (1+y) := by
  have h1 : 0<1+y := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at hh
  have hu : (1+y)⁻¹ ≤ 1-(y-1/12) := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith [mul_nonneg (by linarith : 0≤1/4-y) (by linarith : 0≤1/4+y)]
  linarith

private theorem factor_lipschitz {c : ℂ} (hc : ‖c‖=1) (k x z : ZMod P) :
    weight k c (x+z) ≤ exp (‖phase k z-1‖)*(weight k c x) := by
  have lo := weight_lower k x hc
  have h : (c*phase k (x+z)).re - (c*phase k x).re ≤ ‖phase k z-1‖ := by
    have eq : c*phase k (x+z)-c*phase k x = c*phase k x*(phase k z-1) := by
      rw [phase_add]; ring
    simpa only [←Complex.sub_re,eq,norm_mul,hc,phase_norm,one_mul] using
      (Complex.re_le_norm (c*phase k (x+z)-c*phase k x))
  have a := Real.add_one_le_exp ‖phase k z-1‖
  have h' := mul_le_mul_of_nonneg_right a (show 0≤weight k c x by linarith)
  have b := mul_nonneg (norm_nonneg (phase k z-1)) (show 0≤weight k c x-1/4 by linarith)
  unfold weight at h' b ⊢
  linarith

private theorem factor_mean_bad {c : ℂ} (hc : ‖c‖=1) (k x z : ZMod P) {m : ℕ} {ν : ℝ}
    (hν : 0<ν) (hbad : ν≤‖phase k z-1‖) (hm : 64/ν≤(m:ℝ)) :
    (∑ j∈range m, weight k c (x+j • z)) ≤ (m:ℝ)*(1+1/128) := by
  have h := sum_powers (phase_norm k z) hν hbad m
  have e : (∑ j∈range m, (c*phase k (x+j • z)).re) =
      (c*phase k x*(∑ j∈range m,(phase k z)^j)).re := by
    simp only [phase_add,phase_nsmul,mul_sum,Complex.re_sum,mul_assoc]
  have b := Complex.re_le_norm (c*phase k x*(∑ j∈range m,(phase k z)^j))
  rw [norm_mul,norm_mul,hc,phase_norm,one_mul,one_mul] at b
  have q : 2/ν≤(m:ℝ)/32 := calc
    _ = (64/ν)/32 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hm (by norm_num)
  simp only [weight,sum_add_distrib,←sum_div,e,sum_const,card_range]
  rw [nsmul_eq_mul,mul_one]
  linarith

private theorem orient {X : Finset (ZMod P)} (hne : X.Nonempty) {k : ZMod P}
    (h : 1/2≤‖mean X k‖) : ∃ c : ℂ, ‖c‖=1 ∧
    (X.card:ℝ)/24 ≤ ∑ x∈X, log (weight k c x) := by
  classical
  let w := ∑ x∈X,phase k x
  have sz : (0:ℝ)<X.card := by exact_mod_cast hne.card_pos
  have he : mean X k = (X.card:ℂ)⁻¹*w := by
    simp only [mean,dft_apply,Erdos142FourierPairs.indicator,smul_eq_mul,mul_ite,mul_one,
      mul_zero,←sum_filter,w,phase,mul_comm k]
    simp
  rw [he,norm_mul,norm_inv,Complex.norm_natCast,←div_eq_inv_mul] at h
  have hw := (le_div_iff₀ sz).mp h
  have pos : 0<‖w‖ := by linarith
  let c := conj w/(‖w‖:ℂ)
  have hc : ‖c‖=1 := by simp [c,pos.ne']
  have eq : c*w=(‖w‖:ℂ) := by
    rw [show c*w=(w*conj w)/(‖w‖:ℂ) by dsimp [c]; ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne')]
  have e : ∑ x∈X,(c*phase k x).re=‖w‖ := by
    rw [←Complex.re_sum,←mul_sum]; change (c*w).re=‖w‖; rw [eq,Complex.ofReal_re]
  refine ⟨c,hc,?_⟩
  have l := sum_le_sum (s:=X) (fun x _ => log_lower
    (show -1/4≤(c*phase k x).re/4 by linarith [(re_bounds k x hc).1])
    (show (c*phase k x).re/4≤1/4 by linarith [(re_bounds k x hc).2]))
  simp only [sum_sub_distrib,←sum_div,e,sum_const,nsmul_eq_mul] at l
  change _ ≤ ∑ x∈X, log (1+(c*phase k x).re/4)
  linarith


omit [NeZero P] in
private theorem shifted_sum (S T : Finset (ZMod P)) (z : ZMod P)
    (f : ZMod P → ℝ) (hf : ∀ x, 0≤f x) (shift : ∀ x∈S, x-z∈T) :
    ∑ x∈S,f x ≤ ∑ y∈T,f (y+z) := by
  classical
  calc
    _ = ∑ y∈S.image (fun x => x-z),f (y+z) := by
      rw [sum_image (fun _ _ _ _ e => sub_left_injective e)]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact shift x hx)
      (fun y _ _ => hf _)

private theorem weigh_step {S T : Finset (ZMod P)} {W : ZMod P → ℝ}
    (hW : ∀ x, 0<W x) {c : ℂ} (hc : ‖c‖=1) {k z : ZMod P} {ν : ℝ} (hν : 0<ν)
    (hbad : ν≤‖phase k z-1‖) {m : ℕ} (hm : 64/ν≤(m:ℝ))
    (shift : ∀ j < m, ∀ x∈S,x-j • z∈T)
    (stable : ∀ j < m, ∀ x, W (x+j • z)≤exp (1/128)*W x) :
    ∑ x∈S,W x*weight k c x ≤ exp (1/64)*(∑ x∈T,W x) := by
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have positive (x) : 0≤weight k c x := by linarith [weight_lower k x hc]
  have hsum (j) (hj : j∈range m) := shifted_sum S T (j • z)
    (fun x => W x*weight k c x) (fun x => mul_nonneg (hW x).le (positive x)) (shift j (mem_range.mp hj))
  have old := sum_le_sum hsum
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at old
  have per (x : ZMod P) :
      ∑ j∈range m,W (x+j • z)*weight k c (x+j • z) ≤ (m:ℝ)*(exp (1/64)*W x) := calc
    _ ≤ ∑ j∈range m,(exp (1/128)*W x)*weight k c (x+j • z) :=
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (stable j (mem_range.mp hj) x) (positive _))
    _ ≤ exp (1/128)*W x*((m:ℝ)*(1+1/128)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (factor_mean_bad hc k x z hν hbad hm) (by positivity [hW x])
    _ ≤ exp (1/128)*W x*((m:ℝ)*exp (1/128)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le (hW x).le)
      apply mul_le_mul_of_nonneg_left _ mp.le
      linarith [Real.add_one_le_exp (1/128)]
    _ = _ := by rw [show (1/64:ℝ)=1/128+1/128 by norm_num,Real.exp_add]; ring
  have goal := old.trans (sum_le_sum (s:=T) (fun x _ => per x))
  rw [←mul_sum,←mul_sum] at goal
  exact le_of_mul_le_mul_left goal mp

omit [NeZero P] in
private theorem log_average {X : Finset (ZMod P)} (hne : X.Nonempty)
    (W : ZMod P→ℝ) (hW : ∀ x, 0<W x) :
    (∑ x∈X, log (W x)) ≤ (X.card:ℝ)*log ((∑ x∈X,W x)/X.card) := by
  let b := (∑ x∈X,W x)/(X.card:ℝ)
  have hc : (0:ℝ)<X.card := by exact_mod_cast hne.card_pos
  have hs := sum_pos (s:=X) (fun x _ => hW x) hne
  have hp : 0<b := div_pos hs hc
  have one (x : ZMod P) : log (W x)-log b ≤ W x/b-1 := by
    rw [←Real.log_div (hW x).ne' hp.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hW x) hp)
  have H := sum_le_sum (s:=X) (fun x _ => one x)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_div] at H
  have e : (∑ x∈X,W x)/b=(X.card:ℝ) := by dsimp [b]; field_simp
  rw [e] at H
  change _ ≤ (X.card:ℝ)*log b
  linarith


/-- Construct a controlled set of frequencies for any outer collar whose
size is known. The hypotheses separate the logarithmic rank budget, the
available translation radius, and the phase variation within each test line. -/
theorem of_collar (Γ X : Finset (ZMod P)) {r s ν τ : ℝ}
    (Xsub : X⊆bohr Γ r) (Xne : X.Nonempty) (hν : 0<ν) (hτ : 0<τ)
    (K m : ℕ) (Kpos : 0<K) (mtest : 64/ν≤(m:ℝ))
    (Klarge : 64*log (((bohr Γ (r+s)).card:ℝ)/X.card)<K)
    (fit : (K:ℝ)*((m:ℝ)*τ) ≤ s) (small : (K:ℝ)*(2*π*((m:ℝ)*τ))≤1/128) :
    ∃ Λ : Finset (ZMod P), Γ⊆Λ ∧ Λ.card≤Γ.card+K ∧
      ∀ k, 1/2≤‖mean X k‖ → ∀ z∈bohr Λ τ, ‖phase k z-1‖≤ν := by
  classical
  by_contra! bad
  let u := 2*π*((m:ℝ)*τ)
  let w := (m:ℝ)*τ
  let radius (i : ℕ) := r+((K-i:ℕ):ℝ)*w
  let S (i : ℕ) := bohr Γ (radius i)
  let B := bohr Γ (r+s)
  have hmp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) mtest
  have wp : 0≤w := by dsimp [w]; positivity
  have up : 0≤u := by dsimp [u]; positivity
  have state (i : ℕ) (hi : i≤K) : ∃ (Λ : Finset (ZMod P)) (W : ZMod P → ℝ),
      Γ⊆Λ ∧ Λ.card≤Γ.card+i ∧ (∀ x,0<W x) ∧
      (∀ z∈bohr Λ τ, ∀ j < m, ∀ x, W (x+j • z)≤exp ((i:ℝ)*u)*W x) ∧
      ((i:ℝ)/24)*X.card ≤ ∑ x∈X, log (W x) ∧
      (∑ x∈S i, W x) ≤ exp ((i:ℝ)/64)*B.card := by
    induction i with
    | zero =>
      refine ⟨Γ,fun _ => 1,Subset.rfl,by simp,fun _ => by norm_num,by simp,by simp,?_⟩
      simp only [sum_const,Nat.cast_zero,zero_div,exp_zero,one_mul,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (bohr_mono Γ (by simpa [radius,w] using (add_le_add_right fit r)))
    | succ i ih =>
      obtain ⟨Λ,W,hΓ,hsize,hW,st,lo,high⟩ := ih (by omega)
      obtain ⟨k,hk,z,hz,fail⟩ := bad Λ hΓ (by omega : Λ.card≤Γ.card+K)
      obtain ⟨c,hc,logsum⟩ := orient Xne hk
      let V (x : ZMod P) := W x*weight k c x
      have posw (x) : 0<weight k c x := by linarith [weight_lower k x hc]
      have plus : radius (i+1)+w=radius i := by
        have hn : K-i=(K-(i+1))+1 := by omega
        dsimp [radius]; rw [hn]; push_cast; ring
      have ins : Γ⊆insert k Λ := hΓ.trans (subset_insert _ _)
      refine ⟨insert k Λ,V,ins,(card_insert_le _ _).trans (by omega),fun x => mul_pos (hW x) (posw x),?_,?_,?_⟩
      · intro z' hz' j hj x
        have old : z'∈bohr Λ τ := mem_bohr.mpr (fun g hg => mem_bohr.mp hz' g (mem_insert_of_mem hg))
        have jump := phase_bound (mem_insert_self k Λ) (nsmul_mem hz' j)
        have b : ‖phase k (j • z')-1‖≤u := jump.trans (by dsimp [u]; gcongr)
        have nw := (factor_lipschitz hc k x (j • z')).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (posw x).le)
        have both := mul_le_mul (st z' old j hj x) nw (posw _).le (by positivity [hW x])
        change W (x+j • z')*weight k c (x+j • z')≤exp _*(W x*weight k c x)
        apply both.trans_eq
        rw [show ((i+1:ℕ):ℝ)*u=(i:ℝ)*u+u by push_cast; ring,Real.exp_add]; ring
      · simp only [V,Real.log_mul (hW _).ne' (posw _).ne',sum_add_distrib,Nat.cast_succ]
        linarith
      · have inz : z∈bohr Γ τ := mem_bohr.mpr (fun g hg => mem_bohr.mp hz g (hΓ hg))
        have shifts (j : ℕ) (hj : j < m) (x) (hx : x∈S (i+1)) : x-j • z∈S i := by
          have zsmall := nsmul_mem inz j
          exact bohr_mono Γ (show radius (i+1)+(j:ℝ)*τ≤radius i by
            rw [←plus]; dsimp [w]; gcongr) (sub_mem hx zsmall)
        have nearg (j : ℕ) (hj : j < m) (x) : W (x+j • z)≤exp (1/128)*W x := by
          apply (st z hz j hj x).trans
          apply mul_le_mul_of_nonneg_right _ (hW x).le
          apply Real.exp_le_exp.mpr
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i≤K by omega)) up).trans small
        have lift := weigh_step hW hc hν fail.le mtest shifts nearg
        change (∑ x∈S (i+1), W x*weight k c x) ≤ _
        calc
          _ ≤ _ := lift
          _ ≤ exp (1/64)*(exp ((i:ℝ)/64)*B.card) := by gcongr
          _ = _ := by rw [show ((i+1:ℕ):ℝ)/64=1/64+(i:ℝ)/64 by push_cast; ring,Real.exp_add];ring
  obtain ⟨_,W,_,_,hW,_,lo,hi⟩ := state K le_rfl
  have inside : X⊆S K := by simpa [S,radius] using Xsub
  have sumsmall := (sum_le_sum_of_subset_of_nonneg inside (f:=W) (fun x _ _ => (hW x).le)).trans hi
  have xp : (0:ℝ)<X.card := by exact_mod_cast Xne.card_pos
  have bp : (0:ℝ)<B.card := by
    have : X⊆B := Xsub.trans (bohr_mono Γ (by linarith [show 0≤(K:ℝ)*w by positivity]))
    exact_mod_cast (lt_of_lt_of_le Xne.card_pos (card_le_card this))
  have avgpos : 0<(∑ x∈X,W x)/(X.card:ℝ) := div_pos (sum_pos (fun x _ => hW x) Xne) xp
  have lower := lo.trans (log_average Xne W hW)
  have logr := Real.log_le_log avgpos (div_le_div_of_nonneg_right sumsmall xp.le)
  rw [mul_div_assoc,log_mul (Real.exp_pos _).ne' (div_pos bp xp).ne',log_exp] at logr
  rw [mul_comm (X.card:ℝ)] at lower
  have l := le_of_mul_le_mul_right lower xp
  change 64*log ((B.card:ℝ)/X.card) < (K:ℝ) at Klarge
  linarith only [l,logr,Klarge,show 0<(K:ℝ) by exact_mod_cast Kpos]


/-- The number of additional frequencies used to control the one-half spectrum. -/
def rankBudget (ξ : ℝ) := ⌈64*log (2/ξ)⌉₊+1

/-- A normalized radius at which every large Fourier coefficient is annihilated
to the specified chord tolerance. -/
def radiusBudget (d : ℕ) (r ε ξ ν : ℝ) :=
  r*ε*ν/(200000*((d:ℝ)+1)*(rankBudget ξ:ℝ))

/-- Local Chang's lemma for a Bohr set regular at a specified tolerance ε.
The rank increases additively by at most 1+ceil(64 log(2/ξ)). -/
theorem regular_chang (Γ X : Finset (ZMod P)) {r ε ξ ν : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hε : 0<ε) (hε1 : ε≤1) (hξ : 0<ξ)
    (hν : 0<ν) (hν1 : ν≤1) (hreg : Erdos142BohrStep.Regular Γ r ε)
    (sub : X⊆bohr Γ r) (dense : ξ*(bohr Γ r).card ≤ (X.card:ℝ)) :
    ∃ Λ : Finset (ZMod P), Γ⊆Λ ∧ Λ.card≤Γ.card+rankBudget ξ ∧
      ∀ k, 1/2≤‖mean X k‖ → ∀ z∈bohr Λ (radiusBudget Γ.card r ε ξ ν), ‖phase k z-1‖≤ν := by
  classical
  let d : ℝ := Γ.card+1
  let s := (ε/(32*d))*r
  let K := rankBudget ξ
  let m := ⌈64/ν⌉₊
  have dp : 0<d := by dsimp [d]; positivity
  have dp1 : 1≤d := by dsimp [d]; linarith [show 0≤(Γ.card:ℝ) by positivity]
  have kp : 0<K := Nat.zero_lt_succ _
  have kp' : (0:ℝ)<K := by exact_mod_cast kp
  have mp : 64/ν≤(m:ℝ) := Nat.le_ceil _
  have mp' : (m:ℝ)*ν≤65 := by
    have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0≤64/ν by positivity)) hν
    rw [add_mul,div_mul_cancel₀ _ hν.ne',one_mul] at e
    dsimp [m]; linarith
  have sp : 0<s := by dsimp [s]; positivity
  have τpos : 0<radiusBudget Γ.card r ε ξ ν := by
    change 0<r*ε*ν/(200000*d*K); positivity
  have hc : (0:ℝ)<(bohr Γ r).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,Erdos142BohrGeometry.zero_mem Γ hr.le⟩)
  have hxc := (mul_pos hξ hc).trans_le dense
  have ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hxc)
  have he : (1+ε/(32*((Γ.card:ℝ)+1)))*r=r+s := by dsimp [s,d]; ring
  have reg := Erdos142BohrStep.outer hr.le hε.le hreg
  rw [he,card_sdiff_of_subset (bohr_mono Γ (show r≤r+s by linarith)),
    Nat.cast_sub (card_le_card (bohr_mono Γ (show r≤r+s by linarith)))] at reg
  have bnd : ((bohr Γ (r+s)).card:ℝ) ≤ 2*(bohr Γ r).card := by
    linarith [mul_le_mul_of_nonneg_right hε1 hc.le]
  have br : ((bohr Γ (r+s)).card:ℝ)/X.card≤2/ξ := by
    rw [div_le_div_iff₀ hxc hξ]
    linarith only [mul_le_mul_of_nonneg_right bnd hξ.le,dense]
  have bp : (0:ℝ)<(bohr Γ (r+s)).card := by
    exact_mod_cast lt_of_lt_of_le (Finset.card_pos.mpr ne) (card_le_card (sub.trans (bohr_mono Γ (by linarith))))
  have KL : 64*log (((bohr Γ (r+s)).card:ℝ)/X.card)<K := by
    have l := log_le_log (div_pos bp hxc) br
    have n := Nat.le_ceil (64*log (2/ξ))
    dsimp [K,rankBudget]; push_cast; linarith
  let τ := radiusBudget Γ.card r ε ξ ν
  have mass : (K:ℝ)*((m:ℝ)*τ) ≤ r*ε*65/(200000*d) := by
    change (K:ℝ)*((m:ℝ)*(r*ε*ν/(200000*d*K)))≤_
    calc
      _ = r*ε*((m:ℝ)*ν)/(200000*d) := by field_simp
      _ ≤ _ := by gcongr
  apply of_collar Γ X (s:=s) sub ne hν τpos K m kp mp KL
  · apply mass.trans
    dsimp [s]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [show 0≤r*ε*d by positivity]
  · have b := mul_le_mul_of_nonneg_left mass (show 0≤2*π by positivity)
    have prod := mul_le_mul hr1 hε1 hε.le (by norm_num)
    have c : r*ε*65/(200000*d)≤65/200000 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [prod,dp1]
    have p := mul_le_mul_of_nonneg_left c (show 0≤2*π by positivity)
    change (K:ℝ)*(2*π*((m:ℝ)*τ))≤_
    linarith only [b,p,Real.pi_lt_four]


/-- The output can be regularized at any requested tolerance, losing at
most another factor of two in radius. Both Fourier sign conventions agree
on the symmetric output domain. -/
theorem regular_output (Γ X : Finset (ZMod P)) {r ε ξ ν η : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hε : 0<ε) (hε1 : ε≤1) (hξ : 0<ξ)
    (hν : 0<ν) (hν1 : ν≤1) (hη : 0<η) (hη1 : η≤1)
    (hreg : Erdos142BohrStep.Regular Γ r ε) (sub : X⊆bohr Γ r)
    (dense : ξ*(bohr Γ r).card ≤ (X.card:ℝ)) :
    ∃ (Λ : Finset (ZMod P)) (r' : ℝ), Γ⊆Λ ∧ Λ.card≤Γ.card+rankBudget ξ ∧
      radiusBudget Γ.card r ε ξ ν/2 ≤ r' ∧ r'≤radiusBudget Γ.card r ε ξ ν ∧
      Erdos142BohrStep.Regular Λ r' η ∧
      ∀ k, 1/2≤‖mean X k‖ → ∀ z∈bohr Λ r', ‖stdAddChar (k*z)-1‖≤ν := by
  obtain ⟨Λ,hΛ,size,test⟩ := regular_chang Γ X hr hr1 hε hε1 hξ hν hν1 hreg sub dense
  have kp : 0 < (rankBudget ξ:ℝ) := by exact_mod_cast (Nat.zero_lt_succ _ : 0<rankBudget ξ)
  have pos : 0<radiusBudget Γ.card r ε ξ ν := by unfold radiusBudget; positivity
  obtain ⟨r',lo,hi,reg⟩ := exists_regular Λ pos hη hη1
  refine ⟨Λ,r',hΛ,size,lo,hi,reg,?_⟩
  intro k hk z hz
  simpa only [phase,mul_neg,neg_neg] using test k hk (-z) (neg_mem.mpr (bohr_mono Λ hi hz))

end Erdos142LocalChang
