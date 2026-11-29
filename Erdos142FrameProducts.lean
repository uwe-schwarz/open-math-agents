import Erdos142ParallelogramShapes
import Mathlib.Algebra.Polynomial.Roots

/-! Products sampled on geometric sequences of field dilates. The error for a given
generator depends only on the Fourier coefficient envelopes. The same generator thus
controls all translations, including translations chosen after the generator. -/
noncomputable section
namespace Erdos142FrameProducts
open Finset ZMod Polynomial
open scoped Classical

variable {p d : ℕ} [Fact p.Prime]

/-- Synthesis from normalized Fourier coefficients. -/
def synth (a : ZMod p → ℂ) (x : ZMod p) : ℂ := ∑ ξ, a ξ * stdAddChar (ξ*x)

/-- Absolute contribution of nonzero frequency tuples resonant at g. -/
def resonance (w : Fin d → ZMod p → ℝ) (g : ZMod p) : ℝ :=
  ∑ z ∈ (univ : Finset (Fin d → ZMod p)).erase 0,
    if (∑ i,z i*g^i.val)=0 then ∏ i,w i (z i) else 0

private theorem roots_le (z : Fin d → ZMod p) (hz : z ≠ 0) :
    ((univ : Finset (ZMod p)).filter (fun g => (∑ i,z i*g^i.val)=0)).card ≤ d-1 := by
  let P : Polynomial (ZMod p) := ∑ i, monomial i.val (z i)
  have coeff (i : Fin d) : P.coeff i.val = z i := by
    simp only [P,finsetSum_coeff,coeff_monomial_apply,Fin.val_inj]; simp
  have ne : P≠0 := by
    intro eq
    apply hz
    funext i
    simpa [eq] using (coeff i).symm
  have deg : P.natDegree ≤ d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  have sub : ((univ : Finset (ZMod p)).filter (fun g => (∑ i,z i*g^i.val)=0)) ⊆ P.roots.toFinset := by
    intro g hg
    rw [Multiset.mem_toFinset,mem_roots ne,IsRoot]
    simpa [P,eval_finsetSum,eval_monomial] using (mem_filter.mp hg).2
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans deg))

/-- Each nonzero frequency tuple resonates at at most d-1 choices of g. -/
theorem total_resonance (w : Fin d → ZMod p → ℝ) (hw : ∀ i ξ, 0≤w i ξ) :
    (∑ g : ZMod p, resonance w g) ≤ (d-1:ℕ)*∏ i,(∑ ξ,w i ξ) := by
  simp only [resonance]
  rw [sum_comm]
  let U := (univ : Finset (Fin d → ZMod p)).erase 0
  calc
    _ ≤ ∑ z ∈ U, ((d-1:ℕ):ℝ)*∏ i,w i (z i) := by
      apply sum_le_sum
      intro z hz
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast roots_le z (mem_erase.mp hz).1)
        (prod_nonneg fun _ _ => hw ..)
    _ ≤ ∑ z : Fin d → ZMod p, ((d-1:ℕ):ℝ)*∏ i,w i (z i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => hw ..))
    _ = _ := by rw [←mul_sum,Fintype.prod_sum]

private theorem eval_sum (q : ZMod p) :
    (∑x : ZMod p,stdAddChar (q*x))/(p:ℂ) = if q=0 then 1 else 0 := by
  by_cases h : q=0
  · simp [h,ZMod.card,NeZero.ne (p:ℂ)]
  · have z : (∑x:ZMod p,stdAddChar (q*x))=0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
    simp [h,z]

private theorem character_sum {ι : Type*} (I : Finset ι) (s : ι → ZMod p) :
    stdAddChar (∑ i∈I,s i) = ∏ i∈I,stdAddChar (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih => simp [hj,AddChar.map_add_eq_mul,ih]

private theorem expand (a : Fin d → ZMod p → ℂ) (g x : ZMod p) :
    (∏ i,synth (a i) (g^i.val*x)) =
      ∑ z : Fin d → ZMod p,(∏ i,a i (z i))*stdAddChar ((∑ i,z i*g^i.val)*x) := by
  classical
  simp only [synth,Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [prod_mul_distrib,sum_mul,character_sum]
  simp only [mul_assoc]

/-- An arbitrary family of Fourier multipliers obeying an envelope is controlled
by one resonance cost. Its coefficients can depend on g and on any later test. -/
theorem compare (w : Fin d → ZMod p → ℝ) (a : Fin d → ZMod p → ℂ)
    (envelope : ∀ i ξ, ‖a i ξ‖≤w i ξ) (g : ZMod p) :
    ‖(∑x : ZMod p, ∏ i,synth (a i) (g^i.val*x))/(p:ℂ) - ∏ i,a i 0‖ ≤ resonance w g := by
  classical
  let term (z : Fin d → ZMod p) : ℂ := if (∑i,z i*g^i.val)=0 then ∏i,a i (z i) else 0
  have sum_id : (∑x : ZMod p, ∏ i,synth (a i) (g^i.val*x))/(p:ℂ) =
      ∑z : Fin d → ZMod p,term z := by
    simp_rw [expand]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro z _
    rw [←mul_sum,mul_div_assoc,eval_sum]
    by_cases h : (∑i,z i*g^i.val)=0 <;> simp [h,term]
  have split := sum_erase_add univ term (mem_univ (0:Fin d → ZMod p))
  have z0 : term 0=∏ i,a i 0 := by simp [term]
  rw [sum_id,←split,z0,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z _
  by_cases h : (∑i,z i*g^i.val)=0
  · simp only [term,h,ite_true,norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => envelope ..)
  · simp [term,h]

/-- A nonzero generator works simultaneously for every permissible coefficient family. -/
theorem exists_generator (w : Fin d → ZMod p → ℝ) (hw : ∀i ξ,0≤w i ξ) :
    ∃ g : ZMod p, g ≠ 0 ∧ ∀ a : Fin d → ZMod p → ℂ, (∀ i ξ, ‖a i ξ‖≤w i ξ) →
      ((p:ℝ)-1)*‖(∑x : ZMod p,∏ i,synth (a i) (g^i.val*x))/(p:ℂ) - ∏ i,a i 0‖ ≤
        (d-1:ℕ)*∏ i,(∑ ξ,w i ξ) := by
  classical
  let U := (univ : Finset (ZMod p)).erase 0
  have hn : U.Nonempty := ⟨1, by simp [U]⟩
  have pos (g : ZMod p) : 0≤resonance w g := by
    exact sum_nonneg fun z _ => by split_ifs <;> first | exact prod_nonneg fun _ _ => hw .. | rfl
  obtain ⟨g,hg,low⟩ := U.exists_min_image (resonance w) hn
  have cardU : (U.card:ℝ)=(p:ℝ)-1 := by
    simp [U,card_erase_of_mem,ZMod.card,Nat.cast_sub (Nat.Prime.one_le (Fact.out))]
  refine ⟨g,(mem_erase.mp hg).1,?_⟩
  intro a ha
  calc
    _ ≤ ((p:ℝ)-1)*resonance w g := by
      rw [←cardU]; exact mul_le_mul_of_nonneg_left (compare w a ha g) (Nat.cast_nonneg _)
    _ ≤ ∑g∈U,resonance w g := by
      rw [←cardU,←nsmul_eq_mul,←sum_const]; exact sum_le_sum low
    _ ≤ ∑g : ZMod p,resonance w g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)
    _ ≤ _ := total_resonance _ hw

private def convolution {R : Type*} [Semiring R] (a b : ZMod p → R) (k : ZMod p) : R :=
  ∑ j,a j*b (k-j)

private theorem convolution_total {R : Type*} [CommSemiring R] (a b : ZMod p → R) :
    (∑ k,convolution a b k)=(∑ k,a k)*(∑ k,b k) := by
  simp only [convolution]; rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight j) b

private def translate (a : ZMod p → ℂ) (s k : ZMod p) := a k*stdAddChar (k*s)

private theorem synth_translate (a : ZMod p → ℂ) (s x : ZMod p) :
    synth (translate a s) x=synth a (x+s) := by
  simp only [synth,translate,mul_add,AddChar.map_add_eq_mul]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem synth_convolution (a b : ZMod p → ℂ) (x : ZMod p) :
    synth (convolution a b) x = synth a x*synth b x := by
  simp only [synth,convolution,sum_mul]
  rw [sum_comm (f:=fun k j : ZMod p => a j*b (k-j)*stdAddChar (k*x))]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←Equiv.sum_comp (Equiv.addRight j)
      (fun k : ZMod p => a j*b (k-j)*stdAddChar (k*x))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,AddChar.map_add_eq_mul]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem constant_mean (a : ZMod p → ℂ) :
    a 0=(∑ x,synth a x)/(p:ℂ) := by
  simp only [synth]; rw [sum_comm,sum_div]
  simp_rw [←mul_sum,mul_div_assoc,eval_sum]
  simp [mul_ite]

/-- For two profiles at each exponent, the comparison retains exactly the
single-coordinate overlap at that exponent, for all coordinate shifts at once.
A constant profile in either role gives the comparison for unmatched exponents. -/
theorem paired (a b : Fin d → ZMod p → ℂ) :
    ∃ g : ZMod p, g≠0 ∧ ∀ s t : Fin d → ZMod p,
      ((p:ℝ)-1)*‖(∑ x : ZMod p, ∏ i,(synth (a i) (g^i.val*x+s i)*
          synth (b i) (g^i.val*x+t i)))/(p:ℂ) -
        ∏ i,((∑ x : ZMod p,synth (a i) (x+s i)*synth (b i) (x+t i))/(p:ℂ))‖ ≤
      (d-1:ℕ)*∏ i,((∑ j,‖a i j‖)*(∑ j,‖b i j‖)) := by
  classical
  let w (i : Fin d) := convolution (fun j=>‖a i j‖) (fun j=>‖b i j‖)
  have wn (i j) : 0≤w i j :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨g,hg,all⟩ := exists_generator w wn
  refine ⟨g,hg,?_⟩
  intro s t
  let c (i : Fin d) := convolution (translate (a i) (s i)) (translate (b i) (t i))
  have bound (i k) : ‖c i k‖ ≤ w i k := by
    apply (norm_sum_le _ _).trans
    simp only [w,convolution,translate,norm_mul,AddChar.norm_apply,mul_one,le_refl]
  have ev (i : Fin d) (x) : synth (c i) x=synth (a i) (x+s i)*synth (b i) (x+t i) := by
    change synth (convolution _ _) _=_
    rw [synth_convolution,synth_translate,synth_translate]
  have av (i) : c i 0=(∑x : ZMod p,synth (a i) (x+s i)*synth (b i) (x+t i))/(p:ℂ) := by
    rw [constant_mean (c i)]; simp_rw [ev]
  simpa only [ev,av,w,convolution_total] using all c bound

/-- Normalized physical autocorrelation of a finite set. -/
def profile (A : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  (p:ℂ)*Erdos142Sifting.diffCount A x/(A.card:ℂ)^2

private def spectrum (A : Finset (ZMod p)) (j : ZMod p) : ℂ :=
  (‖dft (Erdos142FourierPairs.indicator A) j‖^2:ℝ)/(A.card:ℂ)^2

private theorem synth_profile (A : Finset (ZMod p)) (x : ZMod p) :
    synth (spectrum A) x=profile A x := by
  let f (x : ZMod p) := (Erdos142Sifting.diffCount A x:ℂ)
  have inv := congrFun (dft_dft f) (-x)
  simp only [neg_neg,smul_eq_mul] at inv
  rw [synth,profile,show (p:ℂ)*Erdos142Sifting.diffCount A x = dft (dft f) (-x) from inv.symm]
  rw [dft_apply,sum_div]
  apply sum_congr rfl
  intro j _
  rw [smul_eq_mul,show -(j * -x)=j*x by ring]
  change _=stdAddChar (j*x)*dft (fun t=>(Erdos142Sifting.diffCount A t:ℂ)) j/_
  rw [Erdos142ParallelogramShapes.dft_diff,spectrum]
  ring

private theorem spectrum_cost (A : Finset (ZMod p)) :
    (∑ j, ‖spectrum A j‖)=(p:ℝ)/A.card := by
  by_cases ha : A.card=0
  · simp [spectrum,ha]
  have e := Erdos142FourierPairs.energy_dft (Erdos142FourierPairs.indicator A)
  rw [Erdos142FourierPairs.energy_indicator] at e
  have per (j : ZMod p) : ‖spectrum A j‖ = ‖dft (Erdos142FourierPairs.indicator A) j‖^2/(A.card:ℝ)^2 := by
    change ‖((‖dft (Erdos142FourierPairs.indicator A) j‖^2:ℝ):ℂ)/(A.card:ℂ)^2‖=_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R:=ℝ) _),
      norm_pow,Complex.norm_natCast]
  simp_rw [per]
  rw [←sum_div]
  change Erdos142FourierPairs.energy (dft (Erdos142FourierPairs.indicator A))/_=_
  rw [e]
  field_simp

/-- A single nonzero field multiplier simultaneously decouples these pairs of
actual difference counts at all coordinate offsets, at cost given by the inverse
densities of the input sets. -/
theorem autocorrelations (Y Z : Fin d → Finset (ZMod p)) :
    ∃ g : ZMod p, g≠0 ∧ ∀ s t : Fin d → ZMod p,
      ((p:ℝ)-1)*‖(∑ x : ZMod p, ∏ i,(profile (Y i) (g^i.val*x+s i)*
          profile (Z i) (g^i.val*x+t i)))/(p:ℂ) -
        ∏ i,((∑ x : ZMod p,profile (Y i) (x+s i)*profile (Z i) (x+t i))/(p:ℂ))‖ ≤
      (d-1:ℕ)*∏ i,(((p:ℝ)/(Y i).card)*((p:ℝ)/(Z i).card)) := by
  obtain ⟨g,hg,h⟩ := paired (fun i=>spectrum (Y i)) (fun i=>spectrum (Z i))
  refine ⟨g,hg,fun s t=>?_⟩
  simpa only [synth_profile,spectrum_cost] using h s t

/-- All subsets of the coordinates can be tested simultaneously with the same
generator and the same error bound. Each input has mean one. -/
theorem subproducts (a : Fin d → ZMod p → ℂ) (a0 : ∀ i,a i 0=1) :
    ∃ g : ZMod p, g≠0 ∧ ∀ J : Finset (Fin d), ∀ s : Fin d → ZMod p,
      ((p:ℝ)-1)*‖(∑ x : ZMod p, ∏ i∈J,synth (a i) (g^i.val*x+s i))/(p:ℂ) - 1‖ ≤
        (d-1:ℕ)*∏ i,(∑ j,‖a i j‖) := by
  classical
  obtain ⟨g,hg,all⟩ := exists_generator (fun i j=>‖a i j‖) (fun _ _=>norm_nonneg _)
  refine ⟨g,hg,?_⟩
  intro J s
  let b (i : Fin d) (j : ZMod p) : ℂ :=
    if i∈J then translate (a i) (s i) j else if j=0 then 1 else 0
  have env (i j) : ‖b i j‖ ≤ ‖a i j‖ := by
    by_cases hi : i∈J
    · simp [b,hi,translate,AddChar.norm_apply]
    · by_cases hj : j=0 <;> simp [b,hi,hj,a0]
  have bz (i) : b i 0=1 := by simp [b,translate,a0]
  have test (i x) : synth (b i) x=if i∈J then synth (a i) (x+s i) else 1 := by
    by_cases hi : i∈J
    · simpa only [b,hi,ite_true] using synth_translate (a i) (s i) x
    · simp [b,hi,synth,ite_mul]
  simpa only [test,Fintype.prod_ite_mem,bz,prod_const_one] using all b env

/-- A tail bound for the number of successful tests, assuming an upper bound M on
the total product for each r-element subfamily. No independence is assumed. -/
theorem high_count {X : Type*} [Fintype X] (f : Fin d → X → ℝ)
    (fnn : ∀ i x, 0≤f i x) {T M : ℝ} (ht : 0≤T) (r : ℕ)
    (mom : ∀ J : Finset (Fin d), J.card=r → (∑ x, ∏ i∈J,f i x)≤M) :
    (((univ : Finset X).filter (fun x => r≤(univ.filter (fun i=>T≤f i x)).card)).card:ℝ)
      * T^r ≤ (d.choose r:ℝ)*M := by
  classical
  let H := (univ : Finset (Fin d)).powersetCard r
  let B (J : Finset (Fin d)) : Finset X := univ.filter (fun x=>∀i∈J,T≤f i x)
  have bound (J : Finset (Fin d)) (jr : J.card=r) : (B J).card*T^r≤M := by
    calc
      _ = ∑ _x∈B J, ∏ _i∈J,T := by simp [jr]
      _ ≤ ∑ x∈B J, ∏ i∈J,f i x := sum_le_sum (fun x hx =>
        prod_le_prod₀ (fun _ _=>ht) ((mem_filter.mp hx).2))
      _ ≤ ∑ x : X, ∏ i∈J,f i x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _=>prod_nonneg (fun i _=>fnn i x))
      _ ≤ M := mom J jr
  have sub : ((univ : Finset X).filter
      (fun x => r≤(univ.filter (fun i=>T≤f i x)).card)) ⊆ H.biUnion B := by
    intro x hx
    obtain ⟨J,Jsub,jr⟩ := exists_subset_card_eq (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,jr⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (Jsub hi)).2⟩⟩
  calc
    _ ≤ ((∑J∈H,(B J).card:ℕ):ℝ)*T^r := mul_le_mul_of_nonneg_right (by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le) (pow_nonneg ht _)
    _ = ∑ J∈H,((B J).card:ℝ)*T^r := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _J∈H,M := sum_le_sum (fun J hJ=>bound J (mem_powersetCard.mp hJ).2)
    _ = _ := by simp [H,card_powersetCard]

end Erdos142FrameProducts
