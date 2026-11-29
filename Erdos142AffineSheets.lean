import Erdos142AffineComparison

/-! Fourier comparison on frequencies depending on the random affine source.
Each affine frequency aη+κ has an explicit prediction from the source
spectrum at rotated copies of η and the guard spectrum at rotated copies of κ. -/
noncomputable section
namespace Erdos142AffineSheets
open Finset ZMod Erdos142AffineComparison Erdos142FourierPairs
open scoped Classical ComplexConjugate
section Prime
variable {p : ℕ} [Fact p.Prime]

private def mean (f : ZMod p→ℂ) : ℂ := (∑x,f x)/(p:ℂ)

private theorem zero_mean (f : ZMod p→ℂ) : ∑x,(f x-mean f)=0 := by
  have nz : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [mean,sum_sub_distrib,ZMod.card,field]

private theorem energy_center (f : ZMod p→ℂ) :
    energy (fun x=>f x-mean f)≤energy f := by
  let s := mean f
  let r (x) := f x-s
  have hr : ∑x,r x=0 := zero_mean f
  have sq (x) : ‖f x‖^2=‖r x‖^2+‖s‖^2+2*(r x*conj s).re := by
    conv_lhs => rw [show f x=r x+s by dsimp [r]; abel]
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_add]
  have hs : ∑x,(r x*conj s).re=0 := by rw [←Complex.re_sum,←sum_mul,hr,zero_mul,Complex.zero_re]
  change (∑x,‖r x‖^2)≤∑x,‖f x‖^2
  simp_rw [sq]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,hs,mul_zero,add_zero,sum_const,nsmul_eq_mul]
  exact le_add_of_nonneg_right (by positivity)

private def twist (η : ZMod p) (f : ZMod p→ℂ) (x : ZMod p) : ℂ := stdAddChar (-(x*η))*f x

private theorem twist_mean (η : ZMod p) (f : ZMod p→ℂ) :
    mean (twist η f)=dft f η/(p:ℂ) := by simp [mean,twist,dft_apply,smul_eq_mul]

private theorem twist_energy (η : ZMod p) (f : ZMod p→ℂ) : energy (twist η f)=energy f := by
  simp [energy,twist,AddChar.norm_apply]

/-- Actual weighted Fourier sum over the rotated copies. This definition
also works for overlapping copies counted with multiplicity. -/
def observed (f : ZMod p→ℂ) (U H : Finset (ZMod p)) (η κ : ZMod p) (v : FieldPair p) : ℂ :=
  ∑g∈H,∑x∈U,stdAddChar (-(g*x*(v.1*η+κ)))*f (v.1*x+v.2)

/-- Each term is a translated source coefficient times a guard coefficient. -/
def predicted (f : ZMod p→ℂ) (U H : Finset (ZMod p)) (η κ : ZMod p) (v : FieldPair p) : ℂ :=
  ∑g∈H,stdAddChar (v.2*(g*η))*(dft f (g*η)/(p:ℂ))*dft (indicator U) (g*κ)

private theorem indicator_dft (U : Finset (ZMod p)) (k : ZMod p) :
    dft (indicator U) k=∑x∈U,stdAddChar (-(x*k)) := by
  simp only [dft_apply,indicator,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
  simp

private def resid (f : ZMod p→ℂ) (U : Finset (ZMod p)) (η κ g : ZMod p) (v : FieldPair p) : ℂ :=
  stdAddChar (v.2*(g*η))*probe (fun x=>twist (g*η) f x-mean (twist (g*η) f)) (twist (g*κ) (indicator U)) v

private theorem error_eq (f : ZMod p→ℂ) (U H : Finset (ZMod p)) (η κ : ZMod p) (v : FieldPair p) :
    observed f U H η κ v-predicted f U H η κ v=∑g∈H,resid f U η κ g v := by
  rw [observed,predicted,←sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  let z := stdAddChar (v.2*(g*η))
  let m := mean (twist (g*η) f)
  have eq (x : ZMod p) : z*stdAddChar (-(x*(g*κ)))*stdAddChar (-((v.1*x+v.2)*(g*η)))=
      stdAddChar (-(g*x*(v.1*η+κ))) := by
    dsimp [z]; rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]; congr 1; ring
  rw [resid,probe,indicator_dft,←twist_mean,mul_sum,mul_sum,←sum_sub_distrib]
  simp only [twist,indicator,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,mul_ite,←sum_filter,filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro x _
  change _-z*m*_=z*(_*(_*_-m))
  rw [←eq]
  ring

/-- Summed over all affine maps, the squared error of one sheet costs at
most p h² |U| times the energy of the source. -/
theorem variance (f : ZMod p→ℂ) (U H : Finset (ZMod p)) (η κ : ZMod p) :
    (∑v : FieldPair p,‖observed f U H η κ v-predicted f U H η κ v‖^2)≤
      (p:ℝ)*H.card^2*U.card*energy f := by
  have each (g : ZMod p) : (∑v : FieldPair p,‖resid f U η κ g v‖^2)≤(p:ℝ)*U.card*energy f := by
    simp only [resid,norm_mul,AddChar.norm_apply,one_mul,Erdos142AffineComparison.variance _ _ (zero_mean _),
      twist_energy,energy_indicator]
    rw [mul_right_comm]
    gcongr
    exact (energy_center _).trans_eq (twist_energy ..)
  have cs (v) : ‖observed f U H η κ v-predicted f U H η κ v‖^2≤ H.card*∑g∈H,‖resid f U η κ g v‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((error_eq f U H η κ v) ▸ norm_sum_le ..) 2).trans (sq_sum_le_card_mul_sum_sq ..)
  apply (sum_le_sum (fun v _=>cs v)).trans
  rw [←mul_sum,sum_comm]
  have b := sum_le_sum (s:=H) (fun g _=>each g)
  rw [sum_const,nsmul_eq_mul] at b
  convert mul_le_mul_of_nonneg_left b (Nat.cast_nonneg H.card : (0:ℝ)≤_) using 1; ring

/-- A common nonzero affine map controls finitely many sheets, allowing
different guard sets and frequencies in each test. -/
theorem select {ι : Type*} (f : ZMod p→ℂ) (H : Finset (ZMod p)) (I : Finset ι)
    (U : ι→Finset (ZMod p)) (η κ : ι→ZMod p) :
    ∃v : FieldPair p,v.1≠0 ∧ ((p:ℝ)-1)*(∑i∈I,‖observed f (U i) H (η i) (κ i) v-
      predicted f (U i) H (η i) (κ i) v‖^2) ≤ H.card^2*(∑i∈I,((U i).card:ℝ))*energy f := by
  let B := (univ.erase (0:ZMod p)) ×ˢ (univ : Finset (ZMod p))
  let e (v : FieldPair p) := ∑i∈I,‖observed f (U i) H (η i) (κ i) v-predicted f (U i) H (η i) (κ i) v‖^2
  have bn : B.Nonempty := ⟨(1,0),mem_product.mpr ⟨mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩,mem_univ _⟩⟩
  obtain ⟨v,mem,low⟩ := B.exists_min_image e bn
  have en (w) : 0≤e w := sum_nonneg (fun _ _=>sq_nonneg _)
  have lo := (sum_le_sum (s:=B) (fun w hw=>low w hw)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun w _ _=>en w))
  have total : (∑v : FieldPair p,e v)≤(p:ℝ)*H.card^2*(∑i∈I,((U i).card:ℝ))*energy f := by
    dsimp only [e]; rw [sum_comm,mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    exact variance f (U i) H (η i) (κ i)
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have bcard : B.card=(p-1)*p := by simp [B,ZMod.card]
  rw [sum_const,nsmul_eq_mul,bcard,Nat.cast_mul,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one] at lo
  refine ⟨v,(mem_erase.mp (mem_product.mp mem).1).1,?_⟩
  change ((p:ℝ)-1)*e v≤_
  apply (mul_le_mul_iff_right₀ pp).mp
  nlinarith only [lo,total]

/-- For disjoint multiplier copies, observations of the balanced source are
the balanced Fourier coefficients of the union at the moving frequency. -/
theorem observed_centered (S U H : Finset (ZMod p)) (η κ : ZMod p) (v : FieldPair p)
    (inj : Set.InjOn (fun z : ZMod p×ZMod p=>z.1*z.2) ↑(H ×ˢ U)) :
    observed (centered S) U H η κ v=
       dft (indicator (tagged H (fun g x=>g*x) (cell S U v))) (v.1*η+κ)-
         (density S:ℂ)*dft (indicator (tagged H (fun g x=>g*x) U)) (v.1*η+κ) := by
  let k := v.1*η+κ
  have spec (W : Finset (ZMod p)) (sub : W⊆U) :
      dft (indicator (tagged H (fun g x=>g*x) W)) k=∑g∈H,∑x∈W,stdAddChar (-(g*x*k)) := by
    rw [indicator_dft,tagged,sum_image (fun a ha b hb eq=>inj (product_subset_product subset_rfl sub ha)
      (product_subset_product subset_rfl sub hb) eq),sum_product]
  change _=dft _ k-_ *dft _ k
  rw [spec (cell S U v) (filter_subset ..),spec U subset_rfl,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [mul_sum,Erdos142AffineComparison.cell,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases s : v.1*x+v.2∈S <;> simp [centered,indicator,s,k] <;> ring

/-- Simultaneous spectral comparison at source-dependent frequencies for a
family of disjoint tagged masks. -/
theorem masked {ι : Type*} (S H : Finset (ZMod p)) (I : Finset ι) (U : ι→Finset (ZMod p))
    (η κ : ι→ZMod p) (inj : ∀i,Set.InjOn (fun z : ZMod p×ZMod p=>z.1*z.2) ↑(H ×ˢ U i)) :
    ∃v : FieldPair p,v.1≠0 ∧ ((p:ℝ)-1)*(∑i∈I,
      ‖dft (indicator (tagged H (fun g x=>g*x) (cell S (U i) v))) (v.1*η i+κ i)-
         (density S:ℂ)*dft (indicator (tagged H (fun g x=>g*x) (U i))) (v.1*η i+κ i)-
         predicted (centered S) (U i) H (η i) (κ i) v‖^2)≤
      H.card^2*(∑i∈I,((U i).card:ℝ))*S.card := by
  obtain ⟨v,vn,fit⟩ := select (centered S) H I U η κ
  have eq (i) := observed_centered S (U i) H (η i) (κ i) v (inj i)
  simp_rw [eq] at fit
  exact ⟨v,vn,fit.trans (mul_le_mul_of_nonneg_left (centered_energy S) (by positivity))⟩

end Prime

variable {p : ℕ} [NeZero p]

private theorem weighted_sample (w a : ZMod p→ℂ) :
    (p:ℂ)*(∑y,w y*a (2*y))=∑k,dft a k*dft w (-(2*k)) := by
  simp only [dft_apply w,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have inv := congrFun (dft_dft a) (-(2*y))
  simp only [neg_neg,smul_eq_mul] at inv
  rw [mul_left_comm,←inv,dft_apply,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show -(x*-(2*y))= -(y*-(2*x)) by ring]
  ring

/-- Each exact Freiman phase reproduces the entire signed cubic mass of
the reference, independently of how its Fourier coefficients are distributed. -/
theorem coherent_identity (w ν f u : ZMod p→ℂ)
    (coherent : ∀x y, w x*w (2*y-x)*ν y≠0 → f x*f (2*y-x)*u y=1) :
    (p:ℂ)*(∑y,ν y*conv w w (2*y))=
    ∑k,(dft (fun x=>w x*f x) k)^2*dft (fun y=>ν y*u y) (-(2*k)) := by
  let W (x) := w x*f x
  let V (y) := ν y*u y
  have point (x y : ZMod p) : ν y*(w x*w (2*y-x))=V y*(W x*W (2*y-x)) := by
    dsimp only [W,V]
    by_cases zero : w x*w (2*y-x)*ν y=0
    · linear_combination (1-f x*f (2*y-x)*u y)*zero
    · linear_combination -(w x*w (2*y-x)*ν y)*(coherent x y zero)
  have transfer : (∑y,ν y*conv w w (2*y))=∑y,V y*conv W W (2*y) := by
    simp only [conv,mul_sum]; exact sum_congr rfl (fun y _=>sum_congr rfl (fun x _=>point x y))
  rw [transfer,weighted_sample]
  exact sum_congr rfl (fun k _=>by rw [dft_conv,←sq])

/-- Any unit phase preserving each weighted midpoint relation has a Fourier
peak at least the normalized progression mass of the reference. This
allows distinct endpoint and midpoint phases and arbitrary complex weights. -/
theorem coherent_peak (w ν f u : ZMod p→ℂ)
    (unit : ∀x,‖f x‖=1)
    (coherent : ∀x y, w x*w (2*y-x)*ν y≠0 → f x*f (2*y-x)*u y=1) :
    ∃k:ZMod p, ‖∑y,ν y*conv w w (2*y)‖≤energy w*‖dft (fun y=>ν y*u y) (-(2*k))‖ := by
  let W (x) := w x*f x
  let V (y) := ν y*u y
  obtain ⟨k,hk,peak⟩ := univ.exists_max_image (fun ξ : ZMod p=>‖dft V (-(2*ξ))‖) univ_nonempty
  refine ⟨k,?_⟩
  have we : energy W=energy w := by simp [energy,W,unit]
  have est : ‖(p:ℂ)*(∑y,ν y*conv w w (2*y))‖≤energy (dft W)*‖dft V (-(2*k))‖ := by
    rw [coherent_identity w ν f u coherent,energy,sum_mul]
    apply (norm_sum_le ..).trans (sum_le_sum (fun ξ _=>?_))
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (peak ξ (mem_univ ξ)) (sq_nonneg _)
  rw [norm_mul,Complex.norm_natCast,energy_dft,we,mul_assoc] at est
  exact (mul_le_mul_iff_right₀ (show 0<(p:ℝ) by exact_mod_cast NeZero.pos p)).mp est

/-- In particular, an exact Freiman label with an arbitrary field-valued
slope cannot suppress the largest coefficient below that baseline. -/
theorem freiman_label (w ν : ZMod p→ℂ) (label : ZMod p→ZMod p) (γ : ZMod p)
    (aff : ∀x y, w x*w (2*y-x)*ν y≠0 → label x+label (2*y-x)=2*label y) :
    ∃k:ZMod p, ‖∑y,ν y*conv w w (2*y)‖≤energy w*
      ‖dft (fun y=>ν y*stdAddChar (-2*γ*label y)) (-(2*k))‖ := by
  apply coherent_peak w ν (fun x=>stdAddChar (γ*label x)) _ (fun x=>AddChar.norm_apply ..)
  intro x y hxy
  rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul,
    show γ*label x+γ*label (2*y-x)+ -2*γ*label y=0 by linear_combination γ*(aff x y hxy)]
  exact AddChar.map_zero_eq_one _

end Erdos142AffineSheets
