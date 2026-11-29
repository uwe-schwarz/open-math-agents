import Erdos142FourierPairs
import Erdos142OrbitSpectrum

/-! Exact second moments for affine randomization of a centered function on a
prime field. One invertible affine change controls a family of test functions. -/
noncomputable section
namespace Erdos142AffineComparison
open Finset ZMod Erdos142FourierPairs
open scoped Classical ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

abbrev FieldPair (p : ℕ) := ZMod p × ZMod p

def probe (f w : ZMod p→ℂ) (v : FieldPair p) : ℂ := ∑x,w x*f (v.1*x+v.2)

private def evaluate (x y : ZMod p) (ne : x≠y) : FieldPair p ≃ FieldPair p where
  toFun v := (v.1*x+v.2,v.1*y+v.2)
  invFun u := ((u.1-u.2)/(x-y),u.1-(u.1-u.2)/(x-y)*x)
  left_inv v := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr ne] <;> ring
  right_inv v := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr ne] <;> ring

private theorem decorrelate (f : ZMod p→ℂ) (mean : ∑x,f x=0) (x y : ZMod p) :
    (∑v : FieldPair p,f (v.1*x+v.2)*conj (f (v.1*y+v.2)))=
      if x=y then (p:ℂ)*((energy f:ℝ):ℂ) else 0 := by
  split_ifs with eq
  · subst y
    rw [Fintype.sum_prod_type]
    have row (a : ZMod p) : (∑b,f (a*x+b)*conj (f (a*x+b)))=((energy f:ℝ):ℂ) := by
      have e := Equiv.sum_comp (Equiv.addLeft (a*x)) (fun b => f b*conj (f b))
      simpa only [Equiv.coe_addLeft,Complex.mul_conj',energy,Complex.ofReal_sum,Complex.ofReal_pow] using e
    simp [row]
  · have eqv := Equiv.sum_comp (evaluate x y eq) (fun v : FieldPair p=>f v.1*conj (f v.2))
    apply eqv.trans
    rw [Fintype.sum_prod_type]
    simp [←mul_sum,←map_sum,mean]

/-- The additive translations and dilations together form a pairwise
independent sample, including the zero dilation in the second moment. -/
theorem variance (f w : ZMod p→ℂ) (mean : ∑x,f x=0) :
    (∑v : FieldPair p,‖probe f w v‖^2)=(p:ℝ)*energy f*energy w := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  let d (x y : ZMod p) := w x*conj (w y)
  let b (v : FieldPair p) (x y : ZMod p) := f (v.1*x+v.2)*conj (f (v.1*y+v.2))
  have expand (v : FieldPair p) : ((‖probe f w v‖:ℝ):ℂ)^2=∑x,∑y,d x y*b v x y := by
    rw [←Complex.mul_conj',probe,map_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    dsimp only [d,b]
    rw [map_mul]; ring
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑x,∑y,d x y*(∑v : FieldPair p,b v x y) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]; simp [mul_sum]
    _ = ∑x,d x x*((p:ℂ)*((energy f:ℝ):ℂ)) := by simp [b,decorrelate f mean,mul_ite]
    _ = _ := by simp [d,←sum_mul,Complex.mul_conj',energy,Complex.ofReal_sum,Complex.ofReal_pow,mul_comm,mul_assoc]

/-- A single nonzero dilation controls every member of a finite family. The
energy bound is simultaneous in squared sum, with no independence assumptions
on the tests. -/
theorem select {ι : Type*} (I : Finset ι) (w : ι→ZMod p→ℂ) (f : ZMod p→ℂ) (mean : ∑x,f x=0) :
    ∃v : FieldPair p, v.1≠0 ∧ ((p:ℝ)-1)*(∑i∈I,‖probe f (w i) v‖^2)≤
      energy f * ∑i∈I,energy (w i) := by
  let B := (univ.erase (0:ZMod p)) ×ˢ (univ : Finset (ZMod p))
  let E (v : FieldPair p) := ∑i∈I,‖probe f (w i) v‖^2
  have bp : B.Nonempty := ⟨(1,0),mem_product.mpr ⟨mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩,mem_univ _⟩⟩
  obtain ⟨v,hv,low⟩ := B.exists_min_image E bp
  have hvn := (mem_erase.mp (mem_product.mp hv).1).1
  refine ⟨v,hvn,?_⟩
  have low' := sum_le_sum (s:=B) (fun z hz=>low z hz)
  have all := sum_le_sum_of_subset_of_nonneg (subset_univ B) (f:=E) (fun z _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
  have total : (∑v : FieldPair p,E v)=(p:ℝ)*energy f*∑i∈I,energy (w i) := by
    dsimp [E]; rw [sum_comm,mul_sum]; simp [variance f _ mean]
  rw [total] at all
  have pp := (Fact.out : p.Prime).pos
  have bcard : B.card=(p-1)*p := by simp [B,ZMod.card]
  rw [sum_const,nsmul_eq_mul,bcard,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at low'
  have pr : (0:ℝ)<p := by exact_mod_cast pp
  change ((p:ℝ)-1)*E v≤_
  apply (mul_le_mul_iff_right₀ pr).mp
  nlinarith only [low',all]

/-- Restriction of a source to one phase cell after a global affine change. -/
def cell (S U : Finset (ZMod p)) (v : FieldPair p) : Finset (ZMod p) :=
  U.filter (fun x=>v.1*x+v.2∈S)

/-- Image of all tagged copies of one cell. -/
def tagged {ι : Type*} (J : Finset ι) (label : ι→ZMod p→ZMod p) (U : Finset (ZMod p)) :=
  (J ×ˢ U).image (fun z=>label z.1 z.2)

def density (S : Finset (ZMod p)) : ℝ := (S.card:ℝ)/p

def centered (S : Finset (ZMod p)) (x : ZMod p) : ℂ := indicator S x-(density S:ℂ)

theorem centered_sum (S : Finset (ZMod p)) : ∑x,centered S x=0 := by
  have pn : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [centered,indicator,sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,density,Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp; ring

theorem centered_energy (S : Finset (ZMod p)) : energy (centered S)≤S.card := by
  let d := density S
  have dr : 0≤d := by dsimp [d,density]; positivity
  have pn : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have mean : (p:ℝ)*d=S.card := by dsimp [d,density]; field_simp
  have sq (x) : ‖centered S x‖^2=(if x∈S then (1-2*d) else 0)+d^2 := by
    by_cases mem : x∈S
    · have eq : centered S x=((1-d:ℝ):ℂ) := by simp [centered,indicator,mem,d]
      rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,ite_eq_left mem]; ring
    · simp [centered,indicator,mem,d,Real.norm_eq_abs,sq_abs]
  simp only [energy,sq,sum_add_distrib,sum_ite,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    mul_zero,add_zero,card_univ,ZMod.card]
  nlinarith [mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ)≤S.card) dr,congrArg (·*d) mean]

private theorem indicator_dft (U : Finset (ZMod p)) (k : ZMod p) :
    dft (indicator U) k=∑x∈U,stdAddChar (-(x*k)) := by
  simp only [dft_apply,indicator,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
  simp

private theorem mask_weights {ι : Type*} (S U : Finset (ZMod p)) (J : Finset ι) (label : ι→ZMod p→ZMod p)
    (inj : Set.InjOn (fun z : ι×ZMod p=>label z.1 z.2) (↑(J ×ˢ U) : Set (ι×ZMod p))) :
    ∃w : ZMod p→ZMod p→ℂ, (∀ξ v,probe (centered S) (w ξ) v=
      dft (indicator (tagged J label (cell S U v))) ξ-(density S:ℂ)*dft (indicator (tagged J label U)) ξ) ∧
      ∀ξ,energy (w ξ)≤(U.card:ℝ)*J.card^2 := by
  let q (ξ x : ZMod p) := ∑j∈J,stdAddChar (-(label j x*ξ))
  let w (ξ x : ZMod p) := if x∈U then q ξ x else 0
  have spec (V : Finset (ZMod p)) (incl : V⊆U) (ξ) :
      dft (indicator (tagged J label V)) ξ=∑x∈V,q ξ x := by
    rw [indicator_dft,tagged,sum_image (fun a ha b hb h=>inj (product_subset_product subset_rfl incl ha)
      (product_subset_product subset_rfl incl hb) h),sum_product,sum_comm]
  have err (ξ) (v) : probe (centered S) (w ξ) v=
      dft (indicator (tagged J label (cell S U v))) ξ-(density S:ℂ)*dft (indicator (tagged J label U)) ξ := by
    rw [spec (cell S U v) (filter_subset ..),spec U subset_rfl]
    simp only [probe,w,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,centered,
      mul_sub,sum_sub_distrib,indicator,mul_ite,mul_one,←sum_mul]
    rw [mul_comm (density S:ℂ)]
    congr 1
    rw [←sum_subset (subset_univ (cell S U v)) (fun x _ out => by
      by_cases a : v.1*x+v.2∈S
      · have b : x∉U := fun h=>out (mem_filter.mpr ⟨h,a⟩); simp [a,b]
      · simp [a])]
    exact sum_congr rfl (fun x hx=>by obtain ⟨b,a⟩ := mem_filter.mp hx; simp [a,b])
  have wn (ξ) : energy (w ξ)≤(U.card:ℝ)*J.card^2 := by
    have ub (x) : ‖q ξ x‖≤J.card := (norm_sum_le ..).trans (by simp [AddChar.norm_apply])
    dsimp only [energy,w]
    simp only [apply_ite,ite_pow,norm_zero,zero_pow (by decide : 2≠0),←sum_filter,filter_mem_eq_inter,univ_inter]
    simpa using sum_le_sum (s:=U) (fun x _=>pow_le_pow_left₀ (norm_nonneg _) (ub x) 2)
  exact ⟨w,err,wn⟩

/-- All prescribed Fourier coefficients of the union of tagged source pieces
can be compared to those of the full tagged reference with the original
source density. Every tag uses the same invertible affine source sample. -/
theorem masked {ι : Type*} (S U : Finset (ZMod p)) (J : Finset ι) (label : ι→ZMod p→ZMod p)
    (inj : Set.InjOn (fun z : ι×ZMod p=>label z.1 z.2) (↑(J ×ˢ U) : Set (ι×ZMod p)))
    (K : Finset (ZMod p)) : ∃v : FieldPair p, v.1≠0 ∧
      ((p:ℝ)-1)*(∑ξ∈K,‖dft (indicator (tagged J label (cell S U v))) ξ-
        (density S:ℂ)*dft (indicator (tagged J label U)) ξ‖^2)≤
      (S.card:ℝ)*K.card*J.card^2*U.card := by
  obtain ⟨w,err,wn⟩ := mask_weights S U J label inj
  obtain ⟨v,vn,small⟩ := select K w (centered S) (centered_sum S)
  refine ⟨v,vn,?_⟩
  simp only [err] at small
  have ww := sum_le_sum (s:=K) (fun ξ _=>wn ξ)
  simp only [sum_const,nsmul_eq_mul] at ww
  apply small.trans
  have cmp := mul_le_mul (centered_energy S) ww (sum_nonneg (fun i _=>sum_nonneg (fun _ _=>sq_nonneg _)))
    (Nat.cast_nonneg S.card)
  convert cmp using 1; ring

/-- Any finite family of mask, frequency tests can be imposed with the same
invertible affine map, including simultaneous endpoint and midpoint masks. -/
theorem many_masks {ι κ : Type*} (S : Finset (ZMod p)) (J : Finset ι) (label : ι→ZMod p→ZMod p)
    (I : Finset κ) (U : κ→Finset (ZMod p)) (ξ : κ→ZMod p)
    (inj : ∀i,Set.InjOn (fun z : ι×ZMod p=>label z.1 z.2) (↑(J ×ˢ U i) : Set (ι×ZMod p))) :
    ∃v : FieldPair p,v.1≠0 ∧ ((p:ℝ)-1)*(∑i∈I,‖dft (indicator (tagged J label (cell S (U i) v))) (ξ i)-
      (density S:ℂ)*dft (indicator (tagged J label (U i))) (ξ i)‖^2) ≤
      (S.card:ℝ)*J.card^2*(∑i∈I,((U i).card:ℝ)) := by
  choose w err wn using fun i=>mask_weights S (U i) J label (inj i)
  obtain ⟨v,vn,res⟩ := select I (fun i=>w i (ξ i)) (centered S) (centered_sum S)
  refine ⟨v,vn,?_⟩
  simp_rw [err] at res
  apply res.trans
  have b := sum_le_sum (s:=I) (fun i _=>wn i (ξ i))
  rw [←sum_mul] at b
  have le := mul_le_mul (centered_energy S) b (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)))
    (Nat.cast_nonneg S.card)
  convert le using 1; ring

end Erdos142AffineComparison
