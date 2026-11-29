import Erdos142AffineComparison

/-! Mixing for two consecutive middle sites of a four-point affine geometric
progression. Relative to the first middle site the other coordinates satisfy
`z = y - y²/x`. Inverting the first coordinate gives a family of affine maps. -/
noncomputable section
namespace Erdos142GeometricFour
open Finset Erdos142AffineComparison Erdos142FourierPairs
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

def motion (y w : ZMod p) := y-y^2*w

def ratio (t : FieldPair p) := t.1/t.2

def quotient (t : FieldPair p) : FieldPair p :=
  ((ratio t)^2,t.1*(1-ratio t))

theorem quotient_motion (u v w : ZMod p) (vn : v≠0) :
    motion u w=(quotient (u,v)).1*motion v w+(quotient (u,v)).2 := by
  dsimp [motion,quotient,ratio]
  field_simp
  ring

/-- Off the diagonal, the quotient of two maps in this family determines
their two labels up to at most two choices. -/
theorem quotient_fiber (Y : Finset (ZMod p)) (yn : 0∉Y) (v : FieldPair p) :
    (Y.offDiag.filter (fun t=>quotient t=v)).card≤2 := by
  classical
  let F := Y.offDiag.filter (fun t=>quotient t=v)
  have facts (t : FieldPair p) (ht : t∈F) :
      t.1≠0 ∧ t.2≠0 ∧ ratio t≠0 ∧ ratio t≠1 ∧
      (ratio t)^2=v.1 ∧ t.1*(1-ratio t)=v.2 := by
    obtain ⟨mem,eq⟩ := mem_filter.mp ht
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp mem
    have an : t.1≠0 := fun h=>yn (h ▸ a)
    have bn : t.2≠0 := fun h=>yn (h ▸ b)
    exact ⟨an,bn,div_ne_zero an bn,fun e=>ne ((div_eq_one_iff_eq bn).mp e),
      congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have inj : Set.InjOn ratio (F : Set (FieldPair p)) := by
    intro x hx y hy eq
    obtain ⟨_,xn,xr,xo,_,xx⟩ := facts x hx
    obtain ⟨_,yn',_,_,_,yy⟩ := facts y hy
    rw [←eq] at yy
    have first := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm xo)) (xx.trans yy.symm)
    apply Prod.ext first
    have ex := (div_eq_iff xn).mp (rfl : x.1/x.2=ratio x)
    have ey := (div_eq_iff yn').mp (eq.symm : y.1/y.2=ratio x)
    exact mul_left_cancel₀ xr (ex.symm.trans (first.trans ey))
  change F.card≤2
  by_cases empty : F.Nonempty
  · obtain ⟨t,ht⟩ := empty
    let r := ratio t
    have sub : F.image ratio⊆{r,-r} := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      have eq := (facts s hs).2.2.2.2.1.trans (facts t ht).2.2.2.2.1.symm
      simpa [r,eq_or_ne, sq_eq_sq_iff_eq_or_eq_neg] using
        (sq_eq_sq_iff_eq_or_eq_neg.mp eq)
    rw [←card_image_of_injOn inj]
    exact (card_le_card sub).trans (card_le_two)
  · simp [not_nonempty_iff_eq_empty.mp empty]

private theorem correlation_real (f : ZMod p→ℝ) (v : FieldPair p) :
    ‖probe (fun x=>(f x:ℂ)) (fun x=>(f x:ℂ)) v‖ =
      |∑w:ZMod p,f w*f (v.1*w+v.2)| := by
  change ‖∑x:ZMod p,(f x:ℂ)*(f (v.1*x+v.2):ℂ)‖=_
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]

private theorem correlate (f : ZMod p→ℝ) (u v : ZMod p) (vn : v≠0) :
    (∑w:ZMod p,f (motion u w)*f (motion v w)) =
      ∑t:ZMod p,f t*f ((quotient (u,v)).1*t+(quotient (u,v)).2) := by
  let e : ZMod p≃ZMod p := {
    toFun := motion v
    invFun := fun t=>(v-t)/v^2
    left_inv := fun w=>by dsimp [motion]; field_simp; ring
    right_inv := fun t=>by dsimp [motion]; field_simp; ring }
  have h := e.sum_comp (fun t=>f t*f ((quotient (u,v)).1*t+(quotient (u,v)).2))
  convert h using 1
  apply sum_congr rfl
  intro w _
  rw [quotient_motion u v w vn]
  exact mul_comm _ _

theorem motion_square (Y : Finset (ZMod p)) (yn : 0∉Y) (f : ZMod p→ℝ)
    :
    (∑w:ZMod p,(∑y∈Y,f (motion y w))^2) ≤
      (Y.card:ℝ)*(∑w,f w^2)+
        2*∑v:FieldPair p,‖probe (fun x=>(f x:ℂ)) (fun x=>(f x:ℂ)) v‖ := by
  let B (u v : ZMod p) := ∑w:ZMod p,f (motion u w)*f (motion v w)
  let k (v : FieldPair p) := ‖probe (fun x=>(f x:ℂ)) (fun x=>(f x:ℂ)) v‖
  have ds (u : ZMod p) (hu : u∈Y) : B u u=∑w,f w^2 := by
    have un : u≠0 := fun h=>yn (h ▸ hu)
    dsimp only [B]
    rw [correlate f u u un]
    simp [quotient,ratio,un,pow_two]
  have es (z : FieldPair p) (hz : z∈Y.offDiag) : B z.1 z.2≤k (quotient z) := by
    have vn : z.2≠0 := fun h=>yn (h ▸ (mem_offDiag.mp hz).2.1)
    dsimp only [k,B]
    rw [correlate f _ _ vn,correlation_real]
    exact le_abs_self _
  have off : (∑z∈Y.offDiag,k (quotient z))≤2*∑v:FieldPair p,k v := by
    rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=quotient) (fun _ _=>mem_univ _) (fun z=>k (quotient z)),mul_sum]
    apply sum_le_sum
    intro v _
    calc
      _ = ((Y.offDiag.filter (fun t=>quotient t=v)).card:ℝ)*k v := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_congr rfl (fun z hz=>by rw [(mem_filter.mp hz).2])
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast quotient_fiber Y yn v) (norm_nonneg _)
  calc
    _ = ∑u∈Y,∑v∈Y,B u v := by
      simp only [B,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      simp only [mul_comm]
    _ = (∑u∈Y,B u u)+(∑z∈Y.offDiag,B z.1 z.2) := by
      rw [←sum_product' Y Y B]
      rw [←diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    _ ≤ _ := by
      have d : (∑u∈Y,B u u)=(Y.card:ℝ)*(∑w,f w^2) := by simp [sum_congr rfl ds]
      rw [d]
      exact add_le_add_right ((sum_le_sum es).trans off) _

/-- A centered bounded test on the third coordinate enjoys a power saving
against independently restricted first and second coordinates. The exact bound
is O(p^(7/2)) on the squared unnormalized discrepancy for indicators. -/
theorem centered_mixing (X Y : Finset (ZMod p)) (yn : 0∉Y) (f : ZMod p→ℝ)
    (zero : ∑w,f w=0) :
    (∑w∈X,∑y∈Y,f (motion y w))^2 ≤
      X.card*(Y.card+2*(p:ℝ)*Real.sqrt p)*(∑w,f w^2) := by
  let E : ℝ := ∑w,f w^2
  let k (v : FieldPair p) := ‖probe (fun x=>(f x:ℂ)) (fun x=>(f x:ℂ)) v‖
  let K : ℝ := ∑v,k v
  have v := variance (fun x=>(f x:ℂ)) (fun x=>(f x:ℂ)) (by simp [←Complex.ofReal_sum,zero])
  have en : energy (fun x=>(f x:ℂ))=E := by simp [E,energy,Real.norm_eq_abs]
  have hsq : K^2≤(p:ℝ)^3*E^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=k)
    change K^2≤_ at h
    dsimp only [k] at h
    rw [v,en] at h
    simpa [FieldPair,ZMod.card,pow_succ,mul_assoc] using h
  have epos : 0≤E := sum_nonneg (fun _ _=>sq_nonneg _)
  have kpos : 0≤K := sum_nonneg (fun _ _=>norm_nonneg _)
  have pn : 0≤(p:ℝ) := by positivity
  have kb : K≤(p:ℝ)*Real.sqrt p*E := by
    apply (sq_le_sq₀ kpos (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt pn]
    nlinarith only [hsq]
  have a := sq_sum_le_card_mul_sum_sq (s:=X) (f:=fun w=>∑y∈Y,f (motion y w))
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ X)
    (f:=fun w=>(∑y∈Y,f (motion y w))^2) (fun _ _ _=>sq_nonneg _)
  have c := motion_square Y yn f
  change _≤(Y.card:ℝ)*E+2*K at c
  calc
    _ ≤ _ := a
    _ ≤ (X.card:ℝ)*((Y.card:ℝ)*E+2*K) := mul_le_mul_of_nonneg_left (b.trans c) (by positivity)
    _ ≤ _ := by
      have kk := mul_le_mul_of_nonneg_left kb (show (0:ℝ)≤2*X.card by positivity)
      change _≤_*E
      linarith only [kk]

/-- The mixing bound written directly for finite hit counts. The first set
here consists of the inverses of the first displacements. -/
theorem count_mixing (X Y Z : Finset (ZMod p)) (yn : 0∉Y) :
    ((((X×ˢY).filter (fun xy=>motion xy.2 xy.1∈Z)).card:ℝ)-
        X.card*Y.card*density Z)^2 ≤
      X.card*(Y.card+2*(p:ℝ)*Real.sqrt p)*Z.card := by
  let f (w:ZMod p) : ℝ := (if w∈Z then 1 else 0)-density Z
  have realf (w) : (f w:ℂ)=centered Z w := by
    by_cases hh : w∈Z <;> simp [hh,f,centered,indicator]
  have zero : ∑w,f w=0 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum,realf] using centered_sum Z
  have h := centered_mixing X Y yn f zero
  have count : (∑w∈X,∑y∈Y,f (motion y w))=
      (((X×ˢY).filter (fun xy=>motion xy.2 xy.1∈Z)).card:ℝ)-X.card*Y.card*density Z := by
    rw [←sum_product' X Y (fun w y=>f (motion y w))]
    simp [f,sum_sub_distrib,sum_boole,card_product,mul_assoc]
  have e : (∑w,f w^2)≤(Z.card:ℝ) := by
    have b := centered_energy Z
    unfold energy at b
    simp_rw [←realf] at b
    simpa using b
  rw [count] at h
  exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

/-- The four sites relative to their first middle position, with successive
displacements d, gd, g²d, are exactly those counted by the affine action. -/
theorem middle_identity (d g : ZMod p) (dn : d≠0) :
    motion (g*d) ((-d)⁻¹)=g*(1+g)*d := by
  dsimp [motion]
  field_simp
  ring

end Erdos142GeometricFour
