import Erdos142ShapeSpectrum
import Erdos142BipartiteTransport

/-! Choosing one short arithmetic progression of centers simultaneously
for a family of affine transports. -/
noncomputable section
namespace Erdos142ProgressionCenters
open Finset Erdos142FourierPairs Erdos142AffineComparison
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- Center set cut out by one invertible affine coordinate. For interval
I this is a single arithmetic progression of the same length. -/
def centers (I : Finset (ZMod p)) (v : FieldPair p) : Finset (ZMod p) :=
  univ.filter (fun x=>v.1*x+v.2∈I)

/-- One progression, chosen from all affine images of the prescribed I,
approximately samples every member of the family in aggregate squared error. -/
theorem sample {ι : Type*} (J : Finset ι) (D : ι→Finset (ZMod p)) (I : Finset (ZMod p)) :
    ∃v : FieldPair p,v.1≠0 ∧ ((p:ℝ)-1)*
      (∑j∈J,(((D j∩centers I v).card:ℝ)-density I*(D j).card)^2) ≤
      I.card*∑j∈J,((D j).card:ℝ) := by
  have obs (j:ι) (v:FieldPair p) :
      probe (centered I) (indicator (D j)) v=
        (((((D j∩centers I v).card:ℝ)-density I*(D j).card):ℝ):ℂ) := by
    have eq : (D j).filter (fun x=>v.1*x+v.2∈I)=D j∩centers I v := by ext; simp [centers]
    simp only [probe,centered,indicator,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
      univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,eq,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  obtain ⟨v,nz,h⟩ := select J (fun j=>indicator (D j)) (centered I) (centered_sum I)
  refine ⟨v,nz,?_⟩
  simp only [obs,Complex.norm_real,Real.norm_eq_abs,sq_abs,energy_indicator] at h
  exact h.trans (mul_le_mul_of_nonneg_right (centered_energy I) (by positivity))

/-- Affine center of an oriented pair linked with multiplier g. -/
def origin (g x y : ZMod p) := (y-g*x)/(1-g)

def leftSet (S : Finset (ZMod p)) (g x : ZMod p) := S.image (origin g x)
def rightSet (S : Finset (ZMod p)) (g y : ZMod p) := S.image (fun x=>origin g x y)

theorem left_inj (g x : ZMod p) (gone : g≠1) : Function.Injective (origin g x) := by
  intro y z eq
  exact sub_left_inj.mp ((div_left_inj₀ (sub_ne_zero.mpr gone.symm)).mp eq)

theorem right_inj (g y : ZMod p) (gn : g≠0) (gone : g≠1) :
    Function.Injective (fun x=>origin g x y) := by
  intro x z eq
  exact mul_left_cancel₀ gn (sub_right_inj.mp ((div_left_inj₀ (sub_ne_zero.mpr gone.symm)).mp eq))

/-- All incoming and outgoing degree errors for all requested multipliers
share one progression of centers. The roles are measured on the original
set S at its full cardinality. -/
theorem pair_degrees (S G I : Finset (ZMod p))
    (multipliers : ∀g∈G,g≠0 ∧ g≠1) :
    ∃v : FieldPair p,v.1≠0 ∧ ((p:ℝ)-1)*(∑g∈G,∑x∈S,
      (((((leftSet S g x)∩centers I v).card:ℝ)-density I*S.card)^2+
      ((((rightSet S g x)∩centers I v).card:ℝ)-density I*S.card)^2)) ≤
      2*I.card*G.card*(S.card:ℝ)^2 := by
  let D (j:(ZMod p×ZMod p)×Bool) := if j.2 then leftSet S j.1.1 j.1.2 else rightSet S j.1.1 j.1.2
  obtain ⟨v,nz,h⟩ := sample ((G×ˢS)×ˢuniv) D I
  refine ⟨v,nz,?_⟩
  have lc (g) (hg:g∈G) (x:ZMod p) : (leftSet S g x).card=S.card :=
    card_image_of_injective _ (left_inj g x (multipliers g hg).2)
  have rc (g) (hg:g∈G) (x:ZMod p) : (rightSet S g x).card=S.card :=
    card_image_of_injective _ (right_inj g x (multipliers g hg).1 (multipliers g hg).2)
  simp only [sum_product,Fintype.sum_bool,D,Bool.false_eq_true,ite_false,ite_true] at h
  have L : (∑g∈G,∑x∈S,
      (((((leftSet S g x)∩centers I v).card:ℝ)-density I*(leftSet S g x).card)^2+
      ((((rightSet S g x)∩centers I v).card:ℝ)-density I*(rightSet S g x).card)^2))=
      ∑g∈G,∑x∈S,(((((leftSet S g x)∩centers I v).card:ℝ)-density I*S.card)^2+
        ((((rightSet S g x)∩centers I v).card:ℝ)-density I*S.card)^2) := by
    apply sum_congr rfl
    intro g hg
    exact sum_congr rfl (fun x _=>by rw [lc g hg,rc g hg])
  have R : (∑g∈G,∑x∈S,(((leftSet S g x).card:ℝ)+(rightSet S g x).card))=2*G.card*(S.card:ℝ)^2 := by
    calc
      _ = ∑_g∈G,∑_x∈S,((S.card:ℝ)+S.card) := by
        apply sum_congr rfl
        intro g hg
        exact sum_congr rfl (fun x _=>by rw [rc g hg,lc g hg])
      _ = _ := by simp; ring
  rw [L,R] at h
  exact h.trans_eq (by ring)

theorem centers_image (I : Finset (ZMod p)) (v : FieldPair p) (nz : v.1≠0) :
    centers I v=I.image (fun i=>(i-v.2)/v.1) := by
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨_,(mem_filter.mp hx).2,by field_simp; ring⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rwa [show v.1*((i-v.2)/v.1)+v.2=i by field_simp; ring]

omit [Fact p.Prime] in
private theorem counted (S C : Finset (ZMod p)) (f : ZMod p→ZMod p) (inj : Function.Injective f) :
    (∑x:S,(if f x∈C then 1 else 0:ℝ))=((S.image f∩C).card:ℝ) := by
  rw [sum_coe_sort S (fun x=>(if f x∈C then 1 else 0:ℝ)),sum_boole]
  have eq : (S.filter (fun x=>f x∈C)).image f=S.image f∩C := by ext; simp; grind
  rw [←eq,card_image_of_injective _ inj]

/-- At most m unsupported points for each requested multiplier, with one
common center progression. Taking m at least ε|S| needs |I| roughly
8|G|/(ε² density(S)). -/
theorem permutations (S G I : Finset (ZMod p)) (sn : S.Nonempty) (ip : I.Nonempty)
    (multipliers : ∀g∈G,g≠0 ∧ g≠1) {m : ℕ}
    (budget : 8*G.card*S.card*p ≤ m^2*I.card) :
    ∃v : FieldPair p,v.1≠0 ∧ ∀g∈G,∃σ : Equiv.Perm S,
      (univ.filter (fun x:S=>origin g x (σ x)∉centers I v)).card ≤ m := by
  obtain ⟨v,nz,total⟩ := pair_degrees S G I multipliers
  refine ⟨v,nz,?_⟩
  intro g hg
  let C := centers I v
  let D := density I*S.card
  let L (a x:ZMod p) := (((leftSet S a x)∩C).card:ℝ)-D
  let R (a x:ZMod p) := (((rightSet S a x)∩C).card:ℝ)-D
  let E (a:ZMod p) := ∑x∈S,((L a x)^2+(R a x)^2)
  have posI : (0:ℝ)<I.card := by exact_mod_cast ip.card_pos
  have posS : (0:ℝ)<S.card := by exact_mod_cast sn.card_pos
  have pr : (2:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).two_le
  have dp : 0<D := by dsimp [D,density]; positivity
  have one := single_le_sum (s:=G) (f:=E) (fun a _=>sum_nonneg (fun x _=>add_nonneg (sq_nonneg _) (sq_nonneg _))) hg
  change ((p:ℝ)-1)*(∑a∈G,E a)≤_ at total
  have bd := (mul_le_mul_of_nonneg_left one (show (0:ℝ)≤p-1 by linarith)).trans total
  have cost : 8*(G.card:ℝ)*S.card*p≤(m:ℝ)^2*I.card := by exact_mod_cast budget
  have key : 2*(S.card:ℝ)*E g≤((m:ℝ)*D)^2 := by
    apply (mul_le_mul_iff_of_pos_right (show (0:ℝ)<p^2 by positivity)).mp
    have dform : D*p=I.card*S.card := by dsimp [D,density]; field_simp
    have en : 0≤E g := sum_nonneg (fun x _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
    have b1 := mul_le_mul_of_nonneg_left bd (show 0≤4*(S.card:ℝ)*p by positivity)
    have b2 := mul_le_mul_of_nonneg_right cost (show 0≤(I.card:ℝ)*S.card^2 by positivity)
    have b3 := mul_nonneg (sub_nonneg.mpr pr) (show 0≤2*(S.card:ℝ)*p*E g by positivity)
    nlinarith only [b1,b2,b3,congrArg (fun t:ℝ=>((m:ℝ)*t)^2) dform]
  let w (x y:S) := if origin g x y∈C then (1:ℝ) else 0
  have row (x:S) : (∑y:S,w x y)-D=L g x := by
    rw [show (∑y:S,w x y)=((leftSet S g x∩C).card:ℝ) from counted S C _ (left_inj g x (multipliers g hg).2)]
  have col (y:S) : (∑x:S,w x y)-D=R g y := by
    rw [show (∑x:S,w x y)=((rightSet S g y∩C).card:ℝ) from counted S C _ (right_inj g y (multipliers g hg).1 (multipliers g hg).2)]
  obtain ⟨σ,ok⟩ := Erdos142BipartiteTransport.permutation_sq w (fun x y=>by dsimp [w]; split_ifs <;> norm_num)
    dp (m:=m) (by
      simp_rw [row,col]
      rw [sum_coe_sort S (fun x=>(L g x)^2),sum_coe_sort S (fun y=>(R g y)^2),←sum_add_distrib]
      simpa only [Fintype.card_coe] using key)
  refine ⟨σ,?_⟩
  convert ok using 2
  ext x
  by_cases h : origin g x (σ x)∈C <;> simp [w,h,C] at *

end Erdos142ProgressionCenters
