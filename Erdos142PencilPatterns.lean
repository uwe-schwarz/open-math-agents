import Erdos142IntersectionMoments

/-! The contribution of three coordinate masks to a progression in a product
of copies of a cap. Only their triple intersection affects the normalized count. -/
noncomputable section
namespace Erdos142PencilPatterns
open Finset Erdos142IntersectionMoments
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Relative to uniform measure on the prime field. -/
def weight (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  if x∈A then (p:ℝ)/A.card else 0

def midpoint (x z : ZMod p) := (x+z)/2

private theorem weight_sum (A : Finset (ZMod p)) (ha : A.Nonempty) :
    (∑x,weight A x)=(p:ℝ) := by
  have n : (A.card:ℝ)≠0 := by exact_mod_cast ha.card_pos.ne'
  simp [weight]; field_simp

private theorem middle_sum (A : Finset (ZMod p)) (ha : A.Nonempty) (h2 : (2:ZMod p)≠0)
    (x : ZMod p) : (∑z,weight A (midpoint x z))=(p:ℝ) := by
  simpa only [midpoint,div_eq_mul_inv,Equiv.trans_apply,Equiv.coe_addLeft,Equiv.mulRight₀_apply] using
    (Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.mulRight₀ (2:ZMod p)⁻¹ (inv_ne_zero h2)))
      (weight A)).trans (weight_sum _ ha)

private theorem endpoint (A : Finset (ZMod p)) (h2 : (2:ZMod p)≠0)
    (free : ∀ x∈A,∀ y∈A,∀ z∈A,x+z=y+y → x=y) :
    (∑x,∑z,weight A x*weight A (midpoint x z)*weight A z) =
      (A.card:ℝ)*((p:ℝ)/A.card)^3 := by
  have eq_mid (x : ZMod p) : midpoint x x=x := by
    unfold midpoint; field_simp; ring
  have per (x z : ZMod p) : weight A x*weight A (midpoint x z)*weight A z =
        if z=x then (if x∈A then ((p:ℝ)/A.card)^3 else 0) else 0 := by
    by_cases same : z=x
    · subst z; by_cases hx : x∈A <;> simp [weight,eq_mid,hx,pow_succ]
    · by_cases hx : x∈A <;> by_cases hz : z∈A <;> by_cases hm : midpoint x z∈A <;>
        simp [weight,same,hx,hz,hm]
      exfalso
      have rel : x+z=midpoint x z+midpoint x z := by unfold midpoint; field_simp; ring
      have eq := free x hx _ hm z hz rel
      rw [←eq] at rel
      exact same (add_left_cancel rel)
  simp [per]

private def mark (b : Bool) (A : Finset (ZMod p)) (x : ZMod p) : ℝ := if b then weight A x else 1

private theorem triple (A : Finset (ZMod p)) (ha : A.Nonempty) (h2 : (2:ZMod p)≠0)
    (free : ∀ x∈A,∀ y∈A,∀ z∈A,x+z=y+y → x=y) (i j k : Bool) :
    avg (fun w : ZMod p × ZMod p => mark i A w.1 * mark j A (midpoint w.1 w.2) * mark k A w.2)
      = if i && j && k then (p:ℝ)/A.card^2 else 1 := by
  have p0 : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have a0 : (A.card:ℝ)≠0 := by exact_mod_cast ha.card_pos.ne'
  have col (z : ZMod p) : (∑x,weight A (midpoint x z))=(p:ℝ) := by
    simpa only [midpoint,add_comm z] using middle_sum A ha h2 z
  have xy : (∑ x,∑ z,weight A (midpoint x z)*weight A z)=(p:ℝ)*p := by
    rw [sum_comm]; simp_rw [←sum_mul,col]; rw [←mul_sum,weight_sum A ha]
  cases i <;> cases j <;> cases k <;>
    simp only [avg,mark,Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,
      Nat.cast_mul,ite_true,ite_false,one_mul,mul_one,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,xy,endpoint A h2 free,middle_sum A ha h2,
      ←mul_sum,weight_sum A ha,sum_const,card_univ,nsmul_eq_mul,←sum_mul] <;>
    field_simp

/-- Testing a uniformly random physical vector AP on any prescribed tag triple.
With each tag fiber normalized to mean one, the suppression factor for a cap of
density α is exactly 1/(p α²) per coordinate common to all three fibers. -/
theorem normalized {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ZMod p))
    (ha : A.Nonempty) (h2 : (2:ZMod p)≠0)
    (free : ∀ x∈A,∀ y∈A,∀ z∈A,x+z=y+y → x=y)
    (J₀ J₁ J₂ : Finset ι) :
    avg (fun w : ι→ZMod p × ZMod p =>
      (∏ i∈J₀,weight A (w i).1)*(∏ i∈J₁,weight A (midpoint (w i).1 (w i).2))*
      (∏ i∈J₂,weight A (w i).2)) = ((p:ℝ)/A.card^2)^(J₀∩J₁∩J₂).card := by
  classical
  let z (i : ι) (w : ZMod p × ZMod p) := mark (decide (i∈J₀)) A w.1 *
    mark (decide (i∈J₁)) A (midpoint w.1 w.2) * mark (decide (i∈J₂)) A w.2
  have eq (w : ι→ZMod p × ZMod p) : (∏ i,z i (w i))=
      (∏ i∈J₀,weight A (w i).1)*(∏ i∈J₁,weight A (midpoint (w i).1 (w i).2))*
      (∏ i∈J₂,weight A (w i).2) := by simp only [z,prod_mul_distrib,mark,decide_eq_true_eq,Fintype.prod_ite_mem]
  rw [show (fun w : ι→ZMod p × ZMod p =>
      (∏ i∈J₀,weight A (w i).1)*(∏ i∈J₁,weight A (midpoint (w i).1 (w i).2))*
      (∏ i∈J₂,weight A (w i).2))=(fun w=>∏i,z i (w i)) from funext (fun i=>(eq i).symm)]
  have prod (f : ι→(ZMod p×ZMod p)→ℝ) :
      avg (fun w : ι→ZMod p×ZMod p=>∏i,f i (w i))=∏i,avg (f i) := by
    simp only [avg,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,Fintype.prod_sum]
  trans ∏i,avg (z i)
  · exact prod z
  have localform (i : ι) : avg (z i)=
      if i∈J₀∩J₁∩J₂ then (p:ℝ)/A.card^2 else 1 := by
    rw [show avg (z i)=_ from triple A ha h2 free (decide (i∈J₀)) (decide (i∈J₁)) (decide (i∈J₂))]
    simp [and_assoc]
  simp only [localform,Fintype.prod_ite_mem,prod_const]

/-- Scalar relative weight at a selected time in an arithmetic progression. -/
def atTime (A : Finset (ZMod p)) (j : ℕ) (w : ZMod p × ZMod p) :=
  weight A (w.1+(j:ZMod p)*w.2)

private theorem time_mean (A : Finset (ZMod p)) (ha : A.Nonempty) (j : ℕ) : avg (atTime A j)=1 := by
  have row (d : ZMod p) : (∑x,atTime A j (x,d))=(p:ℝ) :=
    (Equiv.sum_comp (Equiv.addRight ((j:ZMod p)*d)) (weight A)).trans (weight_sum A ha)
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  rw [sum_comm]; simp [row,ZMod.card,NeZero.ne (p:ℝ)]

private theorem times_all (A : Finset (ZMod p)) (ha : A.Nonempty) (k : ℕ) (hk : 0<k)
    (free : ∀x d : ZMod p,(∀j<k,x+(j:ZMod p)*d∈A) → d=0) :
    avg (fun w : ZMod p × ZMod p=>∏j∈range k,atTime A j w)=(p:ℝ)^(k-1)/(A.card:ℝ)^(k-1)/p := by
  have pw (x d : ZMod p) : (∏j∈range k,atTime A j (x,d))=
      if d=0 then (if x∈A then ((p:ℝ)/A.card)^k else 0) else 0 := by
    by_cases hd : d=0
    · subst d
      by_cases hx : x∈A <;> simp [atTime,weight,hx,hk.ne',div_pow]
    · simp only [hd,ite_false]
      have no : ¬∀j<k,x+(j:ZMod p)*d∈A := fun h=>hd (free x d h)
      push Not at no
      obtain ⟨j,hj,miss⟩ := no
      exact prod_eq_zero (mem_range.mpr hj) (by simp [atTime,weight,miss])
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,Nat.cast_mul,pw]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  have a0 : (A.card:ℝ)≠0 := by exact_mod_cast ha.card_pos.ne'
  have p0 : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one,pow_succ,div_pow]; field_simp

/-- A source coordinate is either shared by every tag or tested at most once.
In this case the normalized progression count is one scalar cap factor per
shared coordinate, for every progression length k≥2. -/
theorem all_lengths {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (ZMod p))
    (ha : A.Nonempty) (k : ℕ) (hk : 2≤k)
    (free : ∀x d : ZMod p,(∀j<k,x+(j:ZMod p)*d∈A) → d=0)
    (sites : ι→Finset ℕ) (shape : ∀i,sites i=range k ∨ (sites i).card≤1) :
    avg (fun w : ι → ZMod p × ZMod p => ∏i,∏j∈sites i,atTime A j (w i)) =
      ((p:ℝ)^(k-1)/(A.card:ℝ)^(k-1)/p)^
        (univ.filter (fun i=>sites i=range k)).card := by
  classical
  let f (i : ι) (v : ZMod p × ZMod p) := ∏j∈sites i,atTime A j v
  have prod : avg (fun w : ι → ZMod p × ZMod p => ∏i,f i (w i))=∏i,avg (f i) := by
    simp only [avg,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,Fintype.prod_sum]
  refine prod.trans ?_
  have each (i : ι) : avg (f i) = if sites i=range k then
      (p:ℝ)^(k-1)/(A.card:ℝ)^(k-1)/p else 1 := by
    by_cases h : sites i=range k
    · simpa only [f,h,ite_true] using times_all A ha k (by omega) free
    · simp only [h,ite_false]
      have small := (shape i).resolve_left h
      by_cases e : sites i=∅
      · simp [f,e,avg,NeZero.ne p]
      · have one : (sites i).card=1 := by have := (nonempty_iff_ne_empty.mpr e).card_pos; omega
        obtain ⟨j,eq⟩ := card_eq_one.mp one
        simpa only [f,eq,prod_singleton] using time_mean A ha j
  simp only [each,←prod_filter,prod_const]

end Erdos142PencilPatterns
