import Erdos142GeneralUpper
import Mathlib.Data.ZMod.Basic

/-! An upper bound on the fraction retained by any universal guard whose
midpoints always have a single label. Sample an affine copy of a short
interval and discard repeated labels. -/
noncomputable section
namespace Erdos142GuardDensity
open Finset Erdos142General
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private def line (i : ℕ) (z : ZMod p × ZMod p) := z.1+(i:ZMod p)*z.2

private theorem two_samples {i j : ℕ} (il : i<p) (jl : j<p) (ne : i≠j) :
    Function.Bijective (fun z : ZMod p × ZMod p => (line i z,line j z)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨a,d⟩ ⟨b,e⟩ eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change a+i*d=b+i*e at x
  change a+j*d=b+j*e at y
  have ij : (i:ZMod p)≠(j:ZMod p) := by
    intro h
    apply ne
    simpa only [ZMod.val_natCast_of_lt il,ZMod.val_natCast_of_lt jl] using congrArg ZMod.val h
  have eqd : d=e := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ij)
    linear_combination x-y
  exact Prod.ext (by rwa [eqd,add_right_cancel_iff] at x) eqd

/-- If every k-term progression in A starts with a pair from R, then the
number of such candidate pairs controls A by the short interval maximum. -/
theorem pair_bound {k : ℕ} (hk : 2≤k) (A : Finset (ZMod p))
    (R : ZMod p→ZMod p→Prop) [DecidableRel R] {m : ℕ}
    (cap : ∀x d:ZMod p,(∀j:ℕ,j<k→x+j*d∈A) → R x (x+d)) (small : m≤p) :
    m*p*A.card≤p^2*r k m+m^2*(∑x∈A,(A.filter (R x)).card) := by
  let V (z:ZMod p×ZMod p) := (range m).filter (fun i=>line i z∈A)
  let clean (z:ZMod p×ZMod p) := (V z).filter
    (fun i=>∀j∈V z,R (line i z) (line j z)→j=i)
  let col (i j:ℕ) (z:ZMod p×ZMod p) : ℕ :=
    if i≠j ∧ line i z∈A ∧ line j z∈A ∧ R (line i z) (line j z) then 1 else 0
  have localFree (z) : (clean z).card≤r k m := by
    apply le_r ((filter_subset ..).trans (filter_subset ..))
    intro a d hit
    have ok (j:ℕ) (hj:j<k) : line (a+j*d) z∈A := (mem_filter.mp (mem_filter.mp (hit j hj)).1).2
    have form (j:ℕ) : line (a+j*d) z=line a z+(j:ZMod p)*((d:ZMod p)*z.2) := by
      unfold line
      push_cast
      ring
    have e := cap (line a z) ((d:ZMod p)*z.2) (fun j hj => form j ▸ ok j hj)
    have xy : R (line (a+0*d) z) (line (a+1*d) z) := by
      rw [form 0,form 1]
      simpa using e
    have uniq := (mem_filter.mp (hit 0 (by omega))).2 _ (mem_filter.mp (hit 1 (by omega))).1 xy
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at uniq
    omega
  have loc (z) : (V z).card≤r k m+∑i∈range m,∑j∈range m,col i j z := by
    have one (i : ℕ) (hi:i∈range m) :
        (if i∈V z then 1 else 0:ℕ)≤(if i∈clean z then 1 else 0)+∑j∈range m,col i j z := by
      by_cases vi : i∈V z
      · by_cases ci : i∈clean z
        · simp [vi,ci]
        · have n : ¬(∀j∈V z,R (line i z) (line j z)→j=i) :=
            fun h=>ci (mem_filter.mpr ⟨vi,h⟩)
          push Not at n
          obtain ⟨j,vj,e,ne⟩ := n
          have c : col i j z=1 := ite_eq_left ⟨ne.symm,(mem_filter.mp vi).2,(mem_filter.mp vj).2,e⟩
          simpa only [ite_eq_left vi,ite_eq_right ci,zero_add,c] using
            (single_le_sum (fun j _=>Nat.zero_le (col i j z)) (mem_filter.mp vj).1)
      · simp [vi]
    have sum := sum_le_sum one
    have sv : (range m).filter (·∈V z)=V z := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
    have sc : (range m).filter (·∈clean z)=clean z := filter_mem_eq_inter.trans
      (inter_eq_right.mpr ((filter_subset ..).trans (filter_subset ..)))
    simp only [sum_add_distrib,sum_boole,sv,sc] at sum
    exact sum.trans (Nat.add_le_add_right (localFree z) _)
  have total (i:ℕ) : ∑z:ZMod p×ZMod p,(if line i z∈A then 1 else 0:ℕ)=p*A.card := by
    rw [Fintype.sum_prod_type_right]
    have eq (d : ZMod p) : (∑a:ZMod p,(if line i (a,d)∈A then 1 else 0 : ℕ))=A.card := by
      let f (x:ZMod p) : ℕ := if x∈A then 1 else 0
      calc
        _ = ∑a:ZMod p,f ((Equiv.addRight ((i:ZMod p)*d)) a) := by
          apply sum_congr rfl
          intro a _
          change (if a + (i:ZMod p)*d∈A then 1 else 0:ℕ) = if a+(i:ZMod p)*d∈A then 1 else 0
          split_ifs <;> rfl
        _ = ∑a:ZMod p,f a := Equiv.sum_comp _ f
        _ = _ := by simp [f]
    simp [eq]
  have pairs (i:ℕ) (hi:i∈range m) (j:ℕ) (hj:j∈range m) :
      ∑z:ZMod p×ZMod p,col i j z≤∑x∈A,(A.filter (R x)).card := by
    by_cases eq : i=j
    · simp [eq,col]
    have bij := two_samples ((mem_range.mp hi).trans_le small) ((mem_range.mp hj).trans_le small) eq
    let w (v:ZMod p × ZMod p) : ℕ := if v.1∈A ∧ v.2∈A ∧ R v.1 v.2 then 1 else 0
    have tr := Equiv.sum_comp (Equiv.ofBijective _ bij) w
    have id (z : ZMod p×ZMod p) : col i j z=w ((Equiv.ofBijective _ bij) z) := by simp [col,eq,w]
    simp_rw [id]
    rw [tr,Fintype.sum_prod_type]
    have inner (a:ZMod p) : (∑y:ZMod p,w (a,y)) = (if a∈A then (A.filter (R a)).card else 0) := by
      by_cases yes:a∈A
      · have ef : univ.filter (fun y=>y∈A ∧ R a y)=A.filter (R a) := by ext; simp
        rw [ite_eq_left yes,←ef,card_filter]
        apply sum_congr rfl
        intro y _
        simp [w,yes]
      · simp [w,yes]
    simp_rw [inner]
    simp
  have all := sum_le_sum (s:=univ) (fun z _=>loc z)
  have hit (z:ZMod p×ZMod p) : (V z).card=∑i∈range m,if line i z∈A then 1 else 0 := card_filter ..
  simp_rw [hit] at all
  rw [sum_comm] at all
  simp only [total,sum_const,card_range,nsmul_eq_mul,sum_add_distrib,card_univ,Fintype.card_prod,ZMod.card] at all
  have bd : (∑z:ZMod p×ZMod p,∑i∈range m,∑j∈range m,col i j z)≤m^2*(∑x∈A,(A.filter (R x)).card) := by
    rw [sum_comm]
    calc
      _ ≤ ∑_i∈range m,∑_j∈range m,(∑x∈A,(A.filter (R x)).card) := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        exact sum_le_sum (pairs i hi)
      _ = _ := by simp; ring
  rw [Nat.mul_assoc]
  exact all.trans (by nlinarith only [bd])

/-- If every midpoint triple is monochromatic and a color occupies at
most b sites, then the total size of the guard obeys a short-interval
extremal bound, for every m≤p. -/
theorem bound {ι : Type*} [DecidableEq ι] (A : Finset (ZMod p)) (color : ZMod p→ι)
    {b m : ℕ} (cap : ∀x∈A,∀y∈A,∀z∈A,x+z=y+y → color x=color y)
    (mass : ∀x∈A, (A.filter (fun y=>color y=color x)).card≤b) (small : m≤p) :
    m*p*A.card≤p^2*r 3 m+m^2*b*A.card := by
  let R (x y:ZMod p) := color y=color x
  have c (x d:ZMod p) (hit : ∀j:ℕ,j<3→x+j*d∈A) : R x (x+d) := by
    exact (cap x (by simpa using hit 0 (by decide)) (x+d) (by simpa using hit 1 (by decide))
      (x+2*d) (by simpa using hit 2 (by decide)) (by ring)).symm
  have h := pair_bound (by decide : 2≤3) A R c small
  have sm : (∑x∈A,(A.filter (R x)).card)≤A.card*b := (sum_le_sum mass).trans_eq (by simp)
  exact h.trans (by nlinarith only [Nat.mul_le_mul_left (m^2) sm])

/-- A largest label occupying at most a (2m)⁻¹ fraction of the field
forces the whole guard to have density at most twice the Roth density at m. -/
theorem half {ι : Type*} [DecidableEq ι] (A : Finset (ZMod p)) (color : ZMod p→ι)
    {b m : ℕ} (cap : ∀x∈A,∀y∈A,∀z∈A,x+z=y+y → color x=color y)
    (mass : ∀x∈A, (A.filter (fun y=>color y=color x)).card≤b)
    (small : m≤p) (thin : 2*m*b≤p) :
    m*A.card≤2*p*r 3 m := by
  have h := bound A color cap mass small
  have t := Nat.mul_le_mul_right (m*A.card) thin
  apply Nat.le_of_mul_le_mul_left _ (show 0<p from (Fact.out : p.Prime).pos)
  nlinarith only [h,t]

/-- The bound is uniform over all numbers of labels and all prime fields.
A divergent reciprocal largest-label density forces the guard density to vanish. -/
theorem sparse (ε : ℝ) (pos : 0<ε) : ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (ι : Type*) [DecidableEq ι] (A : Finset (ZMod p)) (color : ZMod p→ι) (b : ℕ),
    M≤p → 2*M*b≤p →
    (∀x∈A,∀y∈A,∀z∈A,x+z=y+y → color x=color y) →
    (∀x∈A, (A.filter (fun y=>color y=color x)).card≤b) →
    (A.card:ℝ)<ε*p := by
  let M := ack (4*3+1) (3+⌈1/(ε/2)⌉₊)
  have hm : 0<M := ack_pos _ _
  have rlt := density_lt_of_ack (k:=3) (N:=M) (by decide) (show 0<ε/2 by linarith) (by rfl)
  refine ⟨M,?_⟩
  intro p hp ι _ A color b small thin cap mass
  have h := half A color cap mass small thin
  have realh : (M:ℝ)*A.card≤2*p*r 3 M := by exact_mod_cast h
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have hmm : (0:ℝ)<M := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_left (a:=(M:ℝ)) _ (le_of_lt hmm)
  nlinarith only [realh,mul_lt_mul_of_pos_left rlt (show (0:ℝ)<2*p by positivity)]

end Erdos142GuardDensity
