import Erdos142SparseSupersaturation
import Erdos142SumsetModel
import Erdos142LiftPacking

/-! Finite digit sets that preserve affine trajectories give a sparse
progression count even when the digits themselves contain progressions. -/
namespace Erdos142SparseDigit
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical

/-- A sequence of digits forming a modular progression has ordinary affine
lifts within the digit set. -/
def Rectifies (k b : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, ∀ u : ℕ→ℕ, (∀ j<k, u j∈S ∧ u j % b=(a+j*d)%b) →
    ∀ j, j+2<k → u j+u (j+2)=2*u (j+1)

/-- In a cap thickened by rectifying digits, every progression belongs to
one copy of the digit set. The exact count includes all internal copies. -/
theorem copies {k n b W : ℕ} (hk : 2≤k) (hb : 0<b)
    (A S : Finset ℕ) (fit : A⊆range n) (cap : APFree k A) (digits : S⊆range W)
    (distinct : Set.InjOn (fun u : ℕ => u % b) ↑S) (rect : Rectifies k b S) :
    ∃ B⊆range (b*n+W), B.card=A.card*S.card ∧
      (progressions k (b*n+W) B).card=A.card*(progressions k W S).card := by
  classical
  let pack (t : ℕ×ℕ) := b*t.1+t.2
  let B := (A ×ˢ S).image pack
  have inject {t t' : ℕ×ℕ} (ht : t∈ A ×ˢ S) (ht' : t'∈ A ×ˢ S) (eqn : pack t=pack t') : t=t' := by
    have eqr := congrArg (·%b) eqn
    simp only [pack,Nat.mul_add_mod_self_left] at eqr
    have low := distinct (mem_product.mp ht).2 (mem_product.mp ht').2 eqr
    change b*t.1+t.2=b*t'.1+t'.2 at eqn
    have e := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel (low ▸ eqn) : b*t.1=b*t'.1)
    exact Prod.ext e low
  have fits : B⊆range (b*n+W) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have h1 := mem_range.mp (fit (mem_product.mp ht).1)
    have h2 := mem_range.mp (digits (mem_product.mp ht).2)
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left b h1.le) h2)
  let E := progressions k W S
  let make (t : ℕ×(ℕ×ℕ)) := (b*t.1+t.2.1,t.2.2)
  have first (t : ℕ×ℕ) (ht : t∈E) : t.1∈S := by
    simpa using (mem_filter.mp ht).2.2 0 (mem_range.mpr (by omega))
  have equality : progressions k (b*n+W) B=(A ×ˢ E).image make := by
    ext w
    constructor
    · intro hw
      have hits (j) (hj : j<k) := (mem_filter.mp hw).2.2 j (mem_range.mpr hj)
      have pre (j : ℕ) : ∃t : ℕ×ℕ, j<k → t∈ A ×ˢ S ∧ pack t=w.1+j*w.2 := by
        by_cases hj : j<k
        · obtain ⟨t,ht,eqn⟩ := mem_image.mp (hits j hj)
          exact ⟨t,fun _=>⟨ht,eqn⟩⟩
        · exact ⟨(0,0),fun h=>(hj h).elim⟩
      choose t bound using pre
      let x (j : ℕ) := (t j).1
      let u (j : ℕ) := (t j).2
      have v (j) (hj : j<k) : b*x j+u j=w.1+j*w.2 := (bound j hj).2
      have hlow (j) (hj : j<k) : u j∈S := (mem_product.mp (bound j hj).1).2
      have low := rect w.1 w.2 u (fun j hj => ⟨hlow j hj,by
        have z := congrArg (·%b) (v j hj)
        simpa only [Nat.mul_add_mod_self_left] using z⟩)
      have high (j) (hj : j+2<k) : x j+x (j+2)=2*x (j+1) := by
        apply Nat.eq_of_mul_eq_mul_left hb
        have e0 := v j (by omega)
        have e1 := v (j+1) (by omega)
        have e2 := v (j+2) hj
        have z := low j hj
        nlinarith only [e0,e1,e2,z]
      have eqone := Erdos142SumsetModel.first_equal hk cap x
        (fun j hj=>(mem_product.mp (bound j hj).1).1) high
      have constant (j : ℕ) (hj : j<k) : x j=x 0 := by
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          rcases j with _|j
          · rfl
          rcases j with _|j
          · exact eqone.symm
          change x (j+2)=x 0
          have e := high j hj
          rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at e
          omega
      have e0 : b*x 0+u 0=w.1 := by simpa only [zero_mul,add_zero] using v 0 (by omega)
      have inS (j) (hj : j<k) : u 0+j*w.2∈S := by
        have z := v j hj
        rw [constant j hj,←e0] at z
        exact (show u j=u 0+j*w.2 by omega) ▸ hlow j hj
      have lt : u 0+w.2<W := mem_range.mp (digits (by simpa using inS 1 (by omega)))
      have edge : (u 0,w.2)∈E := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
          (mem_filter.mp hw).2.1,fun j hj => inS j (mem_range.mp hj)⟩
      exact mem_image.mpr ⟨(x 0,(u 0,w.2)),mem_product.mpr
        ⟨(mem_product.mp (bound 0 (by omega)).1).1,edge⟩,Prod.ext e0 rfl⟩
    · intro hw
      obtain ⟨⟨i,a,d⟩,ht,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,edge⟩ := mem_product.mp ht
      have hits (j : ℕ) (hj : j<k) : b*i+a+j*d∈B := by
        exact mem_image.mpr ⟨(i,a+j*d),mem_product.mpr ⟨hi,(mem_filter.mp edge).2.2 j
          (mem_range.mpr hj)⟩,by dsimp [pack]; omega⟩
      have start : b*i+a<b*n+W := mem_range.mp (fits (by simpa using hits 0 (by omega)))
      have small : d<W := mem_range.mp (mem_product.mp (mem_filter.mp edge).1).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr start,mem_range.mpr (by dsimp [make]; omega)⟩,
        (mem_filter.mp edge).2.1,fun j hj => hits j (mem_range.mp hj)⟩
  have inj : Set.InjOn make ↑(A ×ˢ E) := by
    rintro ⟨i,a,d⟩ ht ⟨l,c,e⟩ ht' eqn
    obtain ⟨hi,he⟩ := mem_product.mp ht
    obtain ⟨hl,hf⟩ := mem_product.mp ht'
    have eqstart := congrArg Prod.fst eqn
    have pairs := inject (t:=(i,a)) (t':=(l,c)) (mem_product.mpr ⟨hi,first _ he⟩)
      (mem_product.mpr ⟨hl,first _ hf⟩) eqstart
    have p : i=l := congrArg Prod.fst pairs
    have q : a=c := congrArg Prod.snd pairs
    have r : d=e := congrArg Prod.snd eqn
    cases p; cases q; cases r; rfl
  refine ⟨B,fits,?_,?_⟩
  · simp [B,card_image_of_injOn (show Set.InjOn pack ↑(A ×ˢ S) from fun _ h _ h' e=>inject h h' e)]
  · rw [equality,card_image_of_injOn inj,card_product]

open MeasureTheory Erdos142SyncPacking Erdos142LiftPacking

private theorem residue {T : Set ℝ} {M k b : ℕ} {H : ℝ} {ψ : ℝ→ℝ}
    (lift : Lift T M k H ψ) (hb : 0<b) (β : ℝ) (j : ℕ) (hit : point b β j∈T) :
    ((Erdos142LiftPacking.digit ψ b β j : ℕ) : ZMod b) =
      (⌊(b:ℝ)*M*β⌋ : ℤ)+(M:ZMod b)*j := by
  have phase := point_real b hb β j
  obtain ⟨z,eqn⟩ := Erdos142LiftPacking.real_congr lift (phase ▸ hit)
  rw [←phase] at eqn
  have e : (b:ℝ)*ψ (point b β j)=(b:ℝ)*M*β+((M*(j:ℤ)+b*z : ℤ):ℝ) := by
    rw [eqn]
    push_cast
    field_simp [show (b:ℝ)≠0 by exact_mod_cast hb.ne']
    ring
  have pos : 0≤(b:ℝ)*ψ (point b β j) := mul_nonneg (Nat.cast_nonneg _) (lift.bounds _ hit).1
  have floor : (Erdos142LiftPacking.digit ψ b β j:ℤ)=⌊(b:ℝ)*M*β⌋+(M*(j:ℤ)+b*z) := by
    unfold Erdos142LiftPacking.digit
    rw [Int.natCast_floor_eq_floor pos,e,Int.floor_add_intCast]
  have eqc := congrArg (fun t : ℤ => (t : ZMod b)) floor
  push_cast at eqc
  simpa using eqc

/-- Every bounded circle lift gives a finite alphabet with at least the
mask density, for each modulus coprime to its multiplier. -/
theorem grid {T : Set ℝ} {M k b : ℕ} {H : ℝ} {ψ : ℝ→ℝ}
    (hk : 2≤k) (hb : 0<b) (cop : M.Coprime b) (hm : MeasurableSet T)
    (hu : T⊆Set.Ico 0 1) (lift : Lift T M k H ψ) :
    ∃ S⊆range (b*⌈H⌉₊+1), volume.real T*b≤S.card ∧
      Set.InjOn (fun u : ℕ => u%b) ↑S ∧ Rectifies k b S := by
  classical
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨β,area⟩ := grid_alphabet_lower b T hm hu
  let U := gridAlphabet b T β
  let val (s : Fin b) := Erdos142LiftPacking.digit ψ b β s.val
  let S := U.image val
  let C : ZMod b := ⌊(b:ℝ)*M*β⌋
  have he (s : Fin b) (hs : s∈U) : (val s:ZMod b)=C+(M:ZMod b)*s.val :=
    residue lift hb β s.val (mem_filter.mp hs).2
  have unit := (ZMod.isUnit_iff_coprime M b).mpr cop
  have same {s t : Fin b} (hs : s∈U) (ht : t∈U)
      (eqn : val s%b=val t%b) : s=t := by
    have z := (ZMod.natCast_eq_natCast_iff' ..).mpr eqn
    rw [he s hs,he t ht] at z
    have z' := unit.mul_left_cancel (add_left_cancel z)
    have eqr := (ZMod.natCast_eq_natCast_iff' ..).mp z'
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt s.isLt,Nat.mod_eq_of_lt t.isLt] using eqr
  refine ⟨S,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    have e : val s≤b*⌈H⌉₊ := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_mul_of_nonneg_left ((lift.bounds _ (mem_filter.mp hs).2).2.trans (Nat.le_ceil H))
        (Nat.cast_nonneg _))
    exact mem_range.mpr (by omega)
  · change volume.real T*b≤((U.image val).card:ℝ)
    rw [card_image_of_injOn (show Set.InjOn val ↑U from
      fun _ h _ h' e => same h h' (congrArg (·%b) e))]
    exact area
  · intro y hy z hz eqn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact congrArg val (same hs ht eqn)
  · intro a d u pattern
    let inv : ZMod b := ↑(ZMod.unitOfCoprime M cop)⁻¹
    have inverse : (M:ZMod b)*inv=1 := by
      rw [←ZMod.coe_unitOfCoprime M cop]
      exact Units.mul_inv _
    let a' := (inv*((a:ZMod b)-C)).val
    let d' := (inv*(d:ZMod b)).val
    have eqr (j : ℕ) (hj : j<k) (s : Fin b) (hs : s∈U) (eqn : val s=u j) :
        (a'+j*d')%b=s.val := by
      have target : (u j : ZMod b)=(a+j*d:ℕ) :=
        (ZMod.natCast_eq_natCast_iff' ..).mpr (pattern j hj).2
      rw [←eqn,he s hs] at target
      push_cast at target
      have z : ((a'+j*d' : ℕ):ZMod b)=s.val := by
        apply unit.mul_left_cancel
        simp only [a',d',Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
        calc _ = ((M:ZMod b)*inv)*((a:ZMod b)-C+j*d) := by ring
             _ = _ := by rw [inverse,one_mul]; linear_combination target.symm
      simpa only [Nat.mod_eq_of_lt s.isLt] using (ZMod.natCast_eq_natCast_iff' ..).mp z
    have data (j) (hj : j<k) : point b β (a'+j*d')∈T ∧
        Erdos142LiftPacking.digit ψ b β (a'+j*d')=u j := by
      obtain ⟨s,hs,eqn⟩ := mem_image.mp (pattern j hj).1
      have z := eqr j hj s hs eqn
      have pointEq : point b β (a'+j*d')=point b β s.val := by
        simp only [point,z,Nat.mod_eq_of_lt s.isLt]
      exact ⟨pointEq ▸ (mem_filter.mp hs).2,by
        change ⌊(b:ℝ)*ψ (point b β (a'+j*d'))⌋₊=_
        rw [pointEq]; exact eqn⟩
    obtain ⟨z,formula⟩ := digit_row lift hk hb β a' d' (fun j hj=>(data j hj).1)
    intro j hj
    have f (i : ℕ) (hi : i<k) := formula i hi
    have e0 := f j (by omega)
    have e1 := f (j+1) (by omega)
    have e2 := f (j+2) hj
    rw [(data j (by omega)).2] at e0
    rw [(data (j+1) (by omega)).2] at e1
    rw [(data (j+2) hj).2] at e2
    push_cast at e1 e2
    have zz : (u j : ℤ)+u (j+2)=2*(u (j+1):ℤ) := by
      linear_combination e0+e2-2*e1
    exact_mod_cast zz

/-- At every source length the circle mask produces the stated density
of sites with a uniformly linear progression count. -/
theorem lift_inflate {T : Set ℝ} {M k b : ℕ} {H : ℝ} {ψ : ℝ→ℝ}
    (hk : 2≤k) (hb : 0<b) (cop : M.Coprime b) (hm : MeasurableSet T)
    (hu : T⊆Set.Ico 0 1) (lift : Lift T M k H ψ) (n : ℕ) :
    let W := b*⌈H⌉₊+1
    ∃ B⊆range (b*n+W), volume.real T*b*r k n≤B.card ∧
      (progressions k (b*n+W) B).card≤W^2*r k n := by
  obtain ⟨S,hS,area,distinct,rect⟩ := grid hk hb cop hm hu lift
  obtain ⟨A,hA,free,sz⟩ := r_spec (by omega : 0<k) n
  obtain ⟨B,fit,size,edges⟩ := copies hk hb A S hA free hS distinct rect
  refine ⟨B,fit,?_,?_⟩
  · rw [size,sz,Nat.cast_mul,mul_comm (r k n:ℝ)]
    exact mul_le_mul_of_nonneg_right area (Nat.cast_nonneg _)
  · rw [edges,sz,mul_comm]
    apply Nat.mul_le_mul_right
    have e := card_le_card (filter_subset
      (fun p : ℕ×ℕ => 0<p.2 ∧ ∀j∈range k, p.1+j*p.2∈S)
      (range (b*⌈H⌉₊+1) ×ˢ range (b*⌈H⌉₊+1)))
    simpa only [progressions,card_product,card_range,pow_two] using e

end Erdos142SparseDigit
