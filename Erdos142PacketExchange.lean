import Erdos142CompletionBlocks

/-! A fixed pattern cannot be inserted at many different positions if each
insertion can gain a site by deleting fewer old sites than it adds. -/
noncomputable section
namespace Erdos142PacketExchange
open Finset Erdos142General Erdos142CompletionShapes Erdos142CompletionBlocks
open scoped Classical

def sites {s} (q : Fin s→ℕ) (x : ℕ) := univ.image (fun a=>x+q a)

/-- Every inserted site is new. The compensating deletions may be anywhere
in the old set and may depend on the chosen position. -/
def starts {s} (k N : ℕ) (q : Fin s→ℕ) (A : Finset ℕ) :=
  (range N).filter (fun x=>sites q x⊆range N ∧ Disjoint (sites q x) A ∧
    ∃D⊆A,D.card<s ∧ APFree k ((A\D)∪sites q x))

set_option synthInstance.maxSize 8192 in
inductive Record (k m s : ℕ) where
  | clash (i j : Fin m) (a b : Fin s)
  | internal (i j w : Fin m) (a b z : Fin s) (p : Role k)
  | old (i j : Fin m) (a b : Fin s) (p : Role k)
  deriving Fintype, DecidableEq

def hit {k m s} (q : Fin s→ℕ) (A : Finset ℕ) (x : Fin m→ℕ) : Record k m s→Prop
  | .clash i j a b => i≠j ∧ x i+q a=x j+q b
  | .internal i j w a b z p => i≠j ∧
    left p*(x i+q a:ℕ)+right p*(x j+q b:ℕ)=scale p*(x w+q z:ℕ)
  | .old i j a b p => i≠j ∧ ∃y∈A,
    left p*(x i+q a:ℕ)+right p*(x j+q b:ℕ)=scale p*y

private theorem no_repeat {k m} {v : Cell k m} (sh : Shape v) (i j : Fin m) (ij : i≠j)
    {u c : ℤ} (un : u≠0) :
    ¬∀l : Letter k m,u*((v l i:ℤ)-v l j)=c := by
  intro all
  have eq := mul_left_cancel₀ un ((all .base).trans (all (.mark i)).symm)
  exact (sh.mark i j ij).ne eq

private theorem no_constant {k m s} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A)
    (q : Fin s→ℕ) (v : Cell k m) (sh : Shape v) (r : Record k m s) :
    ¬∀l,hit q A (v l) r := by
  intro all
  cases r with
  | clash i j a b =>
    have ij := (all .base).1
    apply no_repeat sh i j ij (u:=1) (c:=(q b:ℤ)-q a) (by decide)
    intro l
    have eq := (all l).2
    omega
  | internal i j w a b z p =>
    have ij := (all .base).1
    have coeff : scale p=left p+right p := by simp only [scale,left,right]; ring
    have eql (l) := (all l).2
    by_cases wi : w=i
    · subst w
      apply no_repeat sh i j ij (u:=right p)
        (c:=left p*q a+right p*q b-scale p*q z) (coefficients p).2.1
      intro l
      have e := eql l
      push_cast at e
      rw [coeff] at e ⊢
      linear_combination -e
    by_cases wj : w=j
    · subst w
      apply no_repeat sh i j ij (u:=left p)
        (c:=scale p*q z-left p*q a-right p*q b) (coefficients p).1
      intro l
      have e := eql l
      push_cast at e
      rw [coeff] at e ⊢
      linear_combination e
    let shift (n : Fin m) := if n=i then q a else if n=j then q b else q z
    apply no_constant_reason hk A cap _ (sh.translate shift) (.internal i j w p)
    intro l
    refine ⟨ij,wi,wj,?_⟩
    simpa [shift,wi,wj,ij.symm,Nat.add_comm] using eql l
  | old i j a b p =>
    have ij := (all .base).1
    let shift (n : Fin m) := if n=i then q a else q b
    apply no_constant_reason hk A cap _ (sh.translate shift) (.old i j p)
    intro l; obtain ⟨_,w,hw,eq⟩ := all l
    exact ⟨ij,w,hw,by simpa [shift,ij.symm,Nat.add_comm] using eq⟩

private theorem obstruction {k m s N} (hk : 3≤k) (q : Fin s→ℕ) (qi : Function.Injective q)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (large : r k N<A.card+m)
    (x : Fin m→ℕ) (safe : ∀i,x i∈starts k N q A) : ∃r : Record k m s,hit q A x r := by
  classical
  by_contra! clear
  let P (i : Fin m) := sites q (x i)
  have each (i) := (mem_filter.mp (safe i)).2
  choose D ds cost alone using fun i=>(each i).2.2
  let removed := univ.biUnion D
  let old := A\removed
  let added := univ.biUnion P
  have rs : removed⊆A := by
    intro w hw; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw; exact ds i hi
  have used {i j} (ij : i≠j) : Disjoint (P i) (P j) := by
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨a,_,ha⟩ := mem_image.mp zi
    obtain ⟨b,_,hb⟩ := mem_image.mp zj
    exact clear (.clash i j a b) ⟨ij,ha.trans hb.symm⟩
  have apart : Disjoint old added := by
    apply disjoint_left.mpr
    intro z zo za
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp za
    exact disjoint_left.mp (each i).2.1 hi (mem_sdiff.mp zo).1
  have enough : r k N<(old∪added).card := by
    have sz (i) : (P i).card=s := by
      have inj : Function.Injective (fun a=>x i+q a) := fun _ _ e=>qi (Nat.add_left_cancel e)
      simp only [P,sites,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have ad : added.card=m*s := by
      rw [show added=univ.biUnion P from rfl,card_biUnion (fun i _ j _ ij=>used ij)]
      simp [sz]
    have lost : removed.card+m ≤ m*s := by
      have bound := sum_le_sum (s:=univ) (fun i _=>show (D i).card+1 ≤ s from cost i)
      rw [sum_add_distrib] at bound
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at bound
      change (∑i,(D i).card)+m ≤ m*s at bound
      have low : removed.card≤∑i,(D i).card := card_biUnion_le
      omega
    have orig : old.card+removed.card=A.card := card_sdiff_add_card_eq_card rs
    rw [card_union_of_disjoint apart,ad]
    omega
  have inside : old∪added⊆range N := by
    intro z hz
    rcases mem_union.mp hz with o|a
    · exact fit (mem_sdiff.mp o).1
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp a; exact (each i).1 hi
  have notcap : ¬APFree k (old∪added) := fun free=>enough.not_ge (le_r inside free)
  simp only [APFree,not_forall] at notcap
  obtain ⟨a,d,row,dn⟩ := notcap
  let f (s : Fin k) := a+s.val*d
  have atSite (s : Fin k) : f s∈old ∨ ∃i u,x i+q u=f s := by
    rcases mem_union.mp (row s s.isLt) with old|added
    · exact Or.inl old
    · obtain ⟨i,_,hs⟩ := mem_biUnion.mp added
      obtain ⟨u,_,hu⟩ := mem_image.mp hs
      exact Or.inr ⟨i,u,hu⟩
  obtain ⟨b,i,u,bu⟩ : ∃b i u,x i+q u=f b := by
    by_contra! none
    apply dn (cap a d ?_)
    intro j hj
    rcases atSite ⟨j,hj⟩ with hold|⟨i,u,hu⟩
    · exact (mem_sdiff.mp hold).1
    · exact (none ⟨j,hj⟩ i u hu).elim
  obtain ⟨c,j,v,ij,cv⟩ : ∃c j v,i≠j ∧ x j+q v=f c := by
    by_contra! none
    apply dn (alone i a d ?_)
    intro l hl
    rcases atSite ⟨l,hl⟩ with hold|⟨j,v,hv⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hold).1,
        fun e=>(mem_sdiff.mp hold).2 (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)⟩)
    · have e : i=j := by by_contra ne; exact none ⟨l,hl⟩ j v ne hv
      subst j
      exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,hv⟩)
  have bc : b≠c := by
    intro e
    exact clear (.clash i j u v) ⟨ij,bu.trans ((congrArg f e).trans cv.symm)⟩
  have triple (b c : Fin k) (i j : Fin m) (u v : Fin s) (bc : b<c) (ij : i≠j)
      (bu : x i+q u=f b) (cv : x j+q v=f c) : False := by
    obtain ⟨l,ls,lt⟩ : ∃l : Fin k,l≠b ∧ l≠c := by
      have small : ({b,c}:Finset (Fin k)).card<k := (card_insert_le ..).trans_lt (by simp; omega)
      obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card (s:=({b,c}:Finset (Fin k)))
        (t:=univ) (by simpa using small)
      exact ⟨z,fun e=>out (by simp [e]),fun e=>out (by simp [e])⟩
    let p : Role k := ⟨(b,c,l),bc,ls.symm,lt.symm⟩
    have eq : left p*(x i+q u:ℕ)+right p*(x j+q v:ℕ)=scale p*(f l) := by
      rw [bu,cv]; exact interpolate p a d
    rcases atSite l with o|⟨w,z,hw⟩
    · exact clear (.old i j u v p) ⟨ij,f l,(mem_sdiff.mp o).1,eq⟩
    · exact clear (.internal i j w u v z p) ⟨ij,hw ▸ eq⟩
  rcases lt_or_gt_of_ne bc with order|order
  · exact triple b c i j u v order ij bu cv
  · exact triple c b j i v u order ij.symm cv bu

/-- The exponent and constant depend on the number of inserted sites, the
progression length and the additive deficit, uniformly over all patterns. -/
theorem sparse {k : ℕ} (hk : 3≤k) (s d : ℕ) :
    ∃e C : ℕ, 0<e ∧ 0<C ∧ ∀{N : ℕ} (q : Fin s→ℕ), Function.Injective q →
      ∀A : Finset ℕ,A⊆range N → APFree k A → r k N≤A.card+d →
        (starts k N q A).card^e≤C*(N+1)^(e-1) := by
  classical
  let m := d+1
  obtain ⟨t,ramsey⟩ := ramsey_dimension k m (Record k m s)
  obtain ⟨e,C,ep,cp,force⟩ := packed_forced k m hk t
  refine ⟨e,C,ep,cp,?_⟩
  intro N q qi A fit cap deficit
  by_contra! many
  let H := starts k N q A
  have large : r k N<A.card+m := by dsimp [m]; omega
  let obs := obstruction hk q qi A fit cap large
  obtain ⟨v,inside,shape,r,mono⟩ := ramsey H (force N H (filter_subset _ _) many)
    (fun x safe=>(obs x safe).choose)
  apply no_constant hk A cap q v shape r
  intro l; exact mono l ▸ (obs (v l) (inside l)).choose_spec

/-- This remains a negligible number of positions when normalized by the
size of the cap, uniformly in the offsets of the pattern. -/
theorem relative {k : ℕ} (hk : 3≤k) (s d L : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,∀q : Fin s→ℕ, Function.Injective q →
      ∀A : Finset ℕ,A⊆range N → APFree k A → r k N≤A.card+d →
        L*(starts k N q A).card≤A.card := by
  obtain ⟨e,C,ep,_,bound⟩ := sparse hk s d
  filter_upwards [relative_of_bound hk ep C d L] with N compare
  exact fun q qi A fit cap deficit=>compare _ _ deficit (bound q qi A fit cap deficit)

end Erdos142PacketExchange
