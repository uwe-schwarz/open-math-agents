import Erdos142GeneralPacking
import Mathlib.Combinatorics.HalesJewett

/-! Finite obstructions to adding several individually admissible sites, and
the arithmetic patterns which rule out a constant obstruction on a line. -/
noncomputable section
namespace Erdos142CompletionShapes
open Finset Erdos142General Combinatorics
open scoped Classical

abbrev Role (k : ℕ) := {p : Fin k × Fin k × Fin k //
  p.1 < p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

instance (k : ℕ) : Fintype (Role k) := Fintype.ofFinite _

def left {k} (p : Role k) : ℤ := (p.val.2.1.val:ℤ) - p.val.2.2.val
def right {k} (p : Role k) : ℤ := (p.val.2.2.val:ℤ) - p.val.1.val
def scale {k} (p : Role k) : ℤ := (p.val.2.1.val:ℤ) - p.val.1.val

theorem coefficients {k} (p : Role k) :
    left p ≠ 0 ∧ right p ≠ 0 ∧ 0 < scale p ∧
    (left p).natAbs ≤ k ∧ (right p).natAbs ≤ k := by
  obtain ⟨⟨s,t,l⟩,st,sl,tl⟩ := p
  simp only [left,right,scale]
  have st' : s.val<t.val := st
  have sl' : s.val≠l.val := fun e=>sl (Fin.ext e)
  have tl' : t.val≠l.val := fun e=>tl (Fin.ext e)
  have := s.isLt
  have := t.isLt
  have := l.isLt
  omega

inductive Reason (k m : ℕ) where
  | equal (i j : Fin m)
  | internal (i j w : Fin m) (p : Role k)
  | old (i j : Fin m) (p : Role k)
  deriving Fintype, DecidableEq

def holds {k m} (A : Finset ℕ) (x : Fin m→ℕ) : Reason k m→Prop
  | .equal i j => i≠j ∧ x i=x j
  | .internal i j w p => i≠j ∧ w≠i ∧ w≠j ∧
      left p*x i+right p*x j=scale p*x w
  | .old i j p => i≠j ∧ ∃a∈A,left p*x i+right p*x j=scale p*a

def addable (k N : ℕ) (A : Finset ℕ) :=
  (range N).filter (fun x=>x∉A ∧ APFree k (insert x A))

theorem interpolate {k} (p : Role k) (a d : ℕ) :
    left p*(a+p.val.1.val*d:ℕ)+right p*(a+p.val.2.1.val*d:ℕ)=
      scale p*(a+p.val.2.2.val*d:ℕ) := by
  simp only [left,right,scale,Nat.cast_add,Nat.cast_mul]
  ring

theorem obstruction {k m N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (large : r k N<A.card+m) (x : Fin m→ℕ)
    (safe : ∀i,x i∈addable k N A) : ∃c : Reason k m,holds A x c := by
  classical
  by_contra! clear
  let U := univ.image x
  have inj : Function.Injective x := fun i j e=>by
    by_contra ne; exact clear (.equal i j) ⟨ne,e⟩
  have source (i) := mem_filter.mp (safe i)
  have uf : U⊆range N := by
    intro u hu; obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact (source i).1
  have dis : Disjoint A U := by
    apply disjoint_left.mpr; intro u ua hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (source i).2.1 ua
  have together : APFree k (A∪U) := by
    intro a d row
    by_contra nz
    let f (s : Fin k) := a+s.val*d
    have fi : Function.Injective f := by
      intro s t e
      apply Fin.ext
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<d)
      exact Nat.add_left_cancel e
    have atSite (s : Fin k) : f s∈A ∨ f s∈U := mem_union.mp (row s s.isLt)
    obtain ⟨s,snew⟩ : ∃s : Fin k,f s∉A := by
      by_contra! all
      exact nz (cap a d (fun j hj=>all ⟨j,hj⟩))
    obtain ⟨i,_,hi⟩ := mem_image.mp ((atSite s).resolve_left snew)
    obtain ⟨t,tnew,ts⟩ : ∃t : Fin k,f t∉A ∧ t≠s := by
      by_contra! all
      apply nz ((source i).2.2 a d ?_)
      intro j hj
      let t : Fin k := ⟨j,hj⟩
      by_cases h : f t∈A
      · exact mem_insert_of_mem h
      · have e : t=s := all t h
        exact mem_insert.mpr (Or.inl ((congrArg f e).trans hi.symm))
    obtain ⟨j,_,hj⟩ := mem_image.mp ((atSite t).resolve_left tnew)
    have two (s t : Fin k) (i j : Fin m) (st : s<t) (hs : x i=f s) (ht : x j=f t) : False := by
      have ij : i≠j := fun e=>st.ne (fi (hs.symm.trans ((congrArg x e).trans ht)))
      obtain ⟨l,ls,lt⟩ : ∃l : Fin k,l≠s ∧ l≠t := by
        have small : ({s,t}:Finset (Fin k)).card<k := (card_insert_le ..).trans_lt (by simp; omega)
        obtain ⟨z,_,hout⟩ := exists_mem_notMem_of_card_lt_card (s:=({s,t}:Finset (Fin k)))
          (t:=univ) (by simpa using small)
        exact ⟨z,fun e=>hout (by simp [e]),fun e=>hout (by simp [e])⟩
      let p : Role k := ⟨(s,t,l),st,ls.symm,lt.symm⟩
      have eq : left p*x i+right p*x j=scale p*(f l) := by
        rw [hs,ht]; exact interpolate p a d
      rcases atSite l with old|added
      · exact clear (.old i j p) ⟨ij,f l,old,eq⟩
      · obtain ⟨w,_,hw⟩ := mem_image.mp added
        have wi : w≠i := fun e=>ls (fi (hw.symm.trans ((congrArg x e).trans hs)))
        have wj : w≠j := fun e=>lt (fi (hw.symm.trans ((congrArg x e).trans ht)))
        exact clear (.internal i j w p) ⟨ij,wi,wj,hw ▸ eq⟩
    rcases lt_or_gt_of_ne ts with e|e
    · exact two t s j i e hj hi
    · exact two s t i j e hi hj
  have count := le_r (union_subset fit uf) together
  rw [card_union_of_disjoint dis] at count
  have size : U.card=m := by simp [U,card_image_of_injective _ inj]
  omega

inductive Letter (k m : ℕ) where
  | base
  | mark (i : Fin m)
  | run (i j : Fin m) (p : Role k) (t : Fin k)
  deriving Fintype, DecidableEq

abbrev Cell (k m : ℕ) := Letter k m → Fin m → ℕ

/-- One coordinate block of the word construction. On a run, the specified
linear combination forms an increasing progression and all other entries
are constant. -/
structure Shape {k m : ℕ} (v : Cell k m) : Prop where
  mark : ∀i j, i≠j → (v .base i:ℤ)-v .base j <
    (v (.mark i) i:ℤ)-v (.mark i) j
  run : ∀i j, i≠j → ∀p, ∃a h : ℤ, 0<h ∧ ∀t : Fin k,
    left p*v (.run i j p t) i + right p*v (.run i j p t) j = a+t.val*h
  fixed : ∀i j w, w≠i → w≠j → ∀p (t u : Fin k),v (.run i j p t) w=v (.run i j p u) w

/-- Adding a fixed vector affects only the intercepts of the progressions. -/
theorem Shape.translate {k m} {v : Cell k m} (hv : Shape v) (b : Fin m→ℕ) :
    Shape (fun l i=>b i+v l i) := by
  constructor
  · intro i j ij
    push_cast
    linarith [hv.mark i j ij]
  · intro i j ij p
    obtain ⟨a,h,pos,all⟩ := hv.run i j ij p
    refine ⟨left p*b i+right p*b j+a,h,pos,fun t=>?_⟩
    push_cast
    linear_combination all t
  · intro i j w wi wj p t u; rw [hv.fixed i j w wi wj p t u]

theorem Shape.add {k m} {v w : Cell k m} (hv : Shape v) (hw : Shape w) :
    Shape (v+w) := by
  constructor
  · intro i j ij
    simp only [Pi.add_apply,Nat.cast_add]
    linarith [hv.mark i j ij,hw.mark i j ij]
  · intro i j ij p
    obtain ⟨a,h,hp,ha⟩ := hv.run i j ij p
    obtain ⟨b,d,dp,hb⟩ := hw.run i j ij p
    refine ⟨a+b,h+d,by omega,fun t=>?_⟩
    simp only [Pi.add_apply,Nat.cast_add]
    linear_combination ha t + hb t
  · intro i j z zi zj p t u
    simp only [Pi.add_apply,hv.fixed i j z zi zj p t u,hw.fixed i j z zi zj p t u]

private theorem impossible_run {k : ℕ} (hk : 3≤k) {A : Finset ℕ} (cap : APFree k A)
    (g : Fin k→ℕ) (inside : ∀t,g t∈A) {s a h : ℤ} (sp : 0<s) (hp : 0<h)
    (eq : ∀t:Fin k,s*g t=a+t.val*h) : False := by
  let t0 : Fin k := ⟨0,by omega⟩
  let t1 : Fin k := ⟨1,by omega⟩
  have at0 := eq t0
  have at1 := eq t1
  simp only [t0,t1,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero] at at0 at1
  have grow : g t0<g t1 := by
    by_contra! nd
    have cmp := mul_le_mul_of_nonneg_left (show (g t1:ℤ)≤g t0 by exact_mod_cast nd) sp.le
    change s*(g t0:ℤ)=a at at0
    change s*(g t1:ℤ)=a+h at at1
    omega
  let d := g t1-g t0
  have hd : (d:ℤ)=(g t1:ℤ)-g t0 := Nat.cast_sub grow.le
  have step : s*(d:ℤ)=h := by
    rw [hd]; linear_combination at1 - at0
  have form (t : Fin k) : g t0+t.val*d=g t := by
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    apply mul_left_cancel₀ sp.ne'
    linear_combination at0 + (t.val:ℤ)*step - eq t
  have zero := cap (g t0) d (fun j hj=>(form ⟨j,hj⟩) ▸ inside ⟨j,hj⟩)
  dsimp [d] at zero
  omega

theorem no_constant_reason {k m} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A)
    (v : Cell k m) (shape : Shape v) (c : Reason k m) :
    ¬∀l,holds A (v l) c := by
  intro all
  cases c with
  | equal i j =>
    obtain ⟨ij,z⟩ := all .base
    have jump := shape.mark i j ij
    have after := (all (.mark i)).2
    omega
  | internal i j w p =>
    obtain ⟨ij,wi,wj,_⟩ := all .base
    obtain ⟨a,h,hp,run⟩ := shape.run i j ij p
    let t0 : Fin k := ⟨0,by omega⟩
    let t1 : Fin k := ⟨1,by omega⟩
    have e0 := (all (.run i j p t0)).2.2.2
    have e1 := (all (.run i j p t1)).2.2.2
    rw [run t0] at e0
    rw [run t1,shape.fixed i j w wi wj p t1 t0] at e1
    simp only [t0,t1,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero] at e0 e1
    omega
  | old i j p =>
    have ij := (all .base).1
    obtain ⟨a,h,hp,run⟩ := shape.run i j ij p
    have pick (t:Fin k) := (all (.run i j p t)).2
    choose g inside eq using pick
    exact impossible_run hk cap g inside (coefficients p).2.2.1 hp
      (fun t=>(eq t).symm.trans (run t))

end Erdos142CompletionShapes
