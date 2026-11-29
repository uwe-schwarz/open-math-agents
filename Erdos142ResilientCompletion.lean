import Erdos142DenseHilbert
import Erdos142BohrUpper
import Mathlib.Combinatorics.HalesJewett

/-! A three-term cap of bounded additive deficit has at most a power-saving
number of sites that could be added individually. -/
noncomputable section
namespace Erdos142ResilientCompletion
open Finset Erdos142General Combinatorics
open scoped Classical

inductive Reason (m : ℕ) where
  | equal (i j : Fin m)
  | internal (i j k : Fin m)
  | pair (i j : Fin m) (role : Fin 3)
  deriving Fintype, DecidableEq

private def equation (r : Fin 3) (a x y : ℕ) : Prop :=
  ![a+y=2*x,x+y=2*a,x+a=2*y] r

private def holds {m : ℕ} (A : Finset ℕ) (x : Fin m→ℕ) : Reason m→Prop
  | .equal i j => i≠j ∧ x i=x j
  | .internal i j k => i≠j ∧ i≠k ∧ j≠k ∧ x i+x k=2*x j
  | .pair i j r => i≠j ∧ ∃a∈A,equation r a (x i) (x j)

/-- The sources outside A that preserve three-term progression-freeness on
their own. -/
def addable (A : Finset ℕ) (N : ℕ) :=
  (range N).filter (fun x=>x∉A ∧ APFree 3 (insert x A))

private theorem obstruction {m N : ℕ} (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree 3 A) (large : r 3 N<A.card+m) (x : Fin m→ℕ)
    (safe : ∀i,x i∈addable A N) : ∃c,holds A x c := by
  classical
  by_contra! clear
  let U := univ.image x
  have inj : Function.Injective x := fun i j h=>by
    by_contra ne; exact clear (.equal i j) ⟨ne,h⟩
  have source (i) := mem_filter.mp (safe i)
  have uf : U⊆range N := by
    intro u hu; obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact (source i).1
  have dis : Disjoint A U := by
    apply disjoint_left.mpr; intro u ua hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (source i).2.1 ua
  have solo (i) := (Erdos142BohrUpper.apFree_three_iff _).mp (source i).2.2
  have together : APFree 3 (A∪U) := by
    apply (Erdos142BohrUpper.apFree_three_iff _).mpr
    intro u hu v hv w hw e
    change u+w=v+v at e
    by_contra ne
    have uw : u≠w := by omega
    have vw : v≠w := by omega
    rcases mem_union.mp hu with ua|ui <;> rcases mem_union.mp hv with va|vi <;>
      rcases mem_union.mp hw with wa|wi
    · exact ne ((Erdos142BohrUpper.apFree_three_iff _).mp cap ua va wa e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp wi
      exact ne (solo i (mem_insert_of_mem ua) (mem_insert_of_mem va) (mem_insert_self ..) e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp vi
      exact ne (solo i (mem_insert_of_mem ua) (mem_insert_self ..) (mem_insert_of_mem wa) e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp vi
      obtain ⟨j,_,rfl⟩ := mem_image.mp wi
      exact clear (.pair i j 0) ⟨fun eq=>vw (congrArg x eq),u,ua,by change u+x j=2*x i; omega⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ui
      exact ne (solo i (mem_insert_self ..) (mem_insert_of_mem va) (mem_insert_of_mem wa) e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ui
      obtain ⟨j,_,rfl⟩ := mem_image.mp wi
      exact clear (.pair i j 1) ⟨fun eq=>uw (congrArg x eq),v,va,by change x i+x j=2*v; omega⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ui
      obtain ⟨j,_,rfl⟩ := mem_image.mp vi
      exact clear (.pair i j 2) ⟨fun eq=>ne (congrArg x eq),w,wa,by change x i+w=2*x j; omega⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ui
      obtain ⟨j,_,rfl⟩ := mem_image.mp vi
      obtain ⟨t,_,rfl⟩ := mem_image.mp wi
      exact clear (.internal i j t) ⟨fun h=>ne (congrArg x h),fun h=>uw (congrArg x h),
        fun h=>vw (congrArg x h),by omega⟩
  have count := le_r (union_subset fit uf) together
  rw [card_union_of_disjoint dis] at count
  have size : U.card=m := by simp [U,card_image_of_injective _ inj]
  omega

private theorem cannot_toggle {m : ℕ} (A : Finset ℕ) (cap : APFree 3 A)
    (v : Fin m→ℕ) {h : ℕ} (hp : 0<h) (c : Reason m) :
    ¬∀b : Fin m→Bool, holds A (fun i=>v i+(if b i then h else 0)) c := by
  intro all
  let off (_ : Fin m) := false
  let on (_ : Fin m) := true
  let bit (i j : Fin m) := decide (j=i)
  cases c with
  | equal i j =>
    obtain ⟨ne,zero⟩ := all off
    have new := (all (bit i)).2
    simp only [off,Bool.false_eq_true,ite_false,Nat.add_zero] at zero
    simp [bit,ne.symm] at new
    omega
  | internal i j k =>
    obtain ⟨ij,ik,jk,zero⟩ := all off
    have new := (all (bit j)).2.2.2
    simp only [off,Bool.false_eq_true,ite_false,Nat.add_zero] at zero
    simp [bit,ij,jk.symm] at new
    omega
  | pair i j r =>
    obtain ⟨ij,a,ha,first⟩ := all off
    obtain ⟨_,b,hb,last⟩ := all on
    obtain ⟨_,u,hu,cross⟩ := all (bit j)
    simp only [off,Bool.false_eq_true,ite_false,Nat.add_zero] at first
    simp only [on,ite_true] at last
    simp [bit,ij] at cross
    have free := (Erdos142BohrUpper.apFree_three_iff _).mp cap
    fin_cases r
    · change a+v j=2*v i at first
      change b+(v j+h)=2*(v i+h) at last
      change u+(v j+h)=2*v i at cross
      have eq := free hu ha hb (by omega)
      omega
    · change v i+v j=2*a at first
      change (v i+h)+(v j+h)=2*b at last
      change v i+(v j+h)=2*u at cross
      have eq := free ha hu hb (by omega)
      omega
    · change v i+a=2*v j at first
      change (v i+h)+b=2*(v j+h) at last
      change v i+u=2*(v j+h) at cross
      have eq := free ha hb hu (by omega)
      omega

/-- A power saving on individually admissible sites, uniform in the
length and in the cap, for each fixed additive deficit. -/
theorem sparse (d : ℕ) :
    ∃e C : ℕ, 0<e ∧ 0<C ∧ ∀{N : ℕ} (A : Finset ℕ), A⊆range N → APFree 3 A →
      r 3 N≤A.card+d → (addable A N).card^e≤C*(N+1)^(e-1) := by
  classical
  let m := d+1
  let α := Fin m→Bool
  obtain ⟨ι,inst,hj⟩ := Line.exists_mono_in_high_dimension α (Reason m)
  let _ : Fintype ι := inst
  let t := Fintype.card ι
  obtain ⟨C,cp,cubes⟩ := Erdos142DenseHilbert.cube_or_sparse t t
  refine ⟨2^t,C,by positivity,cp,?_⟩
  intro N A fit cap large
  let H := addable A N
  rcases cubes H ∅ (filter_subset _ _) (by simp) with cube|bound
  · exfalso
    obtain ⟨base,D,size,nz,_,sites⟩ := cube
    let key : ι≃D := Fintype.equivOfCardEq (by simpa [t] using size.symm)
    let w (i : ι) : ℕ := (key i).val
    have wi : Function.Injective w := Subtype.val_injective.comp key.injective
    let tuple (u : ι→α) (j : Fin m) :=
      base+∑i,if u i j then w i else 0
    have inside (u j) : tuple u j∈H := by
      let F := (univ.filter (fun i=>u i j=true)).image w
      have sub : F⊆D := by
        intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (key i).property
      have sums : (∑x∈F,x)=∑i,if u i j then w i else 0 := by
        rw [show F=(univ.filter (fun i=>u i j=true)).image w from rfl,sum_image wi.injOn,sum_filter]
      change base+(∑i,if u i j then w i else 0)∈H
      rw [←sums]; exact sites F sub
    have bad (u : ι→α) : ∃c,holds A (tuple u) c :=
      obstruction A fit cap (by dsimp [m]; omega) (tuple u) (inside u)
    choose col blocked using bad
    obtain ⟨l,c,mono⟩ := hj col
    let var := univ.filter (fun i=>l.idxFun i=none)
    let h := ∑i∈var,w i
    have hp : 0<h := by
      obtain ⟨i,hi⟩ := l.proper
      exact sum_pos' (fun _ _=>Nat.zero_le _) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,
        Nat.pos_of_ne_zero (fun e=>nz (e ▸ (key i).property))⟩
    let v := tuple (l (fun _=>false))
    have shifts (b : α) (j : Fin m) :
        tuple (l b) j=v j+(if b j then h else 0) := by
      cases bj : b j
      · simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
        apply congrArg (base+·)
        apply sum_congr rfl
        intro i _
        cases e : l.idxFun i <;> simp [Line.coe_apply,e,bj]
      · simp only [ite_true]
        dsimp only [tuple,v,h,var]
        rw [Nat.add_assoc,sum_filter,←sum_add_distrib]
        apply congrArg (base+·)
        apply sum_congr rfl
        intro i _
        cases e : l.idxFun i <;> simp [Line.coe_apply,e,bj]
    apply cannot_toggle A cap v hp c
    intro b
    have hit := blocked (l b)
    rw [mono b] at hit
    simpa only [show tuple (l b) = (fun i=>v i+(if b i then h else 0)) from funext (shifts b)] using hit
  · exact bound

end Erdos142ResilientCompletion
