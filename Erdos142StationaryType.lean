import Mathlib

/-! A tensor-power cap bound forces a nonconstant finite row law with
exactly the same one-site distribution at every role. -/
noncomputable section
namespace Erdos142StationaryType
open Finset
open scoped Classical

variable {X J : Type*} [Fintype X] [Fintype J]

def histogram {n : ℕ} (w : Fin n→X) (x : X) : Fin (n+1) :=
  ⟨(univ.filter fun l => w l=x).card, Nat.lt_succ_of_le (card_filter_le .. |>.trans_eq (by simp))⟩

/-- The remaining columns are all nonconstant. Their uniform law has the
same distribution at each of the roles `J`. -/
theorem exists_equal_marginals {n M : ℕ} (R : (J→X)→Prop)
    (large : (n+1)^Fintype.card X*M < (Fintype.card X)^n)
    (cap : ∀ S : Finset (Fin n→X), M<S.card → ∃ z : J→Fin n→X,
      (∀i,z i∈S) ∧ (∀l,R (fun i=>z i l)) ∧ ∃i j,z i≠z j) :
    ∃ z : J→Fin n→X, ∃ E : Finset (Fin n), E.Nonempty ∧
      (∀l∈E,R (fun i=>z i l) ∧ ∃i j,z i l≠z j l) ∧
      ∀ i j x, (E.filter fun l=>z i l=x).card=(E.filter fun l=>z j l=x).card := by
  classical
  obtain ⟨h,big⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (histogram (X:=X) (n:=n)) (n:=M) (by simpa using large)
  obtain ⟨z,inside,rows,i,j,diff⟩ := cap _ big
  let E := univ.filter fun l : Fin n => ∃i j,z i l≠z j l
  have has : E.Nonempty := by
    by_contra! empty
    apply diff
    funext l
    by_contra ne
    have mem : l∈E := mem_filter.mpr ⟨mem_univ _,i,j,ne⟩
    simp [empty] at mem
  refine ⟨z,E,has,fun l hl=>⟨rows l,(mem_filter.mp hl).2⟩,?_⟩
  intro i j x
  have full : (univ.filter fun l=>z i l=x).card=(univ.filter fun l=>z j l=x).card := by
    exact congrArg (fun f : X→Fin (n+1)=>(f x).val)
      (((mem_filter.mp (inside i)).2).trans ((mem_filter.mp (inside j)).2).symm)
  have outside : (Eᶜ.filter fun l=>z i l=x)=(Eᶜ.filter fun l=>z j l=x) := by
    apply filter_congr
    intro l hl
    have no := mem_compl.mp hl
    have eq : z i l=z j l := by
      by_contra ne
      exact no (mem_filter.mpr ⟨mem_univ _,i,j,ne⟩)
    rw [eq]
  have partition (a : J) : (E.filter fun l=>z a l=x).card+(Eᶜ.filter fun l=>z a l=x).card=
      (univ.filter fun l=>z a l=x).card := by
    rw [←card_union_of_disjoint (disjoint_compl_right.mono (filter_subset ..) (filter_subset ..)),←filter_union]
    simp
  have l := partition i
  have r := partition j
  rw [outside,full] at l
  omega

/-- Expectations of any real function agree under a finite equal-histogram coupling. -/
theorem sum_eq_of_marginal {I : Type*} {S : Finset I} {u v : I→X}
    (same : ∀x,(S.filter fun l=>u l=x).card=(S.filter fun l=>v l=x).card) (f : X→ℝ) :
    ∑l∈S,f (u l) = ∑l∈S,f (v l) := by
  classical
  have count (a : I→X) : (∑l∈S,f (a l))=∑ x : X, ((S.filter fun l=>a l=x).card:ℝ)*f x := by
    calc
      _ = ∑ x : X,∑ l∈S.filter (fun l=>a l=x), f (a l) :=
        (sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        rw [sum_congr rfl (fun l hl=>congrArg f (mem_filter.mp hl).2)]
        simp
  rw [count u,count v]
  simp_rw [same]

/-- Thus a shared family of squared moments cannot give strictly positive
midpoint drift at every tuple in the support. -/
theorem not_all_positive_drift {I : Type*} {S : Finset I} (nonempty : S.Nonempty)
    {x y z : I→X}
    (left : ∀a,(S.filter fun l=>x l=a).card=(S.filter fun l=>y l=a).card)
    (right : ∀a,(S.filter fun l=>z l=a).card=(S.filter fun l=>y l=a).card)
    (F : X→ℝ) : ∃l∈S, F (x l)+F (z l)≤2*F (y l) := by
  classical
  by_contra! pos
  have strict := sum_lt_sum_of_nonempty nonempty pos
  rw [sum_add_distrib,←mul_sum,sum_eq_of_marginal left F,sum_eq_of_marginal right F] at strict
  linarith

/-- A nonnegative intensity on the admissible nonconstant rows giving `f`
as the marginal in every role. Normalization is left free for packing. -/
def Represents (R : (J→X)→Prop) (f : X→ℝ) : Prop :=
  ∃ w : (J→X)→ℝ, (∀a,0≤w a) ∧ (∀a,w a≠0 → R a ∧ ∃i j,a i≠a j) ∧
    ∀i x, ∑a∈univ.filter (fun a : J→X=>a i=x),w a=f x

/-- Finite column counts give row weights supported on the same vertices. -/
theorem represents_of_columns {I : Type*} {E : Finset I} (has : E.Nonempty)
    (R : (J→X)→Prop) (z : J→I→X) (j₀ : J) (S : Finset X)
    (inside : ∀i l,l∈E → z i l∈S)
    (rows : ∀l∈E,R (fun i=>z i l) ∧ ∃i j,z i l≠z j l)
    (same : ∀i j x,(E.filter fun l=>z i l=x).card=(E.filter fun l=>z j l=x).card) :
    ∃g : X→ℝ, Represents R g ∧ (∀x,0≤g x) ∧ (∀x,x∉S → g x=0) ∧ ∃x,0<g x := by
  classical
  let col (l : I) (i : J) := z i l
  let g (x : X) : ℝ := (E.filter fun l=>z j₀ l=x).card
  let w (a : J→X) : ℝ := (E.filter fun l=>col l=a).card
  refine ⟨g,⟨w,fun a=>Nat.cast_nonneg _,?_,?_⟩,fun x=>Nat.cast_nonneg _,?_,?_⟩
  · intro a nz
    obtain ⟨l,hl⟩ : (E.filter fun l=>col l=a).Nonempty := by
      by_contra! empty
      simp [w,empty] at nz
    obtain ⟨inside,eq⟩ := mem_filter.mp hl
    exact eq ▸ rows l inside
  · intro i x
    change ∑a∈univ.filter (fun a : J→X=>a i=x), ((E.filter fun l=>col l=a).card:ℝ) = _
    rw [←Nat.cast_sum]
    apply congrArg Nat.cast
    rw [sum_card_fiberwise_eq_card_filter]
    simpa [col] using same i j₀ x
  · intro x nx
    have empty : E.filter (fun l=>z j₀ l=x)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hl,eq⟩ := mem_filter.mp hl
      exact nx (eq ▸ inside j₀ l hl)
    simp [g,empty]
  · obtain ⟨l,hl⟩ := has
    exact ⟨z j₀ l,Nat.cast_pos.mpr (card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,rfl⟩⟩)⟩

/-- A bounded real combination of stationary laws saturates every vertex
except at most the largest size on which such a law can fail to exist. -/
theorem saturate (R : (J→X)→Prop) {M : ℕ}
    (localLaw : ∀S : Finset X,M<S.card → ∃g : X→ℝ, Represents R g ∧
      (∀x,0≤g x) ∧ (∀x,x∉S → g x=0) ∧ ∃x,0<g x) :
    ∃ f : X→ℝ, Represents R f ∧ (∀x,0≤f x ∧ f x≤1) ∧
      (univ.filter fun x=>f x<1).card≤M := by
  classical
  let allowed (f : X→ℝ) := Represents R f ∧ ∀x,0≤f x ∧ f x≤1
  let residual (f : X→ℝ) := univ.filter fun x=>f x<1
  have feasible : ∃m : ℕ, ∃f : X→ℝ, allowed f ∧ (residual f).card=m := by
    refine ⟨_,fun _=>0,⟨⟨fun _=>0,by simp,by simp,by simp⟩,by simp⟩,rfl⟩
  obtain ⟨f,ok,size⟩ := Nat.find_spec feasible
  refine ⟨f,ok.1,ok.2,?_⟩
  change (residual f).card≤M
  by_contra! many
  obtain ⟨g,gRep,gNonneg,gSupport,x,gx⟩ := localLaw _ many
  let T := univ.filter fun x=>0<g x
  have tNonempty : T.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,gx⟩⟩
  obtain ⟨y,hy,least⟩ := T.exists_min_image (fun x=>(1-f x)/g x) tNonempty
  let c := (1-f y)/g y
  have gy := (mem_filter.mp hy).2
  have fy : f y<1 := by
    by_contra no
    exact (ne_of_gt gy) (gSupport y (by simpa [residual] using no))
  have cc : 0<c := div_pos (sub_pos.mpr fy) gy
  let F (x : X) := f x+c*g x
  have increases (x : X) : f x≤F x := le_add_of_nonneg_right (mul_nonneg cc.le (gNonneg x))
  have bounded (x : X) : F x≤1 := by
    by_cases pos : 0<g x
    · have lim := (le_div_iff₀ pos).mp (least x (mem_filter.mpr ⟨mem_univ _,pos⟩))
      dsimp [F,c]
      linarith
    · simp [F,le_antisymm (le_of_not_gt pos) (gNonneg x), (ok.2 x).2]
  have yfull : F y=1 := by dsimp [F,c]; rw [div_mul_cancel₀ _ (ne_of_gt gy)]; ring
  have sub : residual F ⊆ residual f := fun x hx=>mem_filter.mpr ⟨mem_univ _,
    (increases x).trans_lt (mem_filter.mp hx).2⟩
  have drop : (residual F).card<(residual f).card :=
    card_lt_card (ssubset_of_subset_of_ne sub (by
      intro eq
      have old : y∈residual f := mem_filter.mpr ⟨mem_univ _,fy⟩
      have now : y∈residual F := eq ▸ old
      exact (lt_irrefl (1:ℝ)) (yfull ▸ (mem_filter.mp now).2)))
  have rep : Represents R F := by
    obtain ⟨a,a0,aSupp,aSum⟩ := ok.1
    obtain ⟨b,b0,bSupp,bSum⟩ := gRep
    refine ⟨fun t=>a t+c*b t,fun t=>add_nonneg (a0 t) (mul_nonneg cc.le (b0 t)),?_,?_⟩
    · intro t ht
      by_cases h : a t=0
      · apply bSupp t
        intro z
        simp [h,z] at ht
      · exact aSupp t h
    · intro i x
      simp only [sum_add_distrib,←mul_sum,aSum,bSum,F]
  have min := Nat.find_min' feasible (show ∃u : X→ℝ,allowed u ∧ (residual u).card=(residual F).card from
    ⟨F,⟨rep,fun x=>⟨(ok.2 x).1.trans (increases x),bounded x⟩⟩,rfl⟩)
  omega

end Erdos142StationaryType
