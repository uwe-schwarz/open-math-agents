import Erdos142CyclicSumset

/-! # Cross extrapolates of two different progression-free sets

Any mixed midpoint triple has an endpoint opposite its middle. The other
endpoint can therefore be tested using one of the two directed extrapolates.
-/

namespace Erdos142CrossSheets
open Finset Erdos142General.Periodic Erdos142CyclicSumset
open scoped Classical Pointwise

def ext {G : Type*} [CommRing G] [DecidableEq G] (X Y : Finset G) : Finset G :=
  X.image (fun x => x+x) - Y

noncomputable def mark {G : Type*} [CommRing G] [DecidableEq G] (T : Finset G) (a : G) : ℕ :=
  if a∈T then 1 else 0

noncomputable def cost {G : Type*} [CommRing G] [DecidableEq G] (X Y : Finset G) (s : G) : ℕ :=
  (∑x∈X,(mark (ext X Y) (x+s)+mark (ext Y X) (x-(s+s))))+
  ∑y∈Y,(mark (ext X Y) (y+(s+s))+mark (ext Y X) (y-s))

private theorem in_ext {G : Type*} [CommRing G] [DecidableEq G] {X Y : Finset G} {a b : G}
    (ha : a∈X) (hb : b∈Y) : a+a-b∈ext X Y :=
  mem_sub.mpr ⟨a+a,mem_image.mpr ⟨a,ha,rfl⟩,b,hb,rfl⟩

theorem sheets {G : Type*} [CommRing G] [DecidableEq G] (X Y : Finset G) (s : G) :
    ∃ E⊆X, ∃ F⊆Y, Disjoint E (F.image (·+s)) ∧
      (∀k, 3≤k → ∀w : ℕ→G, (∀j<k, w j∈E∪F.image (·+s)) →
        (∀j,j+2<k → w j+w (j+2)=w (j+1)+w (j+1)) →
        (∀j<k, w j∈E) ∨ (∀j<k, w j∈F.image (·+s))) ∧
      X.card+Y.card≤E.card+F.card+cost X Y s := by
  classical
  let U := ext X Y
  let V := ext Y X
  let E := X.filter fun x => x+s∉U ∧ x-(s+s)∉V
  let F := Y.filter fun z => z+(s+s)∉U ∧ z-s∉V
  let T := F.image (·+s)
  let C := E∪T
  have eSub : E⊆X := filter_subset _ _
  have fSub : F⊆Y := filter_subset _ _
  have es (x) (hx : x∈E) : x+s∉U ∧ x-(s+s)∉V := (mem_filter.mp hx).2
  have fs (z) (hz : z∈F) : z+(s+s)∉U ∧ z-s∉V := (mem_filter.mp hz).2
  have dis : Disjoint E T := by
    apply disjoint_left.mpr
    intro x he hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    apply (es _ he).1
    convert in_ext (eSub he) (fSub hz) using 1
    ring
  have rep (x) (hx : x∈C) : (∃z∈E,x=z) ∨ (∃z∈F,x=z+s) := by
    obtain he|hf := mem_union.mp hx
    · exact Or.inl ⟨x,he,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
      exact Or.inr ⟨z,hz,rfl⟩
  refine ⟨E,eSub,F,fSub,dis,path_of_midpoints E T ?_,?_⟩
  · intro x y z hx hy hz eq
    have outside (v) (hv : v∈F) : v+s∉E := fun he =>
      disjoint_left.mp dis he (mem_image.mpr ⟨v,hv,rfl⟩)
    rcases rep x hx with ⟨a,ha,ex⟩|⟨a,ha,ex⟩ <;>
      rcases rep y hy with ⟨b,hb,ey⟩|⟨b,hb,ey⟩ <;>
      rcases rep z hz with ⟨c,hc,ez⟩|⟨c,hc,ez⟩ <;> simp only [ex,ey,ez] at eq ⊢
    · simp [ha,hb,hc]
    · exfalso; apply (es _ ha).1
      convert in_ext (eSub hb) (fSub hc) using 1; linear_combination eq
    · exfalso; apply (es _ ha).2
      convert in_ext (fSub hb) (eSub hc) using 1; linear_combination eq
    · exfalso; apply (fs _ hc).2
      convert in_ext (fSub hb) (eSub ha) using 1; linear_combination eq
    · exfalso; apply (es _ hc).1
      convert in_ext (eSub hb) (fSub ha) using 1; linear_combination eq
    · exfalso; apply (fs _ ha).1
      convert in_ext (eSub hb) (fSub hc) using 1; linear_combination eq
    · exfalso; apply (fs _ ha).2
      convert in_ext (fSub hb) (eSub hc) using 1; linear_combination eq
    · simp [outside _ ha,outside _ hb,outside _ hc]
  · have p₀ (x : G) : 1 ≤ (if x+s∉U ∧ x-(s+s)∉V then 1 else (0:ℕ))+
        (mark U (x+s)+mark V (x-(s+s))) := by
      by_cases h : x+s∈U <;> by_cases i : x-(s+s)∈V <;> simp [h,i,mark]
    have q₀ (y : G) : 1 ≤ (if y+(s+s)∉U ∧ y-s∉V then 1 else (0:ℕ))+
        (mark U (y+(s+s))+mark V (y-s)) := by
      by_cases h : y+(s+s)∈U <;> by_cases i : y-s∈V <;> simp [h,i,mark]
    have p := sum_le_sum (s:=X) (fun x _ => p₀ x)
    have q := sum_le_sum (s:=Y) (fun y _ => q₀ y)
    rw [sum_add_distrib] at p q
    simp only [sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at p q
    change X.card≤E.card+_ at p
    change Y.card≤F.card+_ at q
    dsimp only [cost]
    dsimp only [U,V] at p q
    omega

theorem two_sheets {d k : ℕ} [NeZero d] (hk : 3≤k) (X Y : Finset (ZMod d))
    (hx : CyclicFree k (d-1) d X) (hy : CyclicFree k (d-1) d Y) (s : ZMod d) :
    ∃ C : Finset (ZMod d), CyclicFree k (d-1) d C ∧ X.card+Y.card ≤ C.card+cost X Y s := by
  classical
  obtain ⟨E,eSub,F,fSub,dis,path,num⟩ := sheets X Y s
  refine ⟨E∪F.image (·+s),?_,?_⟩
  · intro a h hh sites
    obtain e|f := path k hk (fun j => a+((j*h:ℕ):ZMod d)) sites (by intro j _; push_cast; ring)
    · exact hx a h hh (fun j hj => eSub (e j hj))
    · apply hy (a-s) h hh
      intro j hj
      obtain ⟨v,hv,eq⟩ := mem_image.mp (f j hj)
      apply fSub
      convert hv using 1
      linear_combination -eq
  · rwa [card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective _)]

private theorem bound_mark {d : ℕ} [NeZero d] (S : Finset (ZMod d)) (f : ZMod d → ZMod d)
    (one : Function.Injective f) : (∑s,mark S (f s))≤S.card := by
  classical
  simp only [mark,sum_boole,Nat.cast_id]
  let K := univ.filter fun s : ZMod d => f s∈S
  change K.card≤_
  rw [←card_image_of_injective K one]
  exact card_le_card (fun _ h => by obtain ⟨u,hu,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hu).2)

theorem stable {d k M : ℕ} [NeZero d] (hk : 3≤k) (odd : Nat.Coprime 2 d)
    (X Y : Finset (ZMod d)) (hx : CyclicFree k (d-1) d X) (hy : CyclicFree k (d-1) d Y)
    (bound : ∀ C : Finset (ZMod d), CyclicFree k (d-1) d C → C.card≤M) :
    d*(X.card+Y.card) ≤ d*M+(X.card+Y.card)*((ext X Y).card+(ext Y X).card) := by
  classical
  have inj : Function.Injective (fun s : ZMod d => s+s) := by
    have u : IsUnit ((2:ℕ):ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr odd
    intro x y e
    exact u.mul_right_inj.mp (by simpa [two_mul] using e)
  have per (s : ZMod d) : X.card+Y.card≤M+cost X Y s := by
    obtain ⟨C,hC,num⟩ := two_sheets hk X Y hx hy s
    exact num.trans (Nat.add_le_add_right (bound C hC) _)
  have rX (x : ZMod d) : (∑ s : ZMod d,(mark (ext X Y) (x+s)+mark (ext Y X) (x-(s+s))))≤
      (ext X Y).card+(ext Y X).card := by
    rw [sum_add_distrib]
    exact Nat.add_le_add (bound_mark _ _ (fun _ _ e => add_left_cancel e))
      (bound_mark _ _ (fun _ _ e => inj (sub_right_inj.mp e)))
  have rY (y : ZMod d) : (∑ s : ZMod d,(mark (ext X Y) (y+(s+s))+mark (ext Y X) (y-s)))≤
      (ext X Y).card+(ext Y X).card := by
    rw [sum_add_distrib]
    exact Nat.add_le_add (bound_mark _ _ (fun _ _ e => inj (add_left_cancel e)))
      (bound_mark _ _ (fun _ _ e => sub_right_inj.mp e))
  have total := sum_le_sum (s:=univ) (fun s _ => per s)
  calc
    d*(X.card+Y.card) ≤ d*M+∑s : ZMod d,cost X Y s := by
      simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,sum_add_distrib,Nat.cast_id] using total
    _ ≤ _ := by
      apply Nat.add_le_add_left
      unfold cost
      rw [sum_add_distrib,sum_comm, sum_comm (s:=univ) (t:=Y),add_mul]
      apply Nat.add_le_add
      · simpa using sum_le_sum (s:=X) (fun x _ => rX x)
      · simpa using sum_le_sum (s:=Y) (fun y _ => rY y)

end Erdos142CrossSheets
