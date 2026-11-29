import Erdos142Stability

/-! Two neighboring translates turn a cover of near-midpoint triples into an upper
bound on the size of the original set. Odd residuals also control a doubling construction. -/

namespace Erdos142NearOffsets
open Finset

def Defect (t x y z : ℕ) : Prop := x+z=y+y+t ∨ x+z+t=y+y

/-- Two translates by d form a cap if all integer defects d and 2d are excluded. -/
theorem two_layers {N d : ℕ} (hd : 0<d) (E : Finset ℕ) (sub : E⊆range N)
    (cap : ThreeAPFree (E:Set ℕ))
    (avoids : ∀x∈E,∀y∈E,∀z∈E,¬(Defect d x y z ∨ Defect (2*d) x y z)) :
    2*E.card≤rothNumberNat (N+d) := by
  let W := E.image (fun x=>x+d)
  have info {x} (hx : x∈E∪W) : ∃ a∈E, x=a ∨ x=a+d := by
    rcases mem_union.mp hx with h | h
    · exact ⟨x,h,.inl rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a,ha,.inr rfl⟩
  have free : ThreeAPFree ((E∪W : Finset ℕ):Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨i,hi,ix⟩ := info hx
    obtain ⟨j,hj,jy⟩ := info hy
    obtain ⟨k,hk,kz⟩ := info hz
    have v := avoids i hi j hj k hk
    have c := cap hi hj hk
    unfold Defect at v
    rcases ix with rfl | rfl <;> rcases jy with rfl | rfl <;> rcases kz with rfl | rfl <;> omega
  have dis : Disjoint E W := by
    apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact avoids _ hx _ hy _ hy (.inl (.inl (by omega)))
  apply ThreeAPFree.le_rothNumberNat (E∪W) free
  · intro x hx
    obtain ⟨i,hi,hx⟩ := info hx
    have := mem_range.mp (sub hi)
    omega
  · rw [card_union_of_disjoint dis,show W.card=E.card from card_image_of_injective _ (add_left_injective d)]
    omega

/-- Every deletion killing both defects on a near-maximal set is large. -/
theorem cover {N d : ℕ} (hd : 0<d) (A H : Finset ℕ) (sub : A⊆range N)
    (cap : ThreeAPFree (A:Set ℕ))
    (hit : ∀x∈A,∀y∈A,∀z∈A,(Defect d x y z ∨ Defect (2*d) x y z) → x∈H ∨ y∈H ∨ z∈H) :
    2*A.card≤rothNumberNat (N+d)+2*H.card := by
  have u := two_layers hd (A\H) (sdiff_subset.trans sub) (cap.mono (fun _ hx => (mem_sdiff.mp hx).1))
    (by
      intro x hx y hy z hz bad
      obtain ⟨xa,xh⟩ := mem_sdiff.mp hx
      obtain ⟨ya,yh⟩ := mem_sdiff.mp hy
      obtain ⟨za,zh⟩ := mem_sdiff.mp hz
      exact (hit x xa y ya z za bad).elim xh (Or.elim · yh zh))
  have v := card_le_card_sdiff_add_card (s:=A) (t:=H)
  omega

/-- An odd offset alone suffices to join two copies after dilation by two. -/
theorem odd_layers {N d : ℕ} (odd : Odd d) (E : Finset ℕ) (sub : E⊆range N)
    (cap : ThreeAPFree (E:Set ℕ)) (avoids : ∀x∈E,∀y∈E,∀z∈E,¬Defect d x y z) :
    2*E.card≤rothNumberNat (2*N+d) := by
  let W := E.image (fun x=>2*x)
  let U := E.image (fun x=>2*x+d)
  have info {x} (hx : x∈W∪U) : ∃a∈E,x=2*a ∨ x=2*a+d := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a,ha,.inl rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a,ha,.inr rfl⟩
  obtain ⟨b,db⟩ := odd
  have free : ThreeAPFree ((W∪U : Finset ℕ):Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨i,hi,ix⟩ := info hx
    obtain ⟨j,hj,jy⟩ := info hy
    obtain ⟨k,hk,kz⟩ := info hz
    have v := avoids i hi j hj k hk
    have c := cap hi hj hk
    unfold Defect at v
    rcases ix with rfl | rfl <;> rcases jy with rfl | rfl <;> rcases kz with rfl | rfl <;> omega
  have dis : Disjoint W U := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hu
    omega
  apply ThreeAPFree.le_rothNumberNat (W∪U) free
  · intro x hx
    obtain ⟨i,hi,hx⟩ := info hx
    have := mem_range.mp (sub hi)
    omega
  · rw [card_union_of_disjoint dis,show W.card=E.card from card_image_of_injective _ (by intro _ _ h; dsimp at h; omega),
      show U.card=E.card from card_image_of_injective _ (by intro _ _ h; dsimp at h; omega)]
    omega

/-- Place the cut at c+d. A d-wide overlapping input strip is copied twice,
once on either side of the cut. Only a single defect scale can create a
mixed progression because a middle element lies between the endpoints. -/
theorem cut_layers {N d : ℕ} (E : Finset ℕ) (sub : E⊆range N)
    (cap : ThreeAPFree (E:Set ℕ)) (avoids : ∀x∈E,∀y∈E,∀z∈E,¬Defect d x y z) (c : ℕ) :
    E.card+(E∩Ico c (c+d)).card≤rothNumberNat (N+d) := by
  let U := E.filter (fun x=>x<c+d)
  let V := E.filter (fun x=>c≤x)
  let W := V.image (fun x=>x+d)
  have cover : U∪V=E := by
    ext x
    by_cases hx : x∈E <;> simp [U,V,hx] <;> omega
  have overlap : U∩V=E∩Ico c (c+d) := by ext x; simp [U,V]; tauto
  have info {x} (hx : x∈U∪W) :
      ∃ i ∈ E, (x = i ∧ i < c+d) ∨ (x = i+d ∧ c ≤ i) := by
    rcases mem_union.mp hx with h | h
    · exact ⟨x,(mem_filter.mp h).1,.inl ⟨rfl,(mem_filter.mp h).2⟩⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨i,(mem_filter.mp hi).1,.inr ⟨rfl,(mem_filter.mp hi).2⟩⟩
  have free : ThreeAPFree ((U∪W : Finset ℕ):Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨i,hi,ix⟩ := info hx
    obtain ⟨j,hj,jy⟩ := info hy
    obtain ⟨k,hk,kz⟩ := info hz
    have v := avoids i hi j hj k hk
    have f := cap hi hj hk
    unfold Defect at v
    rcases ix with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases jy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      rcases kz with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have dis : Disjoint U W := by
    apply disjoint_left.mpr
    intro x hx hw
    have h := (mem_filter.mp hx).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have h' := (mem_filter.mp hi).2
    omega
  apply ThreeAPFree.le_rothNumberNat (U∪W) free
  · intro x hx
    obtain ⟨i,hi,hx⟩ := info hx
    have := mem_range.mp (sub hi)
    omega
  · have e := card_union_add_card_inter U V
    rw [cover,overlap] at e
    rw [card_union_of_disjoint dis,show W.card=V.card from card_image_of_injective _ (add_left_injective d)]
    exact e.symm

/-- Clustering on a width-d window forces a hitting-set lower bound at offset
d alone when the original progression-free set is near an interval maximum. -/
theorem cut_cover {N d : ℕ} (A H : Finset ℕ) (sub : A⊆range N) (cap : ThreeAPFree (A:Set ℕ))
    (hit : ∀x∈A,∀y∈A,∀z∈A,Defect d x y z → x∈H ∨ y∈H ∨ z∈H) (c : ℕ) :
    A.card+(A∩Ico c (c+d)).card≤rothNumberNat (N+d)+2*H.card := by
  have u := cut_layers (A\H) (sdiff_subset.trans sub) (cap.mono (fun _ hx => (mem_sdiff.mp hx).1))
    (d:=d) (by
      intro x hx y hy z hz bad
      obtain ⟨xa,xh⟩ := mem_sdiff.mp hx
      obtain ⟨ya,yh⟩ := mem_sdiff.mp hy
      obtain ⟨za,zh⟩ := mem_sdiff.mp hz
      exact (hit x xa y ya z za bad).elim xh (Or.elim · yh zh)) c
  have v := card_le_card_sdiff_add_card (s:=A) (t:=H)
  have v' := card_le_card_sdiff_add_card (s:=A∩Ico c (c+d)) (t:=H)
  have eq : (A∩Ico c (c+d))\H=(A\H)∩Ico c (c+d) := by ext; simp; tauto
  rw [eq] at v'
  omega

end Erdos142NearOffsets
