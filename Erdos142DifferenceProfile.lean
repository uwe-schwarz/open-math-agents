import Erdos142ReflectedGluing
import Erdos142CompressedGaps
import Erdos142DensityCells

/-! Replacing one interval in a progression-free cap by a reflected
interval of the same length. -/
namespace Erdos142DifferenceProfile

open Finset Erdos142General Erdos142Erasure
open scoped Classical

/-- Ordinary signed differences, including zero when the cap is nonempty. -/
def diffs (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image (fun p => (p.1:ℤ)-(p.2:ℤ))

/-- A convex negative-sign block admits no mixed progression of length four
once all triples with endpoints of opposite signs are forbidden. At length
three it suffices that the positive block occupies only one flank. -/
theorem signed_window {k a b : ℕ} (hk : 3≤k) {P M : Finset ℕ}
    (pCap : APFree k P) (mCap : APFree k M) (minus : M⊆Ico a b)
    (plus : ∀ x∈P, x<a ∨ b≤x)
    (shape : 4≤k ∨ (∀x∈P,x<a) ∨ (∀x∈P,b≤x))
    (mixed : ∀x∈P,∀z∈M,∀y∈P∪M,x+z=2*y → False) :
    APFree k (P∪M) := by
  intro s d seq
  let loc (j : ℕ) := s+j*d
  have hit (j) (hj : j<k) : loc j∈P∪M := seq j hj
  have mono (j t : ℕ) (le : j≤t) : loc j≤loc t := by
    unfold loc
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have lower {j} (hj : j<k) (no : loc j∉M) : loc j∈P :=
    (mem_union.mp (hit j hj)).resolve_right no
  have span {j} (hj : j+2<k) : loc j∈M ↔ loc (j+2)∈M := by
    have eq : loc j + loc (j+2)=2*loc (j+1) := by dsimp [loc]; ring
    constructor
    · intro l
      by_contra no
      exact mixed _ (lower hj no) _ l _ (hit (j+1) (by omega)) (by omega)
    · intro r
      by_contra no
      exact mixed _ (lower (by omega) no) _ r _ (hit (j+1) (by omega)) eq
  have convex {i j t : ℕ} (ih : loc i∈M) (th : loc t∈M) (ij : i≤j) (jt : j≤t)
      (hj : j<k) : loc j∈M := by
    by_contra absent
    have pi := plus _ (lower hj absent)
    have il := (mem_Ico.mp (minus ih)).1
    have tu := (mem_Ico.mp (minus th)).2
    have lo := mono i j ij
    have hi := mono j t jt
    omega
  have start : loc 0∈M ↔ loc 1∈M := by
    constructor
    · intro z
      exact convex z ((span (by omega : 0+2<k)).mp z) (by omega) (by omega) (by omega)
    · intro one
      by_contra nought
      have zeroP := lower (by omega) nought
      have n2 : loc 2∉M := fun two => nought ((span (by omega : 0+2<k)).mpr two)
      have twoP := lower (by omega) n2
      rcases shape with four|left|right
      · have three := (span (by omega : 1+2<k)).mp one
        exact n2 (convex one three (by omega) (by omega) (by omega))
      · have := left _ twoP
        have := (mem_Ico.mp (minus one)).1
        have := mono 1 2 (by omega)
        omega
      · have := right _ zeroP
        have := (mem_Ico.mp (minus one)).2
        have := mono 0 1 (by omega)
        omega
  have same (j : ℕ) (hj : j<k) : loc j∈M ↔ loc 0∈M := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _|j
      · rfl
      rcases j with _|j
      · exact start.symm
      exact (span hj).symm.trans (ih j (by omega) (by omega))
  by_cases z : loc 0∈M
  · exact mCap s d (fun j hj => (same j hj).mpr z)
  · exact pCap s d (fun j hj => lower hj (fun hit => z ((same j hj).mp hit)))

/-- The sum of source-endpoint signs changes under reflection, so all mixed
endpoint triples can be eliminated using a fixed set of midpoint sites. -/
theorem replace {k N a c l : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (target : a+l≤N)
    (shape : 4≤k ∨ a=0 ∨ a+l=N) :
    A.card+(A∩Ico c (c+l)).card ≤ r k N+(A∩Ico a (a+l)).card+
      5*r k ((diffs A).card+1) := by
  classical
  let H := (diffs A).card+1
  let T := a+c+l+2*H-1
  let Z := (diffs A).image (fun e : ℤ => ((T:ℤ)+e).toNat/2)
  have hp : 0<H := by dsimp [H]; omega
  have small : Z.card≤H := card_image_le.trans (by dsimp [H]; omega)
  obtain ⟨s,sh,pay⟩ := translate (by omega : 0<k) hp cap Z
  let C := shift A s \ Z
  have loss : ((shift A s)∩Z).card≤r k H := Nat.le_of_mul_le_mul_left
    (pay.trans (Nat.mul_le_mul_right _ small)) hp
  have fromC {z} (hz : z∈C) : ∃ x∈A, x+s=z := mem_image.mp (mem_sdiff.mp hz).1
  have clean {z} (hz : z∈C) : 2*(z:ℤ)-(T:ℤ)∉diffs A := by
    intro inside
    apply (mem_sdiff.mp hz).2
    apply mem_image.mpr
    refine ⟨_,inside,?_⟩
    have eq : (T:ℤ)+(2*(z:ℤ)-(T:ℤ))=2*z := by ring
    rw [eq]
    omega
  let J := Ico (a+s) (a+l+s)
  let P := C \ J
  let I := Ico (c+2*H+s) (c+l+s)
  let B := C ∩ I
  let M := B.image (fun z => T-z)
  have cc : APFree k C := fun x d seq => shift_free (by omega : 0<k) cap s x d
    (fun j hj => (mem_sdiff.mp (seq j hj)).1)
  have cf {z} (hz : z∈C) : z<N+s := by
    obtain ⟨x,hx,rfl⟩ := fromC hz
    have := mem_range.mp (fit hx)
    omega
  have pCap : APFree k P := fun x d seq => cc x d (fun j hj => (mem_sdiff.mp (seq j hj)).1)
  have bt {z} (hz : z∈B) : z≤T := by
    have := (mem_Ico.mp (mem_inter.mp hz).2).2
    dsimp [T]; omega
  have mCap : APFree k M := Erdos142SumsetModel.free_image hk
    (fun x d seq => cc x d (fun j hj => (mem_inter.mp (seq j hj)).1))
    (fun x hx y hy z hz eq => by
      have := bt hx; have := bt hy; have := bt hz; omega)
  have minus : M⊆J := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨lower,upper⟩ := mem_Ico.mp (mem_inter.mp hx).2
    change c+2*H+s≤x at lower
    change x<c+l+s at upper
    exact mem_Ico.mpr ⟨by dsimp [T]; omega,by dsimp [T]; omega⟩
  have plus (z) (hz : z∈P) : z<a+s ∨ a+l+s≤z := by
    have no := (mem_sdiff.mp hz).2
    change z∉Ico (a+s) (a+l+s) at no
    simp only [mem_Ico,not_and_or,not_le,not_lt] at no
    exact no
  have flag : 4≤k ∨ (∀x∈P,x<a+s) ∨ (∀x∈P,a+l+s≤x) := by
    rcases shape with four|base|endpt
    · exact Or.inl four
    · refine Or.inr (Or.inr (fun x hx => ?_))
      obtain ⟨z,_,eq⟩ := fromC (mem_sdiff.mp hx).1
      have alt := plus _ hx
      omega
    · exact Or.inr (Or.inl (fun x hx => (plus _ hx).resolve_right (by
        have := cf (mem_sdiff.mp hx).1; omega)))
  have mixed {x z y} (xp : x∈P) (zm : z∈M) (term : y∈P∪M) (eq : x+z=2*y) : False := by
    obtain ⟨u,ub,rfl⟩ := mem_image.mp zm
    obtain ⟨v,va,ve⟩ := fromC (mem_sdiff.mp xp).1
    obtain ⟨j,ja,je⟩ := fromC (mem_inter.mp ub).1
    have ut := bt ub
    rcases mem_union.mp term with yp|ym
    · apply clean (mem_sdiff.mp yp).1
      exact mem_image.mpr ⟨(v,j),mem_product.mpr ⟨va,ja⟩,by omega⟩
    · obtain ⟨g,gb,rfl⟩ := mem_image.mp ym
      have gt := bt gb
      apply clean (mem_inter.mp gb).1
      exact mem_image.mpr ⟨(j,v),mem_product.mpr ⟨ja,va⟩,by omega⟩
  have whole := signed_window hk pCap mCap minus plus flag (fun _ p _ m _ t eq => mixed p m t eq)
  have bound : P∪M⊆range (N+H) := by
    intro z hz
    rcases mem_union.mp hz with p|m
    · exact mem_range.mpr (by have := cf (mem_sdiff.mp p).1; omega)
    · exact mem_range.mpr (by have := (mem_Ico.mp (minus m)).2; omega)
  have out := (le_r bound whole).trans (r_add_le k N H (by omega))
  have distinct : Disjoint P M := by
    apply disjoint_left.mpr
    exact fun _ p m => (mem_sdiff.mp p).2 (minus m)
  have msize : M.card=B.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := bt hx; have := bt hy
    dsimp at eq; omega
  rw [card_union_of_disjoint distinct,msize] at out
  have sizeShift (S : Finset ℕ) : (shift S s).card=S.card :=
    card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  have ps : shift (A \ Ico a (a+l)) s ⊆ P ∪ ((shift A s)∩Z) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hA := (mem_sdiff.mp hx).1
    have shA := mem_image_of_mem (·+s) hA
    by_cases inZ : x+s∈Z
    · exact mem_union_right _ (mem_inter.mpr ⟨shA,inZ⟩)
    · apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨mem_sdiff.mpr ⟨shA,inZ⟩,fun inside => (mem_sdiff.mp hx).2 ?_⟩
      obtain ⟨lo,hi⟩ := mem_Ico.mp inside
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have bs : shift (A∩Ico c (c+l)) s ⊆ (B ∪ ((shift A s)∩Z)) ∪ shift (A∩Ico c (c+2*H)) s := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hA,ix⟩ := mem_inter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp ix
    by_cases edge : x<c+2*H
    · exact mem_union_right _ (mem_image_of_mem (·+s) (mem_inter.mpr ⟨hA,mem_Ico.mpr ⟨lo,edge⟩⟩))
    have shA := mem_image_of_mem (·+s) hA
    apply mem_union_left
    by_cases inZ : x+s∈Z
    · exact mem_union_right _ (mem_inter.mpr ⟨shA,inZ⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨shA,inZ⟩,
        mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have pc := (card_le_card ps).trans (card_union_le ..)
  have bc := (card_le_card bs).trans (card_union_le ..)
  have bp := card_union_le (s:=B) (t:=(shift A s)∩Z)
  rw [sizeShift] at pc
  rw [sizeShift,sizeShift] at bc
  have cut := Erdos142CompressedGaps.window cap c (c+2*H)
  simp only [Nat.add_sub_cancel_left] at cut
  have two := r_add_le k H H (by omega)
  rw [←two_mul] at two
  have split := card_sdiff_add_card_inter A (Ico a (a+l))
  change _≤r k N+_+5*r k H
  omega

/-- Finite discrepancy for any two equal windows in an interval cap.
The error is its additive deficit plus a subscale extremal number. -/
theorem compare {k N a c l : ℕ} (hk : 4≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (af : a+l≤N) (cf : c+l≤N) :
    ((Erdos142DensityCells.mass A a l:ℤ)-Erdos142DensityCells.mass A c l).natAbs ≤
      r k N-A.card+5*r k ((diffs A).card+1) := by
  have ac := replace (by omega : 3≤k) A fit cap af (Or.inl hk) (c:=c)
  have ca := replace (by omega : 3≤k) A fit cap cf (Or.inl hk) (c:=a)
  have bound := le_r fit cap
  dsimp only [Erdos142DensityCells.mass]
  omega

/-- Every equal cell has close to its share of the covered population.
The input length need not be a multiple of the cell width. -/
theorem cell_balance {k N q l i : ℕ} (hk : 4≤k) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) (qfit : q*l≤N) (hi : i<q) :
    (((q*Erdos142DensityCells.mass A (i*l) l:ℕ):ℤ)-
      Erdos142DensityCells.mass A 0 (q*l)).natAbs ≤
      q*(r k N-A.card+5*r k ((diffs A).card+1)) := by
  let error := r k N-A.card+5*r k ((diffs A).card+1)
  let M := fun u => Erdos142DensityCells.mass A (u*l) l
  have ff {u : ℕ} (hu : u<q) : u*l+l≤N := by
    have h := Nat.mul_le_mul_right l (show u+1≤q by omega)
    rw [Nat.add_mul,one_mul] at h
    omega
  have bounds {j : ℕ} (hj : j<q) : M i ≤ M j+error ∧ M j ≤ M i+error := by
    have comp := compare hk A fit cap (ff hi) (ff hj)
    change ((M i:ℤ)-M j).natAbs≤error at comp
    omega
  have lo := sum_le_sum (s:=range q) (fun j hj => (bounds (mem_range.mp hj)).1)
  have hi' := sum_le_sum (s:=range q) (fun j hj => (bounds (mem_range.mp hj)).2)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at lo hi'
  have sm : ∑j∈range q,M j=Erdos142DensityCells.mass A 0 (q*l) := by
    simpa [M] using Erdos142DensityCells.sum_cell_mass A 0 q l
  rw [sm] at lo hi'
  change (((q*M i:ℕ):ℤ)-Erdos142DensityCells.mass A 0 (q*l)).natAbs≤q*error
  omega

end Erdos142DifferenceProfile
