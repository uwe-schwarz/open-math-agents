import Erdos142ReflectedGluing
import Erdos142CompressedGaps
import Erdos142DensityCells

/-! Arbitrary reflected-shadow traces obtained by trimming two short intervals. -/
namespace Erdos142ShadowTrace

open Finset Erdos142General Erdos142ReflectedGluing
open scoped Classical

/-- Once the rightmost point is isolated, each marked point in the first
occupied window controls one reflected test independently of the others. -/
theorem trace {k N a h : ℕ} {C U : Finset ℕ} (cap : APFree k C)
    (fit : C ⊆ range N) (left : ∀ x ∈ C, a ≤ x) (pivot : N-1 ∈ C)
    (room : a+2*h+1 ≤ N) (marks : U ⊆ C ∩ Ico a (a+h)) (S : Finset ℕ) (sub : S ⊆ U) :
    ∃ D ⊆ C, APFree k D ∧ C.card ≤ D.card+2*r k h ∧
      ∀ x ∈ U, x+1 ∈ shadow N D ↔ x ∈ S := by
  classical
  let Y := C ∩ Ico (N-1-h) (N-1)
  let L := U \ S
  let D := C \ (Y ∪ L)
  have hY : Y.card ≤ r k h := by
    have w := Erdos142CompressedGaps.window cap (N-1-h) (N-1)
    simpa [Y,show N-1-(N-1-h)=h by omega] using w
  have hU : U.card ≤ r k h := (card_le_card marks).trans (by
    simpa using Erdos142CompressedGaps.window cap a (a+h))
  have hL : L.card ≤ r k h := (card_le_card sdiff_subset).trans hU
  have hcost : C.card ≤ D.card+2*r k h := by
    have b := card_sdiff_add_card_inter C (Y∪L)
    have e := (card_le_card (inter_subset_right (s₁:=C) (s₂:=Y∪L))).trans
      (card_union_le (s:=Y) (t:=L))
    dsimp only [D]
    omega
  have low {x : ℕ} (hx : x ∈ U) : a ≤ x ∧ x < a+h :=
    mem_Ico.mp (mem_inter.mp (marks hx)).2
  have py : N-1 ∈ D := by
    refine mem_sdiff.mpr ⟨pivot,?_⟩
    intro bad
    rcases mem_union.mp bad with bad|bad
    · exact (Nat.lt_irrefl _ (mem_Ico.mp (mem_inter.mp bad).2).2)
    · have e := low (mem_sdiff.mp bad).1
      omega
  have inside : D ⊆ C := sdiff_subset
  refine ⟨D,inside,fun x d seq => cap x d (fun j hj => inside (seq j hj)),hcost,?_⟩
  intro x hx
  have hi := low hx
  constructor
  · intro hit
    obtain ⟨_,z,hz,y,hy,eq⟩ := mem_filter.mp hit
    have zl := left z (inside hz)
    have yl := mem_range.mp (fit (inside hy))
    have yhi : y = N-1 := by
      by_contra ne
      have bad : y∈Y := mem_inter.mpr ⟨inside hy,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      exact (mem_sdiff.mp hy).2 (mem_union_left _ bad)
    have ze : z=x := by omega
    subst z
    by_contra no
    exact (mem_sdiff.mp hz).2 (mem_union_right _ (mem_sdiff.mpr ⟨hx,no⟩))
  · intro yes
    have xc := (mem_inter.mp (marks (sub yes))).1
    have xd : x∈D := by
      refine mem_sdiff.mpr ⟨xc,?_⟩
      intro bad
      rcases mem_union.mp bad with bad|bad
      · have e := (mem_Ico.mp (mem_inter.mp bad).2).1
        omega
      · exact (mem_sdiff.mp bad).2 yes
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,xd,N-1,py,by omega⟩

open Erdos142DensityCells

/-- An early occupied cell whose whole preceding population is small. -/
theorem early_cell {A : Finset ℕ} {q h : ℕ} (hq : 0<q) (fit : A ⊆ range (q*h)) :
    ∃ i<q, A.card ≤ (q*q)*mass A (i*h) h ∧ q*mass A 0 (i*h) ≤ A.card := by
  classical
  have total : mass A 0 (q*h)=A.card := by
    unfold mass
    congr 1
    apply inter_eq_left.mpr
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,by simpa using mem_range.mp (fit hx)⟩
  have ex : ∃ i : ℕ, i<q ∧ A.card ≤ (q*q)*mass A (i*h) h := by
    by_contra! neg
    have small : ∑ i∈range q,q*mass A (i*h) h < ∑ _i∈range q,A.card := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hq.ne')
      intro i hi
      refine lt_of_le_of_lt ?_ (neg i (mem_range.mp hi))
      apply Nat.mul_le_mul_right
      exact Nat.le_mul_of_pos_right _ hq
    have sm := sum_cell_mass A 0 q h
    simp only [zero_add] at sm
    rw [←mul_sum,sm,total,sum_const,card_range,nsmul_eq_mul] at small
    norm_cast at small
    omega
  let i := Nat.find ex
  have hi := Nat.find_spec ex
  have per (j : ℕ) (hj : j < i) : (q*q)*mass A (j*h) h < A.card := by
    have not := Nat.find_min ex hj
    exact lt_of_not_ge (fun ge => not ⟨hj.trans hi.1,ge⟩)
  have small : ∑ j∈range i,(q*q)*mass A (j*h) h ≤ ∑ _j∈range i,A.card :=
    sum_le_sum (fun j hj => (per j (mem_range.mp hj)).le)
  have sm := sum_cell_mass A 0 i h
  simp only [zero_add] at sm
  rw [←mul_sum,sm,sum_const,card_range,nsmul_eq_mul, Nat.mul_assoc] at small
  exact ⟨i,hi.1,hi.2,Nat.le_of_mul_le_mul_left
    (small.trans (Nat.mul_le_mul_right _ hi.1.le)) hq⟩

/-- All subsets of one common family of reflected test sites occur for caps
obtained from the same translate of the input. The two endpoint windows and
the prefix before the marked cell are the only population losses. -/
theorem hereditary {A : Finset ℕ} {k N q h : ℕ} (hk : 0<k) (hq : 0<q)
    (cap : APFree k A) (fit : A ⊆ range N) (cover : N ≤ q*h)
    (large : q*r k (2*h)+A.card < q*A.card) :
    ∃ U V : Finset ℕ, V ⊆ range N ∧ APFree k V ∧
      q*A.card ≤ q*(V.card+1)+A.card ∧ (∀ x∈U, x+1∈V) ∧
      A.card ≤ q*q*U.card ∧ ∀ S ⊆ U, ∃ D ⊆ range N,
      APFree k D ∧ q*A.card ≤ q*D.card+A.card+q*(2*r k h) ∧
      ∀ x∈U, x+1∈shadow N D ↔ x∈S := by
  classical
  obtain ⟨i,_hi,heavy,cheap⟩ := early_cell hq (fit.trans (range_mono cover))
  let l := i*h
  let B := A.filter (l≤·)
  let W := A ∩ Ico l (l+h)
  have lose : B.card+mass A 0 l=A.card := by
    have inner : A ∩ Ico 0 (0+l) = A.filter (fun x => ¬l≤x) := by
      ext x
      simp [not_le]
    change B.card+(A ∩ Ico 0 (0+l)).card=A.card
    rw [inner]
    exact A.card_filter_add_card_filter_not (l≤·)
  have bs : B ⊆ A := filter_subset ..
  have bigB : r k (2*h) < B.card := by
    have eq := congrArg (q*·) lose
    change q*mass A 0 l≤A.card at cheap
    rw [Nat.mul_add] at eq
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    omega
  have bn : B.Nonempty := card_pos.mp (by omega)
  let y := B.max' bn
  have ymem : y∈B := max'_mem _ _
  have ymax {x : ℕ} (hx : x∈B) : x≤y := le_max' _ _ hx
  have yN := mem_range.mp (fit (bs ymem))
  have span : l+2*h ≤ y := by
    by_contra! bad
    have incl : B ⊆ A ∩ Ico l (l+2*h) := by
      intro x hx
      exact mem_inter.mpr ⟨bs hx,mem_Ico.mpr ⟨(mem_filter.mp hx).2,(ymax hx).trans_lt bad⟩⟩
    have win := (card_le_card incl).trans (Erdos142CompressedGaps.window cap l (l+2*h))
    simp at win
    omega
  let t := N-1-y
  let C := Erdos142Erasure.shift B t
  let U := Erdos142Erasure.shift W t
  have endeq : y+t=N-1 := by dsimp [t]; omega
  have Cfree := Erdos142Erasure.shift_free hk
    (fun x d seq => cap x d (fun j hj => bs (seq j hj))) t
  have cfit : C⊆range N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := ymax hz; omega)
  have cleft : ∀x∈C,l+t≤x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hz).2
    omega
  have pivot : N-1∈C := endeq ▸ mem_image_of_mem (·+t) ymem
  have room : (l+t)+2*h+1≤N := by omega
  have marks : U⊆C ∩ Ico (l+t) (l+t+h) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨za,zw⟩ := mem_inter.mp hz
    obtain ⟨zl,zu⟩ := mem_Ico.mp zw
    exact mem_inter.mpr ⟨mem_image_of_mem (·+t) (mem_filter.mpr ⟨za,zl⟩),
      mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have Ucard : U.card=W.card := card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  have Ccard : C.card=B.card := card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  let V := Erdos142Erasure.shift (C.erase (N-1)) 1
  have vm : V⊆range N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have zN := mem_range.mp (cfit (mem_of_mem_erase hz))
    have zn := ne_of_mem_erase hz
    exact mem_range.mpr (by omega)
  have vs : V.card=(C.erase (N-1)).card := card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  have vc : V.card+1=B.card := by
    rw [vs,card_erase_of_mem pivot,Ccard]
    have := card_pos.mpr bn
    omega
  have old := congrArg (q*·) lose
  rw [Nat.mul_add] at old
  change q*mass A 0 l≤A.card at cheap
  refine ⟨U,V,vm,Erdos142Erasure.shift_free hk
    (fun x d seq => Cfree x d (fun j hj => mem_of_mem_erase (seq j hj))) 1,
    by rw [vc]; omega,?_,Ucard ▸ heavy,?_⟩
  · intro x hx
    have xm := marks hx
    have xu := (mem_Ico.mp (mem_inter.mp xm).2).2
    exact mem_image_of_mem (·+1) (mem_erase.mpr ⟨by omega,(mem_inter.mp xm).1⟩)
  intro S sub
  obtain ⟨D,ds,dc,cost,hit⟩ := trace Cfree cfit cleft pivot room marks S sub
  have prior := congrArg (q*·) lose
  have pay := Nat.mul_le_mul_left q cost
  change q*mass A 0 l≤A.card at cheap
  rw [Nat.mul_add] at prior
  rw [Ccard,Nat.mul_add] at pay
  exact ⟨D,ds.trans cfit,dc,by omega,hit⟩

end Erdos142ShadowTrace
