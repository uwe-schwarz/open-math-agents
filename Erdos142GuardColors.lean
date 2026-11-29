import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-! A finite pair-color Ramsey bound with explicit cardinal threshold. -/
noncomputable section
namespace Erdos142GuardRamsey
open Finset
open scoped Classical

/-- A convenient explicit bound for the finite pair-color Ramsey argument. -/
def pairBound (m c : ℕ) := (c+1)^(c*m)

private theorem canonical {c : ℕ} (hc : 0<c) (col : ℕ→ℕ→Fin c) (l : ℕ) :
    ∀V : Finset ℕ,(c+1)^l≤V.card → ∃ B⊆V,B.card=l ∧
      ∃a : ℕ→Fin c, ∀x∈B,∀y∈B,x<y → col x y=a x := by
  induction l with
  | zero =>
    intro V _
    exact ⟨∅,empty_subset _,by simp,fun _=>⟨0,hc⟩,by simp⟩
  | succ l ih =>
    intro V enough
    have pos : 0<(c+1)^l := by positivity
    rw [pow_succ] at enough
    have non : V.Nonempty := card_pos.mp (by nlinarith [enough])
    let v := V.min' non
    have vin : v∈V := V.min'_mem _
    have lower : c*(c+1)^l≤(V.erase v).card := by
      rw [card_erase_of_mem vin]
      nlinarith only [enough,pos,Nat.sub_add_cancel (show 1≤V.card from card_pos.mpr non)]
    let ft : Finset (Fin c) := univ
    have fn : ft.Nonempty := ⟨⟨0,hc⟩,mem_univ _⟩
    obtain ⟨u,_,hu⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s:=V.erase v) (t:=ft) (f:=col v) (fun _ _=>mem_univ _) fn
      (show ft.card*(c+1)^l≤_ by simpa [ft] using lower)
    obtain ⟨B,sub,size,a,ok⟩ := ih _ hu
    have old (x : ℕ) (hx : x∈B) : x∈V ∧ v<x ∧ col v x=u := by
      obtain ⟨xe,xc⟩ := mem_filter.mp (sub hx)
      obtain ⟨ne,xv⟩ := mem_erase.mp xe
      exact ⟨xv,lt_of_le_of_ne (V.min'_le x xv) (Ne.symm ne),xc⟩
    have fresh : v∉B := fun h=>lt_irrefl _ (old _ h).2.1
    refine ⟨insert v B,insert_subset vin (fun x hx=>(old x hx).1),?_,
      fun x=>if x=v then u else a x,?_⟩
    · rw [card_insert_of_notMem fresh,size]
    · intro x hx y hy xy
      rcases mem_insert.mp hx with rfl|inB
      · rcases mem_insert.mp hy with rfl|yy
        · omega
        · simpa using (old _ yy).2.2
      · have ne : x≠v := (old _ inB).2.1.ne'
        simp only [ne,ite_false]
        rcases mem_insert.mp hy with rfl|yy
        · exact (not_lt_of_ge (old _ inB).2.1.le xy).elim
        · exact ok x inB y yy xy

theorem monochrome {c : ℕ} (hc : 0<c) (col : ℕ→ℕ→Fin c) (m : ℕ) (V : Finset ℕ)
    (enough : pairBound m c≤V.card) : ∃B⊆V,m≤B.card ∧
      ∃u : Fin c,∀x∈B,∀y∈B,x<y → col x y=u := by
  obtain ⟨B,sub,size,a,ok⟩ := canonical hc col (c*m) V enough
  obtain ⟨u,_,bnd⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=B) (t:=univ) (f:=a) (fun _ _=>mem_univ _)
    (show (univ : Finset (Fin c)).Nonempty from ⟨⟨0,hc⟩,mem_univ _⟩)
    (show (univ : Finset (Fin c)).card*m≤B.card by simp [size])
  exact ⟨_,(filter_subset _ _).trans sub,bnd,u,fun x hx y hy xy=>
    (ok x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy).trans (mem_filter.mp hx).2⟩

private def batch (g : ℕ→ℕ→Prop) (V : Finset ℕ) (m : ℕ) : Prop :=
  ∃B⊆V,m≤B.card ∧ ∀x∈B,∀y∈B,x<y → g x y

private theorem batch_one {g : ℕ→ℕ→Prop} {V : Finset ℕ} (large : 1≤V.card) : batch g V 1 := by
  obtain ⟨v,hv⟩ := card_pos.mp large
  refine ⟨{v},singleton_subset_iff.mpr hv,by simp,?_⟩
  intro x hx y hy xy
  simp only [mem_singleton] at hx hy
  omega

private theorem batch_sub {g : ℕ→ℕ→Prop} {V W : Finset ℕ} {n : ℕ}
    (sub : W⊆V) (h : batch g W n) : batch g V n := by
  obtain ⟨B,hb,size,all⟩ := h
  exact ⟨B,hb.trans sub,size,all⟩

private theorem batch_add {g : ℕ→ℕ→Prop} {V W : Finset ℕ} {n v : ℕ} (hv : v∈V)
    (fits : ∀x∈W,x∈V ∧ v<x ∧ g v x) (h : batch g W n) : batch g V (n+1) := by
  obtain ⟨C,sub,size,all⟩ := h
  have out : v∉C := fun hh=>lt_irrefl _ (fits _ (sub hh)).2.1
  refine ⟨insert v C,insert_subset hv (fun x hx=>(fits x (sub hx)).1),?_,?_⟩
  · rw [card_insert_of_notMem out];omega
  · intro x hx y hy xy
    rcases mem_insert.mp hx with rfl|xx <;> rcases mem_insert.mp hy with rfl|yy
    · omega
    · exact (fits y (sub yy)).2.2
    · exact (not_lt_of_ge (fits x (sub xx)).2.1.le xy).elim
    · exact all x xx y yy xy

/-- The two-color Ramsey bound R(a+1,b+1) ≤ (a+b choose a). -/
theorem binary (g : ℕ→ℕ→Prop) (a b : ℕ) :
    ∀V : Finset ℕ,(a+b).choose a≤V.card →
    (∃B⊆V,a+1≤B.card ∧ ∀x∈B,∀y∈B,x<y → g x y) ∨
    (∃B⊆V,b+1≤B.card ∧ ∀x∈B,∀y∈B,x<y → ¬g x y) := by
  change ∀V : Finset ℕ, (a+b).choose a≤V.card → batch g V (a+1) ∨ batch (fun x y=>¬g x y) V (b+1)
  induction a generalizing b with
  | zero => intro V enough;exact Or.inl (batch_one (by simpa using enough))
  | succ a ih =>
    induction b with
    | zero => intro V enough;exact Or.inr (batch_one (by simpa using enough))
    | succ b next =>
      intro V enough
      let m := a+b+1
      have split : (a+1+(b+1)).choose (a+1)=m.choose a+m.choose (a+1) := by
        change _=(a+b+1).choose a+(a+b+1).choose (a+1)
        rw [show a+1+(b+1)=(a+b+1)+1 by omega,Nat.choose_succ_succ]
      have non : V.Nonempty := card_pos.mp ((Nat.choose_pos (by omega)).trans_le enough)
      let v := V.min' non
      let W := V.erase v
      let X := W.filter (g v)
      let Y := W.filter (fun x=>¬g v x)
      have old {x : ℕ} (hx : x∈W) : x∈V ∧ v<x :=
        ⟨(mem_erase.mp hx).2,lt_of_le_of_ne (V.min'_le _ (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm⟩
      have xx {x : ℕ} (hx : x∈X) : x∈V ∧ v<x ∧ g v x :=
        ⟨(old (mem_filter.mp hx).1).1,(old (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
      have yy {x : ℕ} (hx : x∈Y) : x∈V ∧ v<x ∧ ¬g v x :=
        ⟨(old (mem_filter.mp hx).1).1,(old (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
      by_cases large : m.choose a≤X.card
      · rcases ih (b+1) X (by simpa [m,Nat.add_assoc] using large) with yes|no
        · exact Or.inl (batch_add (V.min'_mem _) (fun _ h=>xx h) yes)
        · exact Or.inr (batch_sub (fun _ h=>(xx h).1) no)
      · have card : X.card+Y.card=W.card := card_filter_add_card_filter_not ..
        rw [show W=V.erase v by rfl,card_erase_of_mem (V.min'_mem _)] at card
        have other : m.choose (a+1)≤Y.card := by rw [split] at enough;omega
        rcases next Y (by simpa [m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using other) with yes|no
        · exact Or.inl (batch_sub (fun _ h=>(yy h).1) yes)
        · exact Or.inr (batch_add (V.min'_mem _) (fun _ h=>yy h) no)

end Erdos142GuardRamsey
