import Erdos142ParityExterior

/-! # Distinguished endpoints at small odd defects

The residue-three placement makes both outer faces and all surviving tests
jointly progression-free. Its cost depends on the defect and has no window
factor. -/

namespace Erdos142ParityDefects

open Finset Erdos142General

def face (A : Finset ℕ) (p : ℕ) := A.filter (fun x => x%2=p)

/-- Sites of the other parity without a same-parity witness at either sign. -/
def missing (A : Finset ℕ) (p q : ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun z => z%2≠p ∧ ∀ x∈face A p, ∀ y∈face A p,
    2*y+q≠x+z ∧ 2*y≠x+z+q)

private def row (A : Finset ℕ) (p q : ℕ) (i : ℕ) : Finset ℕ :=
  if i=1 then missing A p q else face A p

private def loc (p q : ℕ) (i : ℕ) (x : ℕ) := (3*x+p+i*q)/2

private theorem source {A : Finset ℕ} {p q : ℕ} {i : ℕ} {x : ℕ}
    (h : x∈row A p q i) : x∈A := by
  unfold row at h
  split at h <;> exact (mem_filter.mp h).1

private theorem twice {A : Finset ℕ} {p q : ℕ} (hp : p≤1) (hq : q%2=1)
    {i : ℕ} {x : ℕ} (hi : i<3) (h : x∈row A p q i) :
    2*loc p q i x=3*x+p+i*q := by
  by_cases mid : i=1
  · subst i
    have parity := (mem_filter.mp (show x∈missing A p q by simpa [row] using h)).2.1
    simp [loc]
    omega
  · have parity := (mem_filter.mp (show x∈face A p by simpa [row,mid] using h)).2
    have even : i=0 ∨ i=2 := by omega
    rcases even with rfl|rfl <;> simp [loc] <;> omega

private theorem same {A : Finset ℕ} {p q : ℕ} (hp : p≤1) (hq : q%2=1) (h3 : q%3≠0)
    {i j x y : ℕ} (hi : i<3) (hj : j<3) (hx : x∈row A p q i) (hy : y∈row A p q j)
    (eq : loc p q i x=loc p q j y) : i=j ∧ x=y := by
  have e₁ := twice hp hq hi hx
  have e₂ := twice hp hq hj hy
  have e : 3*x+i*q=3*y+j*q := by omega
  interval_cases i <;> interval_cases j <;> simp at e ⊢ <;> omega

private theorem classify {q i j k x y z : ℕ} (h3 : q%3≠0) (hi : i<3) (hj : j<3) (hk : k<3)
    (e : 3*x+i*q+(3*z+k*q)=2*(3*y+j*q)) :
    (i=j ∧ x+z=y+y) ∨ (j=1 ∧ i≠1 ∧ x+z=y+y) ∨
    (i=1 ∧ j≠1 ∧ k≠1 ∧ (2*y+q=z+x ∨ 2*y=z+x+q)) ∨
    (k=1 ∧ j≠1 ∧ i≠1 ∧ (2*y+q=x+z ∨ 2*y=x+z+q)) := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;> simp at e ⊢ <;> omega

private theorem no_line {A : Finset ℕ} {p q : ℕ} (hp : p≤1) (hq : q%2=1) (h3 : q%3≠0)
    (free : ThreeAPFree (A : Set ℕ)) {i j k x y z : ℕ} (hi : i<3) (hj : j<3) (hk : k<3)
    (hx : x∈row A p q i) (hy : y∈row A p q j) (hz : z∈row A p q k)
    (eq : loc p q i x + loc p q k z = 2*loc p q j y) : loc p q i x=loc p q j y := by
  have first := twice hp hq hi hx
  have mid := twice hp hq hj hy
  have last := twice hp hq hk hz
  have e : 3*x+i*q+(3*z+k*q)=2*(3*y+j*q) := by omega
  have realAP (h : x+z=y+y) : x=y := free (source hx) (source hy) (source hz) h
  rcases classify h3 hi hj hk e with ⟨rfl,ap⟩|⟨rfl,ni,ap⟩|⟨rfl,nj,nk,d⟩|⟨rfl,nj,ni,d⟩
  · rw [realAP ap]
  · have xp := (mem_filter.mp (show x∈face A p by simpa [row,ni] using hx)).2
    have yp := (mem_filter.mp (show y∈missing A p q by simpa [row] using hy)).2.1
    exact False.elim (yp ((realAP ap).symm ▸ xp))
  · have witness := (mem_filter.mp (show x∈missing A p q by simpa [row] using hx)).2.2 z
      (by simpa [row,nk] using hz) y (by simpa [row,nj] using hy)
    omega
  · have witness := (mem_filter.mp (show z∈missing A p q by simpa [row] using hz)).2.2 x
      (by simpa [row,ni] using hx) y (by simpa [row,nj] using hy)
    omega

/-- The number of opposite-parity sites missing both signs of the given
small defect may all be added to two complete copies of the chosen face. -/
theorem small_defect {A : Finset ℕ} {H p q : ℕ} (fit : A⊆range (2*H)) (free : APFree 3 A)
    (hp : p≤1) (hq : q%2=1) (h3 : q%3≠0) :
    2*(face A p).card+(missing A p q).card ≤ r 3 (3*H+q) := by
  classical
  let S := (range 3).sigma (row A p q)
  let f (w : (_i : ℕ) × ℕ) := loc p q w.1 w.2
  let U := S.image f
  have rs {w : (_i : ℕ) × ℕ} (h : w∈S) : w.2∈row A p q w.1 := (mem_sigma.mp h).2
  have ri {w : (_i : ℕ) × ℕ} (h : w∈S) : w.1<3 := mem_range.mp (mem_sigma.mp h).1
  have fitU : U⊆range (3*H+q) := by
    intro u hu
    obtain ⟨⟨i,x⟩,hm,rfl⟩ := mem_image.mp hu
    have xx := mem_range.mp (fit (source (rs hm)))
    have ee := twice hp hq (ri hm) (rs hm)
    apply mem_range.mpr
    change loc p q i x<_
    change 2*loc p q i x=3*x+p+i*q at ee
    change x<2*H at xx
    have hi : i<3 := ri hm
    interval_cases i <;> (try simp at ee) <;> omega
  have capU : ThreeAPFree (U : Set ℕ) := by
    intro u hu v hv w hw eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    apply no_line hp hq h3 ((Erdos142BohrUpper.apFree_three_iff A).mp free) (ri ha) (ri hb) (ri hc) (rs ha) (rs hb) (rs hc)
    simpa [two_mul] using eq
  have count : U.card=S.card := card_image_of_injOn (by
    intro a ha b hb eq
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    obtain ⟨rfl,rfl⟩ := same hp hq h3 (ri ha) (ri hb) (rs ha) (rs hb) eq
    rfl)
  have bound := le_r fitU ((Erdos142BohrUpper.apFree_three_iff U).mpr capU)
  rw [count] at bound
  simpa [S,Finset.sum_range_succ,row,two_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using bound

/-- Summing the two orientations gives an unrestricted three-halves growth
bound, independently of the preceding doubling ratio. -/
theorem three_halves {A : Finset ℕ} {H q : ℕ} (fit : A⊆range (2*H)) (free : APFree 3 A)
    (hq : q%2=1) (h3 : q%3≠0) :
    2*A.card+(missing A 0 q).card+(missing A 1 q).card ≤ 2*r 3 (3*H+q) := by
  have even := small_defect (p:=0) fit free (by decide) hq h3
  have odd := small_defect (p:=1) fit free (by decide) hq h3
  have sep : Disjoint (face A 0) (face A 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have cover : face A 0 ∪ face A 1=A := by
    ext x
    by_cases hx : x∈A
    · simp [face,hx]
      omega
    · simp [face,hx]
  have size := card_union_of_disjoint sep
  rw [cover] at size
  omega

/-- Original sites admitting a witness whose two same-parity entries coincide. -/
def neighboring (A : Finset ℕ) (q : ℕ) :=
  A.filter (fun z => z+q∈A ∨ (q≤z ∧ z-q∈A))

/-- Every deletion meeting all the nondegenerate distinguished triples pays a
finite cost. A maximal disjoint family has at most three deleted sites per
row, giving a matching lower bound. -/
theorem deletion {A U : Finset ℕ} {H q : ℕ} (fit : A⊆range (2*H)) (sub : U⊆A)
    (free : APFree 3 A) (hq : q%2=1) (h3 : q%3≠0)
    (no : ∀ z∈U, ∀ x∈U, ∀ y∈U, x%2=y%2 → z%2≠x%2 →
      (2*y+q=x+z ∨ 2*y=x+z+q) → x=y) :
    3*A.card ≤ 2*r 3 (3*H+q)+(neighboring A q).card+3*(A\U).card := by
  classical
  have cover : U ⊆ (missing U 0 q ∪ missing U 1 q) ∪ neighboring A q := by
    intro z hz
    by_cases near : z∈neighboring A q
    · exact mem_union_right _ near
    apply mem_union_left
    have missingAt (p : ℕ) (unequal : z%2≠p) : z∈missing U p q := by
      apply mem_filter.mpr
      refine ⟨hz,unequal,?_⟩
      intro x hx y hy
      obtain ⟨xs,xp⟩ := mem_filter.mp hx
      obtain ⟨ys,yp⟩ := mem_filter.mp hy
      have eliminate (d : 2*y+q=x+z ∨ 2*y=x+z+q) : False := by
        have eq := no z hz x xs y ys (xp.trans yp.symm) (by simpa [xp] using unequal) d
        apply near
        apply mem_filter.mpr
        refine ⟨sub hz,?_⟩
        rcases d with h|h
        · exact Or.inr ⟨by omega,(show z-q=x by omega) ▸ sub xs⟩
        · exact Or.inl ((show z+q=x by omega) ▸ sub xs)
      exact ⟨fun e => eliminate (Or.inl e),fun e => eliminate (Or.inr e)⟩
    by_cases even : z%2=0
    · exact mem_union_right _ (missingAt 1 (by omega))
    · exact mem_union_left _ (missingAt 0 even)
  have size := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have uf : APFree 3 U := fun x d line => free x d (fun j hj => sub (line j hj))
  have gain := three_halves (sub.trans fit) uf hq h3
  have partition := card_sdiff_add_card_eq_card sub
  omega

/-- Over a growing window the fraction of endpoints with degenerate
witnesses is at most twice the extremal density at that window length. -/
theorem neighboring_sum (A : Finset ℕ) (free : APFree 3 A) (Q : ℕ) :
    ∑ q∈range Q,(neighboring A q).card ≤ A.card*(2*r 3 Q) := by
  classical
  let af := (Erdos142BohrUpper.apFree_three_iff A).mp free
  have per (z : ℕ) : ((range Q).filter (fun q => z+q∈A ∨ (q≤z ∧ z-q∈A))).card ≤ 2*r 3 Q := by
    let U := (range Q).filter (fun q => z+q∈A)
    let D := (range Q).filter (fun q => q≤z ∧ z-q∈A)
    have pu : ThreeAPFree (U : Set ℕ) := by
      intro x hx y hy w hw eq
      have eq' := af (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hw).2 (by omega)
      omega
    have pd : ThreeAPFree (D : Set ℕ) := by
      intro x hx y hy w hw eq
      obtain ⟨xs,xm⟩ := (mem_filter.mp hx).2
      obtain ⟨ys,ym⟩ := (mem_filter.mp hy).2
      obtain ⟨ws,wm⟩ := (mem_filter.mp hw).2
      have eq' := af xm ym wm (by omega)
      omega
    have cu := le_r (filter_subset _ (range Q)) ((Erdos142BohrUpper.apFree_three_iff U).mpr pu)
    have cd := le_r (filter_subset _ (range Q)) ((Erdos142BohrUpper.apFree_three_iff D).mpr pd)
    change U.card≤r 3 Q at cu
    change D.card≤r 3 Q at cd
    rw [filter_or]
    exact (card_union_le U D).trans (by omega)
  calc
    _ = ∑ z∈A, ((range Q).filter (fun q => z+q∈A ∨ (q≤z ∧ z-q∈A))).card := by
      simp only [neighboring,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _z∈A, 2*r 3 Q := sum_le_sum (fun z _ => per z)
    _ = _ := by simp

end Erdos142ParityDefects
