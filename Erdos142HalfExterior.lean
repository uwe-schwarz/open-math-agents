import Erdos142ReflectedGluing

/-! An exterior mixed extrapolation at a doubling deficit. -/
namespace Erdos142HalfExterior

open Finset Erdos142General Erdos142Erasure
open scoped Classical

/-- Pairs on opposite sides of the cut at h. -/
def Cross (h x y : ℕ) : Prop := (x<h ∧ h≤y) ∨ (y<h ∧ h≤x)

instance (h x y : ℕ) : Decidable (Cross h x y) := by unfold Cross; infer_instance

/-- Ordinary integer extrapolations from opposite halves of [0,2h)
which leave that interval. -/
def exterior (h : ℕ) (A : Finset ℕ) : Finset ℤ :=
  ((((A ×ˢ A).filter (fun p => Cross h p.1 p.2 ∧ (p.1+h≤p.2 ∨ p.2+h≤p.1))).image
    (fun p => 2*(p.1:ℤ)-(p.2:ℤ))).filter (fun e => e<0 ∨ (2:ℤ)*h≤e))

private def offsets (h x : ℕ) (E : Finset ℤ) : Finset ℕ :=
  (E.filter (fun e => 2*h≤(e-(x:ℤ)).natAbs)).image (fun e => (e-(x:ℤ)).natAbs-2*h)

/-- Sites of the original cap at the requisite distance from an exterior
mixed extrapolation for this one shift. -/
def damaged (h s : ℕ) (A : Finset ℕ) :=
  A.filter (fun x => s∈offsets h x (exterior h A))

theorem mem_damaged {h s z : ℕ} {A : Finset ℕ} :
    z∈damaged h s A ↔ z∈A ∧ ∃e∈exterior h A, (e-(z:ℤ)).natAbs=2*h+s := by
  constructor
  · intro hit
    obtain ⟨za,off⟩ := mem_filter.mp hit
    obtain ⟨e,em,es⟩ := mem_image.mp off
    obtain ⟨ee,dist⟩ := mem_filter.mp em
    exact ⟨za,e,ee,by omega⟩
  · rintro ⟨za,e,ee,dist⟩
    exact mem_filter.mpr ⟨za,mem_image.mpr ⟨e,mem_filter.mpr ⟨ee,by omega⟩,by omega⟩⟩

/-- Every midpoint equation with nonzero period defect is destroyed by deleting
the sites charged to the far exterior at this shift. -/
theorem no_wrap {h s x y z : ℕ} {A : Finset ℕ} (fit : A⊆range (2*h))
    (hx : x∈A\damaged h s A) (hy : y∈A\damaged h s A) (hz : z∈A\damaged h s A)
    (eqn : 2*(y:ℤ)-x-z=((2*h+s:ℕ):ℤ) ∨ 2*(y:ℤ)-x-z= -((2*h+s:ℕ):ℤ)) : False := by
  classical
  let E := exterior h A
  let D := A\damaged h s A
  let T := 2*h+s
  have dl {u} (hu : u∈D) : u<2*h := mem_range.mp (fit (mem_sdiff.mp hu).1)
  have rule {x y z : ℕ} (hx : x∈D) (hy : y∈D) (hz : z∈D) (cross : Cross h y x)
      (apart : y+h≤x ∨ x+h≤y) (eqn : 2*(y:ℤ)-x-z=(T:ℤ) ∨ 2*(y:ℤ)-x-z= -(T:ℤ)) : False := by
    let e : ℤ := 2*(y:ℤ)-x
    have ht : 2*h≤T := by dsimp [T]; omega
    have out : e<0 ∨ (2:ℤ)*h≤e := by
      have := dl hz
      dsimp [e]
      omega
    have he : e∈E := mem_filter.mpr ⟨mem_image.mpr ⟨(y,x),
      mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hx).1⟩,cross,apart⟩,
      rfl⟩,out⟩
    have absEq : (e-(z:ℤ)).natAbs=T := by
      change (2*(y:ℤ)-x-z).natAbs=T
      rcases eqn with eqn|eqn <;> simp [eqn]
    have forbid : s∈offsets h z E := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,by rw [absEq]; dsimp [T]; omega⟩,by rw [absEq]; dsimp [T]; omega⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,forbid⟩)
  have sides {u : ℕ} (hu : u∈D) (far : y+h≤u ∨ u+h≤y) : Cross h y u := by
    have := dl hu
    have := dl hy
    dsimp [Cross]
    omega
  by_cases yx : y+h≤x ∨ x+h≤y
  · exact rule hx hy hz (sides hx yx) yx eqn
  have yz : y+h≤z ∨ z+h≤y := by dsimp [T] at eqn; omega
  apply rule hz hy hx (sides hz yz) yz
  omega

/-- At each fixed shift, erasing these same sites from both copies suffices. -/
theorem at_shift {k h : ℕ} (hk : 3≤k) (s : ℕ)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A) :
    2*A.card ≤ r k (4*h+s) + 2*(damaged h s A).card := by
  classical
  let E := exterior h A
  let bad := fun s => damaged h s A
  let D := A\bad s
  let T := 2*h+s
  have df : APFree k D := fun a d hit => free a d (fun j hj => (mem_sdiff.mp (hit j hj)).1)
  have dl {x} (hx : x∈D) : x<2*h := mem_range.mp (fit (mem_sdiff.mp hx).1)
  have nocross {x y z : ℕ} (hx : x∈D) (hy : y∈D) (hz : z∈D)
      (eqn : 2*(y:ℤ)-x-z=(T:ℤ) ∨ 2*(y:ℤ)-x-z= -(T:ℤ)) : False := no_wrap fit hx hy hz eqn
  let U := D ∪ shift D T
  have bridge {x y z : ℕ} (xlow : x∈D) (mid : y∈U) (ztop : z∈shift D T)
      (rel : x+z=2*y) : False := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ztop
    rcases mem_union.mp mid with yl|yr
    · exact nocross xlow yl hu (Or.inl (by omega))
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp yr
      exact nocross xlow hv hu (Or.inr (by omega))
  have cap : APFree k U := by
    intro a d hit
    have low (j) (hj : j<k) (lt : a+j*d<T) : a+j*d∈D := by
      rcases mem_union.mp (hit j hj) with h₁|h₂
      · exact h₁
      · obtain ⟨v,_,eq⟩ := mem_image.mp h₂
        omega
    have high (j) (hj : j<k) (le : T≤a+j*d) : a+j*d∈shift D T := by
      rcases mem_union.mp (hit j hj) with h₁|h₂
      · have := dl h₁
        dsimp [T] at le
        omega
      · exact h₂
    by_cases start : T≤a
    · exact shift_free (by omega : 0<k) df T a d (fun j hj => high j hj (by omega))
    have first : a∈D := by simpa using low 0 (by omega) (by simpa using Nat.lt_of_not_ge start)
    by_cases next : a+d<T
    · have left (j : ℕ) (hj : j<k) : a+j*d∈D := by
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          rcases j with _|j
          · simpa using first
          rcases j with _|j
          · exact low 1 (by omega) (by simpa using next)
          rcases mem_union.mp (hit (j+2) hj) with l|r
          · exact l
          · exact (bridge (ih j (by omega) (by omega)) (hit (j+1) (by omega)) r
              (by ring)).elim
      exact df a d left
    · exact (bridge first (hit 1 (by omega)) (high 2 (by omega) (by omega)) (by ring)).elim
  have usub : U⊆range (4*h+s) := by
    intro z hz
    rcases mem_union.mp hz with l|r
    · exact mem_range.mpr (by have := dl l; omega)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp r
      have := dl hx
      dsimp [T]
      exact mem_range.mpr (by omega)
  have dis : Disjoint D (shift D T) := by
    apply disjoint_left.mpr
    intro x xd xu
    obtain ⟨y,_,eq⟩ := mem_image.mp xu
    have := dl xd
    dsimp [T] at eq
    omega
  have sy : (shift D T).card=D.card := card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  have size := le_r usub cap
  rw [show U.card=D.card+(shift D T).card by exact card_union_of_disjoint dis,sy] at size
  have rem : D.card+(bad s).card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change 2*A.card ≤ r k (4*h+s) + 2*(bad s).card
  omega

/-- A single offset pays at most the mean exterior-incidence charge. -/
theorem choose_shift {h w : ℕ} (hw : 0<w) (A : Finset ℕ) :
    ∃s<w, w*(damaged h s A).card≤A.card*(exterior h A).card := by
  classical
  let E := exterior h A
  let bad := fun s => damaged h s A
  have total : (∑s∈range w,(bad s).card)≤A.card*E.card := calc
    _ = ∑x∈A, ∑s∈range w, if s∈offsets h x E then 1 else 0 := by
      rw [sum_comm]
      simp [bad,damaged,E]
    _ ≤ ∑_x∈A,E.card := by
      apply sum_le_sum
      intro x _
      simp only [sum_boole,Nat.cast_id]
      apply le_trans _ (card_image_le.trans (card_le_card (filter_subset _ E)) : (offsets h x E).card≤E.card)
      apply card_le_card
      exact fun s hs => (mem_filter.mp hs).2
    _ = _ := by simp
  obtain ⟨s,sw,mins⟩ := (range w).exists_min_image (fun s => (bad s).card)
    (nonempty_range_iff.mpr hw.ne')
  have pay : w*(bad s).card≤A.card*E.card := by
    have q := (sum_le_sum mins).trans total
    simpa using q
  exact ⟨s,mem_range.mp sw,pay⟩

/-- For every choice of the slack window, the deficit of a doubled copy
is paid for by exterior points extrapolated between the two actual halves. -/
theorem doubling {k h w : ℕ} (hk : 3≤k) (hw : 0<w)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A) :
    w*(2*A.card) ≤ w*(r k (4*h)+r k w) + 2*A.card*(exterior h A).card := by
  classical
  let E := exterior h A
  let bad := fun s => damaged h s A
  obtain ⟨s,sw,pay⟩ := choose_shift (h:=h) hw A
  have inc := (r_mono k (by omega : 4*h+s≤4*h+w)).trans
    (r_add_le k (4*h) w (by omega))
  have pt := (at_shift hk s A fit free).trans (Nat.add_le_add_right inc _)
  change 2*A.card ≤ r k (4*h)+r k w+2*(bad s).card at pt
  calc
    _ ≤ w*(r k (4*h)+r k w+2*(bad s).card) := Nat.mul_le_mul_left w pt
    _ = w*(r k (4*h)+r k w)+2*(w*(bad s).card) := by ring
    _ ≤ w*(r k (4*h)+r k w)+2*(A.card*E.card) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 pay) _
    _ = _ := by ring

/-- The negative values have their middle point in the left half, and the
positive exterior values have their middle point in the right half. Both
cross pairs are separated by at least half of the input interval. -/
theorem directions {h : ℕ} {A : Finset ℕ} (fit : A⊆range (2*h)) {e : ℤ}
    (hit : e∈exterior h A) :
    (e<0 ∧ ∃y∈A,∃x∈A,y<h ∧ h≤x ∧ y+h≤x ∧ e=2*(y:ℤ)-x) ∨
    ((2:ℤ)*h≤e ∧ ∃y∈A,∃x∈A,h≤y ∧ x<h ∧ x+h≤y ∧ e=2*(y:ℤ)-x) := by
  obtain ⟨inside,out⟩ := mem_filter.mp hit
  obtain ⟨⟨y,x⟩,pair,rfl⟩ := mem_image.mp inside
  obtain ⟨mem,cross,far⟩ := mem_filter.mp pair
  obtain ⟨ys,xs⟩ := mem_product.mp mem
  have yl := mem_range.mp (fit ys)
  have xl := mem_range.mp (fit xs)
  change Cross h y x at cross
  change y+h≤x ∨ x+h≤y at far
  change 2*(y:ℤ)-x<0 ∨ (2:ℤ)*h≤2*(y:ℤ)-x at out
  rcases out with low|high
  · exact Or.inl ⟨low,y,ys,x,xs,by unfold Cross at cross; omega,by omega,by omega,rfl⟩
  · exact Or.inr ⟨high,y,ys,x,xs,by omega,by unfold Cross at cross; omega,by omega,rfl⟩

theorem deficit {k h w d : ℕ} (hk : 3≤k) (hw : 0<w)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A)
    (loss : r k (4*h)+r k w+d≤2*A.card) :
    w*d≤2*A.card*(exterior h A).card := by
  have a := (Nat.mul_le_mul_left w loss).trans (doubling hk hw A fit free)
  rw [Nat.mul_add] at a
  omega

/-- Prescribed forbidden lists on the output and on the tested shift can
both be avoided. The same statement applies after any source deletions. -/
theorem avoid {k h w d : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (2*h))
    (free : APFree k A) (shifts : Finset ℕ) (used : Finset ℤ)
    (loss : r k (4*h)+r k w+d≤2*A.card)
    (budget : 2*A.card*used.card < ((range w \ shifts).card)*d) :
    ∃ s∈range w \ shifts, ∃ z∈A, ∃ e∈exterior h A \ used,
      (e-(z:ℤ)).natAbs=2*h+s := by
  classical
  let avail := range w \ shifts
  by_contra! bad
  have per (s : ℕ) (good : s∈avail) : d≤2*(damaged h s A).card := by
    have inside := mem_range.mp (mem_sdiff.mp good).1
    have inc := (r_mono k (by omega : 4*h+s≤4*h+w)).trans (r_add_le k (4*h) w (by omega))
    have bound := at_shift hk s A fit free
    omega
  have total : (∑s∈avail,(damaged h s A).card)≤A.card*used.card := by
    let marks (s : ℕ) := A.filter (fun z => s∈offsets h z used)
    have sub (s : ℕ) (hs : s∈avail) : damaged h s A⊆marks s := by
      intro z hz
      obtain ⟨za,e,ee,ed⟩ := mem_damaged.mp hz
      have old : e∈used := by
        by_contra ne
        exact bad s hs z za e (mem_sdiff.mpr ⟨ee,ne⟩) ed
      exact mem_filter.mpr ⟨za,mem_image.mpr ⟨e,mem_filter.mpr ⟨old,by omega⟩,by omega⟩⟩
    calc
      _ ≤ ∑s∈avail,(marks s).card := sum_le_sum (fun s hs => card_le_card (sub s hs))
      _ = ∑z∈A, ∑s∈avail, if s∈offsets h z used then 1 else 0 := by
        rw [sum_comm]
        simp [marks]
      _ ≤ ∑_z∈A,used.card := by
        apply sum_le_sum
        intro z _
        simp only [sum_boole,Nat.cast_id]
        apply le_trans _ (card_image_le.trans (card_le_card (filter_subset _ used)) :
          (offsets h z used).card≤used.card)
        exact card_le_card (fun s hs => (mem_filter.mp hs).2)
      _ = _ := by simp
  have lower := sum_le_sum (s:=avail) per
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at lower
  change 2*A.card*used.card<avail.card*d at budget
  have xx := lower.trans (Nat.mul_le_mul_left 2 total)
  rw [←Nat.mul_assoc] at xx
  simpa using (not_le_of_gt budget) xx

end Erdos142HalfExterior
