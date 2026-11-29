import Erdos142SeamDuplicates
import Erdos142CircularSeams

/-! # Exact conflict graph for retaining all original sites in four rows -/

namespace Erdos142SeamGraph
open Finset Erdos142General Erdos142Erasure
open scoped Classical

/-- The outside rows retain all of the input. Each middle row selects a
subfamily of the opposite input half. -/
def rows (H : ℕ) (S T P Q : Finset ℕ) : Finset ℕ :=
  (S ∪ shift P H) ∪ (shift Q (2*H) ∪ shift T (3*H))

/-- Two candidate duplicates cannot occur together if one has a midpoint
witness using the other and an original site in the same coordinate row. -/
def Edge (S T : Finset ℕ) (p q : ℕ) : Prop :=
  (∃s∈S, s+q=2*p) ∨ (∃t∈T, p+t=2*q)

def AllowedLeft (H : ℕ) (S T : Finset ℕ) (p : ℕ) : Prop :=
  ∀s∈S, ∀t∈T, H+s+t≠2*p

def AllowedRight (H : ℕ) (S T : Finset ℕ) (q : ℕ) : Prop :=
  ∀s∈S, ∀t∈T, s+t≠H+2*q

/-- If the two halves come from different caps, a pair of opposite
interior sites can itself have a third candidate as its midpoint. -/
def PairMidpoints (H : ℕ) (P Q : Finset ℕ) (p q : ℕ) : Prop :=
  (∀u∈P, H+p+q≠2*u) ∧ (∀v∈Q, p+q≠H+2*v)

/-- Exact mixed-progression classification for two independently chosen
source caps. Only progressions with terms in three rows or those with both
endpoints in the interior rows need to be checked. -/
theorem unrelated_iff {H : ℕ} {S T P Q : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (pfit : P⊆range H) (qfit : Q⊆range H)
    (lcap : APFree 3 (S∪shift P H)) (rcap : APFree 3 (Q∪shift T H)) :
    APFree 3 (rows H S T P Q) ↔
      (∀p∈P, AllowedLeft H S T p) ∧ (∀q∈Q, AllowedRight H S T q) ∧
      (∀p∈P,∀q∈Q,¬Edge S T p q) ∧ ∀p∈P,∀q∈Q, PairMidpoints H P Q p q := by
  have sb {s} (h : s∈S) := mem_range.mp (sfit h)
  have tb {t} (h : t∈T) := mem_range.mp (tfit h)
  let L := S∪shift P H
  let R := shift Q (2*H)∪shift T (3*H)
  have low {x} (h : x∈L) : x<2*H := by
    rcases mem_union.mp h with a|b
    · have := sb a; omega
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      have := mem_range.mp (pfit hp); omega
  have high {x} (h : x∈R) : 2*H≤x ∧ x<4*H := by
    rcases mem_union.mp h with a|b
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp a
      have := mem_range.mp (qfit hq); omega
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp b
      have := tb ht; omega
  constructor
  · intro cap
    have f := (Erdos142BohrUpper.apFree_three_iff _).mp cap
    have xs {x} (h : x∈S) : x∈rows H S T P Q :=
      mem_union_left _ (mem_union_left _ h)
    have xp {x} (h : x∈P) : x+H∈rows H S T P Q :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h))
    have xq {x} (h : x∈Q) : x+2*H∈rows H S T P Q :=
      mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))
    have xt {x} (h : x∈T) : x+3*H∈rows H S T P Q :=
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp s hs t ht bad
      have e := f (xs hs) (xp hp) (xt ht) (by omega)
      have := sb hs; omega
    · intro q hq s hs t ht bad
      have e := f (xs hs) (xq hq) (xt ht) (by omega)
      have := sb hs; omega
    · intro p hp q hq hit
      rcases hit with ⟨s,hs,eq⟩|⟨t,ht,eq⟩
      · have e := f (xs hs) (xp hp) (xq hq) (by omega)
        have := sb hs; omega
      · have e := f (xp hp) (xq hq) (xt ht) (by omega)
        have := mem_range.mp (pfit hp); omega
    · intro p hp q hq
      constructor
      · intro u hu bad
        have e := f (xp hp) (xp hu) (xq hq) (by omega)
        have := mem_range.mp (pfit hp); omega
      · intro v hv bad
        have e := f (xp hp) (xq hv) (xq hq) (by omega)
        have := mem_range.mp (pfit hp); omega
  · rintro ⟨pl,qr,ind,res⟩
    have rsub : R⊆shift (Q∪shift T H) (2*H) := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_union_left _ hq)
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨t+H,mem_union_right _ (mem_image_of_mem _ ht),by omega⟩
    apply Erdos142DifferenceProfile.signed_window (P:=L) (M:=R) (a:=2*H) (b:=4*H)
      (by decide : 3≤3)
      lcap
      (fun a d seq=>shift_free (by decide) rcap (2*H) a d (fun i hi=>rsub (seq i hi)))
      (fun _ h=>mem_Ico.mpr (high h))
      (fun _ h=>Or.inl (low h)) (Or.inr (Or.inl (fun _ h=>low h)))
    intro x xl z zr y yu eq
    have xb := low xl
    have zb := high zr
    rcases mem_union.mp yu with yl|yr
    · have yp : y∈shift P H := (mem_union.mp yl).resolve_left
        (fun hs=>by have := sb hs; omega)
      obtain ⟨p,hp,rfl⟩ := mem_image.mp yp
      have pb := mem_range.mp (pfit hp)
      rcases mem_union.mp xl with hs|h
      · rcases mem_union.mp zr with h|h
        · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
          exact ind p hp q hq (Or.inl ⟨x,hs,by omega⟩)
        · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
          exact pl p hp x hs t ht (by omega)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        rcases mem_union.mp zr with h|h
        · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
          exact (res u hu q hq).1 p hp (by omega)
        · obtain ⟨_,_,rfl⟩ := mem_image.mp h
          omega
    · have yq : y∈shift Q (2*H) := (mem_union.mp yr).resolve_right (by
        rintro h
        obtain ⟨_,_,rfl⟩ := mem_image.mp h
        omega)
      obtain ⟨q,hq,rfl⟩ := mem_image.mp yq
      rcases mem_union.mp zr with h|h
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        have ub := mem_range.mp (qfit hu)
        rcases mem_union.mp xl with hs|h
        · have := sb hs; omega
        · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
          exact (res p hp u hu).2 q hq (by omega)
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        rcases mem_union.mp xl with hs|h
        · exact qr q hq x hs t ht (by omega)
        · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
          exact ind p hp q hq (Or.inr ⟨t,ht,by omega⟩)

/-- All conflicts with the two fixed endpoint rows are unary or bipartite.
In particular there are no residual three-candidate constraints. -/
theorem compatible_iff {H : ℕ} {S T P Q : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (af : APFree 3 (S∪shift T H))
    (pin : P⊆T) (qin : Q⊆S) :
    APFree 3 (rows H S T P Q) ↔
      (∀p∈P, AllowedLeft H S T p) ∧ (∀q∈Q, AllowedRight H S T q) ∧
      ∀p∈P,∀q∈Q,¬Edge S T p q := by
  have lc : APFree 3 (S∪shift P H) := by
    intro a d seq
    apply af a d
    intro j hj
    rcases mem_union.mp (seq j hj) with s|r
    · exact mem_union_left _ s
    · obtain ⟨p,hp,e⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image.mpr ⟨p,pin hp,e⟩)
  have rc : APFree 3 (Q∪shift T H) := fun a d seq=>af a d (fun j hj=>
    (mem_union.mp (seq j hj)).elim (fun h=>mem_union_left _ (qin h)) (mem_union_right _))
  rw [unrelated_iff sfit tfit (pin.trans tfit) (qin.trans sfit) lc rc]
  constructor
  · rintro ⟨pl,qr,ind,_⟩
    exact ⟨pl,qr,ind⟩
  · rintro ⟨pl,qr,ind⟩
    refine ⟨pl,qr,ind,?_⟩
    intro p hp q hq
    constructor
    · intro u hu bad
      exact pl u hu q (qin hq) p (pin hp) (by omega)
    · intro v hv bad
      exact qr v hv q (qin hq) p (pin hp) (by omega)

private theorem shift_card (A : Finset ℕ) (b : ℕ) : (shift A b).card=A.card :=
  card_image_of_injective _ (add_left_injective _)

/-- Every independent set in the graph contributes its full number of sites
as a simultaneous gain at doubling. -/
theorem gain {H : ℕ} {S T P Q : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (af : APFree 3 (S∪shift T H))
    (pin : P⊆T) (qin : Q⊆S)
    (pl : ∀p∈P,AllowedLeft H S T p) (qr : ∀q∈Q,AllowedRight H S T q)
    (ind : ∀p∈P,∀q∈Q,¬Edge S T p q) :
    S.card+T.card+P.card+Q.card ≤ r 3 (4*H) := by
  have cap := (compatible_iff sfit tfit af pin qin).mpr ⟨pl,qr,ind⟩
  have sb {x} (h : x∈S) := mem_range.mp (sfit h)
  have tb {x} (h : x∈T) := mem_range.mp (tfit h)
  let L := S∪shift P H
  let R := shift Q (2*H)∪shift T (3*H)
  have lb {x} (hx : x∈L) : x<2*H := by
    rcases mem_union.mp hx with h|h
    · have := sb h; omega
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := tb (pin hp); omega
  have rb {x} (hx : x∈R) : 2*H≤x ∧ x<4*H := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      have := sb (qin hq); omega
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have := tb ht; omega
  have b := le_r (S:=L∪R) (N:=4*H) (by
    intro x hx
    rcases mem_union.mp hx with l|r
    · have := lb l; exact mem_range.mpr (by omega)
    · exact mem_range.mpr (rb r).2) cap
  have d : Disjoint L R := disjoint_left.mpr (fun _ hl hr=>(lb hl).not_ge (rb hr).1)
  have dl : Disjoint S (shift P H) := disjoint_left.mpr (by
    intro x hs h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    have := sb hs; omega)
  have dr : Disjoint (shift Q (2*H)) (shift T (3*H)) := disjoint_left.mpr (by
    intro x h h'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,eq⟩ := mem_image.mp h'
    have := sb (qin hq); omega)
  rw [card_union_of_disjoint d,show L=S∪shift P H from rfl,
    show R=shift Q (2*H)∪shift T (3*H) from rfl,card_union_of_disjoint dl,
    card_union_of_disjoint dr,shift_card,shift_card,shift_card] at b
  omega

/-- Any cover of the residual graph removes just its two endpoint sets.
This includes covers chosen separately on many displacement classes. -/
theorem cover {H : ℕ} {S T P Q X Y : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (af : APFree 3 (S∪shift T H))
    (pin : P⊆T) (qin : Q⊆S)
    (pl : ∀p∈P,AllowedLeft H S T p) (qr : ∀q∈Q,AllowedRight H S T q)
    (hit : ∀p∈P,∀q∈Q,Edge S T p q → p∈X ∨ q∈Y) :
    S.card+T.card+P.card+Q.card ≤ r 3 (4*H)+X.card+Y.card := by
  have g := gain (P:=P\X) (Q:=Q\Y) sfit tfit af
    (fun _ h=>pin (mem_sdiff.mp h).1) (fun _ h=>qin (mem_sdiff.mp h).1)
    (fun p h=>pl p (mem_sdiff.mp h).1) (fun q h=>qr q (mem_sdiff.mp h).1) (by
      intro p hp q hq edge
      exact (hit p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 edge).elim
        (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).2)
  have := card_sdiff_add_card_inter P X
  have := card_sdiff_add_card_inter Q Y
  have := card_le_card (inter_subset_right (s₁:=P) (s₂:=X))
  have := card_le_card (inter_subset_right (s₁:=Q) (s₂:=Y))
  omega

/-- Filling both copies of a set in a period is equivalent to having no
nontrivial three-term progression modulo that exact period. -/
theorem two_copies_iff {m : ℕ} (hm : 0 < m) {B : Finset ℕ} (fit : B⊆range m) :
    APFree 3 (B∪shift B m) ↔
      ThreeAPFree ((B.image (fun x : ℕ => (x : ZMod m))) : Set (ZMod m)) := by
  have small {x} (hx : x∈B) := mem_range.mp (fit hx)
  have left {x} (hx : x∈B) : x∈B∪shift B m := mem_union_left _ hx
  have right {x} (hx : x∈B) : x+m∈B∪shift B m :=
    mem_union_right _ (mem_image_of_mem _ hx)
  constructor
  · intro cap a ha b hb c hc eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have f := (Erdos142BohrUpper.apFree_three_iff _).mp cap
    have e := Erdos142CircularSeams.raw hm (small hx) (small hy) (small hz)
      (show (x:ZMod m)+z=2*y by simpa only [two_mul] using eq)
    rcases e with ordinary|wrap|wrap
    · exact congrArg (fun n : ℕ=>(n:ZMod m)) (f (left hx) (left hy) (left hz) (by omega))
    · have s := f (right hx) (right hy) (left hz) (by omega)
      exact congrArg (fun n : ℕ=>(n:ZMod m)) (show x=y by omega)
    · exact congrArg (fun n : ℕ=>(n:ZMod m)) (f (left hx) (left hy) (right hz) (by omega))
  · intro cap a d line
    let Z := B.image (fun x : ℕ => (x : ZMod m))
    have reduce {x} (hx : x∈B∪shift B m) : (x:ZMod m)∈Z ∧ x<2*m := by
      rcases mem_union.mp hx with base|upper
      · exact ⟨mem_image_of_mem _ base,by have := small base; omega⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp upper
        exact ⟨by simpa [Z] using (mem_image_of_mem (fun n : ℕ=>(n:ZMod m)) hu),
          by have := small hu; omega⟩
    have first := reduce (line 0 (by decide))
    have mid := reduce (line 1 (by decide))
    have last := reduce (line 2 (by decide))
    simp only [zero_mul,one_mul,add_zero] at first mid
    have eq := cap first.1 mid.1 last.1 (by push_cast; ring)
    have zero : (d:ZMod m)=0 := by simpa using eq
    have dvd := (ZMod.natCast_eq_zero_iff d m).mp zero
    by_contra! pos
    have := Nat.le_of_dvd (by omega : 0<d) dvd
    omega

/-- The sites that occur in both copies form a cyclic cap of period 2H.
This limits exactly how much a fixed four-row chart can gain. -/
theorem cyclic_core {H : ℕ} (hp : 0<H) {S T P Q : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (pin : P⊆T) (qin : Q⊆S)
    (free : APFree 3 (rows H S T P Q)) :
    ∃ B : Finset ℕ, B ⊆ S∪shift T H ∧ B.card = P.card+Q.card ∧
      ThreeAPFree ((B.image (fun x : ℕ => (x : ZMod (2*H)))) : Set (ZMod (2*H))) := by
  let B := Q∪shift P H
  have small {q} (h : q∈Q) := mem_range.mp (sfit (qin h))
  have large {p} (h : p∈P) := mem_range.mp (tfit (pin h))
  have sub : B⊆S∪shift T H := by
    intro x hx
    rcases mem_union.mp hx with q|h
    · exact mem_union_left _ (qin q)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ (pin hp))
  have d : Disjoint Q (shift P H) := disjoint_left.mpr (by
    intro x h h'
    obtain ⟨_,_,rfl⟩ := mem_image.mp h'
    have := small h; omega)
  have size : B.card=P.card+Q.card := by
    rw [show B=Q∪shift P H from rfl,card_union_of_disjoint d,shift_card,Nat.add_comm]
  have fit : B⊆range (2*H) := by
    intro x hx
    rcases mem_union.mp hx with q|h
    · have := small q; exact mem_range.mpr (by omega)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := large hp; exact mem_range.mpr (by omega)
  have retain : B∪shift B (2*H)⊆rows H S T P Q := by
    intro x hx
    rcases mem_union.mp hx with l|r
    · rcases mem_union.mp l with q|p
      · exact mem_union_left _ (mem_union_left _ (qin q))
      · exact mem_union_left _ (mem_union_right _ p)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp r
      rcases mem_union.mp hu with q|h
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ q))
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨p,pin hp,by omega⟩))
  exact ⟨B,sub,size,(two_copies_iff (by omega) fit).mp
    (fun a d seq=>free a d (fun j hj=>retain (seq j hj)))⟩

end Erdos142SeamGraph
