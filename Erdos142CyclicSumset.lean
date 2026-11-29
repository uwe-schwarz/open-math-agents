import Erdos142CircularSeams

/-! # The ordinary sumset of a maximum cyclic cap

Two translated copies can delete different sets of obstructing middles.
The surviving copies are disjoint and jointly form a cap. -/

namespace Erdos142CyclicSumset
open Finset Erdos142General.Periodic
open scoped Classical Pointwise

private def Mid {d : ℕ} (A : Finset (ZMod d)) : Prop :=
  ∀x∈A, ∀y∈A, ∀z∈A, x+z=y+y → x=y

private theorem mid_iff {d : ℕ} [NeZero d] (A : Finset (ZMod d)) :
    CyclicFree 3 (d-1) d A ↔ Mid A := by
  constructor
  · intro h x hx y hy z hz eq
    let s := y-x
    have f := h x s.val (by have := ZMod.val_lt s; omega) (by
      intro j hj
      interval_cases j
      · simpa using hx
      · simpa [s] using hy
      · simp only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val,s]
        convert hz using 1; linear_combination -eq)
    have f' : s=0 := by rw [←ZMod.natCast_zmod_val s,f,Nat.cast_zero]
    exact (sub_eq_zero.mp f').symm
  · intro h a s bound sites
    have p := h a (by simpa using sites 0 (by decide)) (a+(s:ZMod d))
      (by simpa using sites 1 (by decide)) (a+2*(s:ZMod d))
      (by simpa using sites 2 (by decide)) (by ring)
    have z : (s:ZMod d)=0 := by linear_combination -p
    have hd := NeZero.pos d
    simpa [ZMod.val_natCast_of_lt (show s<d by omega)] using congrArg ZMod.val z

/-- Number of the two signed sumset tests passed at a given midpoint. -/
noncomputable def hit {G : Type*} [CommRing G] [DecidableEq G] (A : Finset G) (y s : G) : ℕ :=
  (if y+y+s∈A+A then 1 else 0)+(if y+y-s∈A+A then 1 else 0)

theorem path_of_midpoints {G : Type*} [Add G] [DecidableEq G] (E T : Finset G)
    (same : ∀ x y z, x∈E∪T → y∈E∪T → z∈E∪T → x+z=y+y →
      (x∈E ↔ y∈E) ∧ (y∈E ↔ z∈E)) :
    ∀k, 3≤k → ∀w : ℕ→G, (∀j<k, w j∈E∪T) →
      (∀j,j+2<k → w j+w (j+2)=w (j+1)+w (j+1)) →
      (∀j<k, w j∈E) ∨ (∀j<k, w j∈T) := by
  intro k hk w sites eq
  have adjacent (j : ℕ) (hj : j+2<k) :
      (w j∈E ↔ w (j+1)∈E) ∧ (w (j+1)∈E ↔ w (j+2)∈E) :=
    same _ _ _ (sites _ (by omega)) (sites _ (by omega)) (sites _ hj) (eq j hj)
  have level (j : ℕ) (hj : j<k) : w 0∈E ↔ w j∈E := by
    induction j with
    | zero => rfl
    | succ j ih =>
      cases j with
      | zero => exact (adjacent 0 (by omega)).1
      | succ i => exact (ih (by omega)).trans (adjacent i hj).2
  by_cases he : w 0∈E
  · exact Or.inl (fun j hj => (level j hj).mp he)
  · exact Or.inr (fun j hj => (mem_union.mp (sites j hj)).resolve_left (fun hy => he ((level j hj).mpr hy)))

/-- Different exclusions in the two translates make each consecutive
midpoint triple monochromatic. -/
theorem sheets {G : Type*} [CommRing G] [DecidableEq G] (A : Finset G) (s : G) :
    ∃ E⊆A, ∃ F⊆A, Disjoint E (F.image (·+s)) ∧
      (∀k, 3≤k → ∀w : ℕ→G, (∀j<k, w j∈E∪F.image (·+s)) →
        (∀j,j+2<k → w j+w (j+2)=w (j+1)+w (j+1)) →
        (∀j<k, w j∈E) ∨ (∀j<k, w j∈F.image (·+s))) ∧
      2*A.card≤E.card+F.card+∑y∈A,(hit A y s+hit A y (s+s)) := by
  classical
  let E := A.filter (fun y => y+y-s∉A+A ∧ y+y-(s+s)∉A+A)
  let F := A.filter (fun y => y+y+s∉A+A ∧ y+y+(s+s)∉A+A)
  let T := F.image (·+s)
  let C := E∪T
  have Esub : E⊆A := filter_subset _ _
  have Fsub : F⊆A := filter_subset _ _
  have right (y) (hy : y∈F) : y+y+s∉A+A ∧ y+y+(s+s)∉A+A := (mem_filter.mp hy).2
  have left (y) (hy : y∈E) : y+y-s∉A+A ∧ y+y-(s+s)∉A+A := (mem_filter.mp hy).2
  have dis : Disjoint E T := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    apply (left _ hx).1
    exact mem_add.mpr ⟨_,Esub hx,_,Fsub hy,by abel⟩
  have repr (x) (hx : x∈C) : (∃u∈E,x=u) ∨ (∃u∈F,x=u+s) := by
    rcases mem_union.mp hx with h|h
    · exact Or.inl ⟨x,h,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨u,hu,rfl⟩
  have same (x y z : G) (hx : x∈C) (hy : y∈C) (hz : z∈C) (eq : x+z=y+y) :
      (x∈E ↔ y∈E) ∧ (y∈E ↔ z∈E) := by
    have outside (u : G) (hu : u∈F) : u+s∉E :=
      fun he => disjoint_left.mp dis he (mem_image.mpr ⟨u,hu,rfl⟩)
    rcases repr x hx with ⟨x',hx',ex⟩|⟨x',hx',ex⟩ <;>
      rcases repr y hy with ⟨y',hy',ey⟩|⟨y',hy',ey⟩ <;>
      rcases repr z hz with ⟨z',hz',ez⟩|⟨z',hz',ez⟩
    all_goals
      simp only [ex,ey,ez] at eq ⊢
      have xA : x'∈A := by first | exact Esub hx' | exact Fsub hx'
      have zA : z'∈A := by first | exact Esub hz' | exact Fsub hz'
    · simp [hx',hy',hz']
    · exact ((left _ hy').1 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · exact ((right _ hy').2 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · exact ((right _ hy').1 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · exact ((left _ hy').1 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · exact ((left _ hy').2 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · exact ((right _ hy').1 (mem_add.mpr ⟨_,xA,_,zA,by linear_combination eq⟩)).elim
    · simp [outside _ hx',outside _ hy',outside _ hz']
  refine ⟨E,Esub,F,Fsub,dis,?_,?_⟩
  · exact path_of_midpoints E T same
  · have test (y : G) : 2 ≤
        (if y+y-s∉A+A ∧ y+y-(s+s)∉A+A then 1 else 0)+
        (if y+y+s∉A+A ∧ y+y+(s+s)∉A+A then 1 else 0)+
        (hit A y s + hit A y (s+s)) := by
      by_cases p : y+y+s∈A+A <;> by_cases q : y+y+(s+s)∈A+A <;>
        by_cases m : y+y-s∈A+A <;> by_cases n : y+y-(s+s)∈A+A <;> simp [hit,p,q,m,n]
    have total := sum_le_sum (s:=A) (fun y _ => test y)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id] at total
    simpa [E,F,Nat.mul_comm,sum_add_distrib] using total

/-- Keeping different sources on each of the two sheets gives a cap whose
cardinality plus the number of marked middles is at least twice the input size. -/
theorem two_sheets_all {d k : ℕ} [NeZero d] (hk : 3≤k) (A : Finset (ZMod d))
    (free : CyclicFree k (d-1) d A) (s : ZMod d) :
    ∃C : Finset (ZMod d), CyclicFree k (d-1) d C ∧
      2*A.card ≤ C.card+∑y∈A,(hit A y s + hit A y (s+s)) := by
  classical
  obtain ⟨E,Esub,F,Fsub,dis,path,count⟩ := sheets A s
  refine ⟨E∪F.image (·+s),?_,?_⟩
  · intro a h bound sites
    obtain e|f := path k hk (fun j => a+((j*h:ℕ):ZMod d)) sites (by
      intro j _; push_cast; ring)
    · exact free a h bound (fun j hj => Esub (e j hj))
    · apply free (a-s) h bound
      intro j hj
      obtain ⟨v,hv,eq⟩ := mem_image.mp (f j hj)
      apply Fsub
      convert hv using 1
      linear_combination -eq
  · rwa [card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective _)]

theorem two_sheets {d : ℕ} [NeZero d] (A : Finset (ZMod d))
    (free : CyclicFree 3 (d-1) d A) (s : ZMod d) :
    ∃C : Finset (ZMod d), CyclicFree 3 (d-1) d C ∧ 2*A.card≤C.card+∑y∈A,(hit A y s+hit A y (s+s)) := two_sheets_all (by decide : 3≤3) A free s

/-- Maximality forces the four signed tests to hit at least one source
cardinality in total, at every individual choice of s. -/
theorem required_hits_all {d k : ℕ} [NeZero d] (hk : 3≤k) (A : Finset (ZMod d))
    (free : CyclicFree k (d-1) d A)
    (maximal : ∀C : Finset (ZMod d), CyclicFree k (d-1) d C → C.card≤A.card) (s : ZMod d) :
    A.card≤∑y∈A,(hit A y s+hit A y (s+s)) := by
  obtain ⟨C,hC,num⟩ := two_sheets_all hk A free s
  have := maximal C hC
  omega

theorem required_hits {d : ℕ} [NeZero d] (A : Finset (ZMod d))
    (free : CyclicFree 3 (d-1) d A) (maximal : ∀C : Finset (ZMod d), CyclicFree 3 (d-1) d C → C.card≤A.card) (s : ZMod d) :
    A.card≤∑y∈A,(hit A y s+hit A y (s+s)) :=
  required_hits_all (by decide : 3≤3) A free maximal s

/-- Every maximum cyclic cap at an odd modulus has ordinary
sumset of density at least one quarter. -/
theorem quarter_all {d k : ℕ} [NeZero d] (hk : 3≤k) (coprime : Nat.Coprime 2 d)
    (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A)
    (maximal : ∀C : Finset (ZMod d), CyclicFree k (d-1) d C → C.card≤A.card) :
    d≤4*(A+A).card := by
  classical
  have pos : 0<A.card := by
    have sing : CyclicFree 3 (d-1) d {0} := (mid_iff _).mpr (by
      intro x hx y hy z hz he
      simp_all)
    have h := maximal {0} (fun a s hs sites => sing a s hs (fun j hj => sites j (by omega)))
    simpa using h
  have inj : Function.Injective (fun s : ZMod d => s+s) := by
    have u : IsUnit ((2:ℕ):ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr coprime
    intro x y e
    exact u.mul_right_inj.mp (by simpa [two_mul] using e)
  have per (f : ZMod d → ZMod d) (one : Function.Injective f) :
    (∑s : ZMod d, if f s∈A+A then 1 else (0:ℕ))≤(A+A).card := by
    rw [sum_boole]
    let K := univ.filter fun s : ZMod d => f s∈A+A
    change K.card≤_
    rw [←card_image_of_injective K one]
    exact card_le_card (fun _ h => by obtain ⟨s,hs,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hs).2)
  have row (y : ZMod d) : (∑s : ZMod d, (hit A y s+hit A y (s+s)))≤4*(A+A).card := by
    simp only [hit,sum_add_distrib]
    have a := per (fun s => y+y+s) (fun _ _ e => add_left_cancel e)
    have b := per (fun s => y+y-s) (fun _ _ e => sub_right_inj.mp e)
    have c := per (fun s => y+y+(s+s)) (fun _ _ e => inj (add_left_cancel e))
    have f := per (fun s => y+y-(s+s)) (fun _ _ e => inj (sub_right_inj.mp e))
    omega
  have bound : d*A.card≤A.card*(4*(A+A).card) := calc
    _ = ∑_s : ZMod d,A.card := by simp [ZMod.card]
    _ ≤ ∑ s : ZMod d, ∑y∈A, (hit A y s+hit A y (s+s)) :=
      sum_le_sum (fun s _ => required_hits_all hk A free maximal s)
    _ = ∑y∈A,∑s : ZMod d,(hit A y s+hit A y (s+s)) := sum_comm
    _ ≤ ∑_∈A,4*(A+A).card := sum_le_sum (fun y _ => row y)
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm d A.card] using bound) pos

theorem quarter {d : ℕ} [NeZero d] (coprime : Nat.Coprime 2 d)
    (A : Finset (ZMod d)) (free : CyclicFree 3 (d-1) d A)
    (maximal : ∀C : Finset (ZMod d), CyclicFree 3 (d-1) d C → C.card≤A.card) :
    d≤4*(A+A).card := quarter_all (by decide) coprime A free maximal

open Erdos142CircularSeams

private theorem arms {d t : ℕ} (small : 0<t ∧ t<d) (ok : ℕ → Prop)
    (period : ∀u, ok u → ok (u+d)) {u v : ℕ} (hu : u<d) (hv : v<d)
    (modulo : (u+v)%d=t) (one : ok u) (two : ok v) :
    t≤2*span (d+t) 0 ok := by
  by_cases low : u+v<d
  · rw [Nat.mod_eq_of_lt low] at modulo
    by_cases order : u≤v
    · have s := span_ge (d:=d+t) (t:=0) (by omega : u+d<d+t) (by omega : v<d+t)
        (by omega) (period u one) two
      omega
    · have s := span_ge (d:=d+t) (t:=0) (by omega : u<d+t) (by omega : v+d<d+t)
        (by omega) one (period v two)
      omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at modulo
    have s := span_ge (d:=d+t) (t:=0) (by omega : u<d+t) (by omega : v<d+t)
      (by omega) one two
    omega

/-- Every marked middle incurs at least half the gap length in its arc. -/
theorem mark_cost {d t : ℕ} [NeZero d] (small : 0<t ∧ t<d) (A : Finset (ZMod d)) (y : ZMod d) :
    t*hit A y (t:ZMod d) ≤ 2*(plus A (d+t) y+minus A (d+t) y) := by
  have east (he : y+y+(t:ZMod d)∈A+A) : t≤2*plus A (d+t) y := by
    obtain ⟨x,hx,z,hz,eq⟩ := mem_add.mp he
    apply arms small (fun u => y+(u:ZMod d)∈A) (fun u h => by simpa using h)
      (u:=(x-y).val) (v:=(z-y).val) (ZMod.val_lt _) (ZMod.val_lt _)
    · have e : (((x-y).val+(z-y).val:ℕ):ZMod d)=(t:ZMod d) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination eq
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt small.2] using congrArg ZMod.val e
    · simpa using hx
    · simpa using hz
  have west (he : y+y-(t:ZMod d)∈A+A) : t≤2*minus A (d+t) y := by
    obtain ⟨x,hx,z,hz,eq⟩ := mem_add.mp he
    apply arms small (fun u => y-(u:ZMod d)∈A) (fun u h => by simpa using h)
      (u:=(y-x).val) (v:=(y-z).val) (ZMod.val_lt _) (ZMod.val_lt _)
    · have e : (((y-x).val+(y-z).val:ℕ):ZMod d)=(t:ZMod d) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination -eq
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt small.2] using congrArg ZMod.val e
    · simpa using hx
    · simpa using hz
  unfold hit
  split_ifs <;> simp_all <;> omega

/-- On a maximum cap, normalized seam costs at t and 2t cannot both be
less than one quarter of the source cardinality. -/
theorem consecutive_cost_all {d k t : ℕ} [NeZero d] (hk : 3≤k) (ht : 0<t) (small : 2*t<d)
    (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A)
    (maximal : ∀C : Finset (ZMod d), CyclicFree k (d-1) d C → C.card≤A.card) :
    t*A.card ≤ 2*(∑y∈A,(plus A (d+t) y+minus A (d+t) y))+
      ∑y∈A,(plus A (d+2*t) y+minus A (d+2*t) y) := by
  have h := Nat.mul_le_mul_left t (required_hits_all hk A free maximal (t:ZMod d))
  rw [mul_sum] at h
  apply h.trans
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have a := mark_cost (t:=t) ⟨ht,by omega⟩ A y
  have b := mark_cost (t:=2*t) ⟨by omega,small⟩ A y
  rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ZMod d)*(t:ZMod d)=(t:ZMod d)+(t:ZMod d) by ring] at b
  nlinarith only [a,b]

theorem consecutive_cost {d t : ℕ} [NeZero d] (ht : 0<t) (small : 2*t<d)
    (A : Finset (ZMod d)) (free : CyclicFree 3 (d-1) d A)
    (maximal : ∀C : Finset (ZMod d), CyclicFree 3 (d-1) d C → C.card≤A.card) :
    t*A.card ≤ 2*(∑y∈A,(plus A (d+t) y+minus A (d+t) y))+
      ∑y∈A,(plus A (d+2*t) y+minus A (d+2*t) y) :=
  consecutive_cost_all (by decide : 3≤3) ht small A free maximal

end Erdos142CyclicSumset
