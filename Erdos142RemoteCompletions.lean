import Erdos142Erasure
import Erdos142FoldTransfer

/-! Replacing a short interval by a reflected extremizer bounds the number of
sites which have no completion of a specified minimum step in the source. -/
namespace Erdos142RemoteCompletions
open Finset Erdos142General

/-- All other sites of a progression of step at least h belong to A. -/
def Blocked (k h : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ a d i : ℕ, 0<d ∧ h≤d ∧ i<k ∧ x=a+i*d ∧ ∀j<k,j≠i → a+j*d∈A

private def patch (W C : Finset ℕ) (s : ℕ) := W.filter (fun x => ∃c∈C,x+c=s)

private theorem patch_free {k : ℕ} (hk : 0<k) (W C : Finset ℕ) (cap : APFree k C)
    (s : ℕ) : APFree k (patch W C s) := by
  intro a d row
  have get (j : ℕ) (hj : j<k) : ∃c∈C,a+j*d+c=s := (mem_filter.mp (row j hj)).2
  obtain ⟨w,_,eqw⟩ := get (k-1) (by omega)
  apply cap w d
  intro j hj
  obtain ⟨v,hv,eqv⟩ := get (k-1-j) (by omega)
  have e : (k-1-j)*d+j*d=(k-1)*d := by
    rw [←Nat.add_mul,show k-1-j+j=k-1 by omega]
  exact (show w+j*d=v by omega) ▸ hv

private def rim (A : Finset ℕ) (k h s : ℕ) :=
  A.filter (fun y=>y≤s+k*h ∧ s≤y+k*h)

private theorem place {k N h : ℕ} (hk : 0<k) (A W C : Finset ℕ) (asub : A⊆range N)
    (wsub : W⊆range N) (csub : C⊆range h) (af : APFree k A) (cf : APFree k C)
    (safe : ∀x∈W,¬Blocked k h A x) (s : ℕ) :
    A.card+(patch W C s).card ≤ r k N+(rim A k h s).card := by
  classical
  let chop := rim A k h s
  let add := patch W C s
  let rest := A\chop
  have old {x : ℕ} (hx : x∈rest) : x∈A ∧ ¬(x≤s+k*h ∧ s≤x+k*h) := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact ⟨ha,fun e=>hn (mem_filter.mpr ⟨ha,e⟩)⟩
  have small {x : ℕ} (hx : x∈add) : x≤s ∧ s<x+h := by
    obtain ⟨_,c,hc,eq⟩ := mem_filter.mp hx
    have := mem_range.mp (csub hc)
    omega
  have hh : h≤k*h := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right h hk
  have dis : Disjoint rest add := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨lo,hi⟩ := small hy
    exact (old hx).2 ⟨by omega,by omega⟩
  have cell := patch_free hk W C cf s
  have free : APFree k (rest∪add) := by
    intro a d row
    by_cases hit : ∃i<k,a+i*d∈add
    · obtain ⟨i,hi,xi⟩ := hit
      by_cases long : h≤d
      · by_contra ne
        apply safe _ (mem_filter.mp xi).1
        refine ⟨a,d,i,by omega,long,hi,rfl,?_⟩
        intro j hj ji
        rcases mem_union.mp (row j hj) with left|right
        · exact (old left).1
        · obtain ⟨il,iu⟩ := small xi
          obtain ⟨jl,ju⟩ := small right
          rcases lt_or_gt_of_ne ji with hji|hij
          · have q := Nat.mul_le_mul_right d hji
            rw [Nat.succ_mul] at q
            omega
          · have q := Nat.mul_le_mul_right d hij
            rw [Nat.succ_mul] at q
            omega
      · apply cell a d
        intro j hj
        rcases mem_union.mp (row j hj) with left|right
        · obtain ⟨il,iu⟩ := small xi
          have jm := Nat.mul_le_mul hj.le (Nat.le_of_not_ge long)
          have pad : i*d+h≤k*h := by
            have bound := Nat.mul_le_mul_right h hi
            rw [Nat.succ_mul] at bound
            exact (Nat.add_le_add_right (Nat.mul_le_mul_left i (by omega : d≤h)) h).trans bound
          exact ((old left).2 ⟨by omega,by omega⟩).elim
        · exact right
    · apply af a d
      intro j hj
      rcases mem_union.mp (row j hj) with left|right
      · exact (old left).1
      · exact (hit ⟨j,hj,right⟩).elim
  have inside : rest∪add⊆range N := by
    intro x hx
    rcases mem_union.mp hx with left|right
    · exact asub (old left).1
    · exact wsub (mem_filter.mp right).1
  have bound := le_r inside free
  rw [card_union_of_disjoint dis] at bound
  have sub : chop⊆A := filter_subset _ _
  have sz : rest.card+chop.card=A.card := card_sdiff_add_card_eq_card sub
  change A.card+add.card≤r k N+chop.card
  omega

private theorem patch_sum {N h : ℕ} (C W : Finset ℕ) (csub : C⊆range h) (wsub : W⊆range N) : ∑s∈range (N+h),(patch W C s).card=W.card*C.card := by
  classical
  calc
    _ = ∑s∈range (N+h),∑x∈W, (if ∃c∈C,x+c=s then 1 else 0 : ℕ) := by simp [patch]
    _ = ∑x∈W,∑s∈range (N+h), (if ∃c∈C,x+c=s then 1 else 0 : ℕ) := sum_comm
    _ = ∑_x∈W,C.card := by
      apply sum_congr rfl
      intro x hx
      simp only [sum_boole,Nat.cast_id]
      have eq : (range (N+h)).filter (fun s=>∃c∈C,x+c=s)=C.image (x+·) := by
        ext s
        constructor
        · intro hs
          exact mem_image.mpr (mem_filter.mp hs).2
        · intro hs
          obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add (mem_range.mp (wsub hx))
            (mem_range.mp (csub hc))),c,hc,rfl⟩
      rw [eq,card_image_of_injective _ (fun _ _ e=>Nat.add_left_cancel e)]
    _ = _ := by simp

private theorem rim_charge (k h N : ℕ) (A : Finset ℕ) : ∑s∈range (N+h),(rim A k h s).card≤(2*(k*h)+1)*A.card := by
  classical
  calc
    _ = ∑s∈range (N+h),∑x∈A, (if x≤s+k*h ∧ s≤x+k*h then 1 else 0 : ℕ) := by simp [rim]
    _ = ∑x∈A,∑s∈range (N+h), (if x≤s+k*h ∧ s≤x+k*h then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑_x∈A, (2*(k*h)+1) := by
      apply sum_le_sum
      intro x _
      simp only [sum_boole,Nat.cast_id]
      have sub : (range (N+h)).filter (fun s=>x≤s+k*h ∧ s≤x+k*h)⊆Icc (x-k*h) (x+k*h) :=
        fun s hs=>mem_Icc.mpr ⟨by have := (mem_filter.mp hs).2;omega,(mem_filter.mp hs).2.2⟩
      have count := card_le_card sub
      rw [Nat.card_Icc] at count
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Averaged local replacement. The source need not be an exact maximum and
the test set may occupy any part of the target interval. -/
theorem remote {k N h : ℕ} (hk : 0<k) (A W : Finset ℕ) (asub : A⊆range N)
    (af : APFree k A) (wsub : W⊆range N) (safe : ∀x∈W,¬Blocked k h A x) :
    W.card*r k h ≤ (N+h)*(r k N-A.card)+(2*(k*h)+1)*A.card := by
  classical
  obtain ⟨C,csub,cf,sz⟩ := r_spec hk h
  have total := patch_sum C W csub wsub
  have charge := rim_charge k h N A
  have difference := Nat.sub_add_cancel (le_r asub af)
  have each (s : ℕ) : (patch W C s).card ≤ (r k N-A.card)+(rim A k h s).card := by
    have compare := place hk A W C asub wsub csub af cf safe s
    omega
  have summed := sum_le_sum (s:=range (N+h)) (fun s _=>each s)
  rw [total,sz,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at summed
  exact summed.trans (Nat.add_le_add_left charge _)

/-- All other sites lie in the source and the step avoids the listed
half-open intervals of length h. -/
def BlockedAway (k h : ℕ) (M A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ a d i : ℕ, 0<d ∧ h≤d ∧ (∀q∈M,d<q ∨ q+h≤d) ∧ i<k ∧ x=a+i*d ∧
    ∀j<k,j≠i → a+j*d∈A

private def halo (A : Finset ℕ) (h s q : ℕ) := A.filter (fun y=>
  (y+q≤s ∧ s≤y+q+2*h) ∨ (s+q≤y+h ∧ y≤s+q+h))

private theorem halo_cost (A : Finset ℕ) (N h q : ℕ) :
    ∑s∈range (N+h),(halo A h s q).card≤(4*h+2)*A.card := by
  classical
  let near (y s : ℕ) := (y+q≤s ∧ s≤y+q+2*h) ∨ (s+q≤y+h ∧ y≤s+q+h)
  have one (y : ℕ) : ((range (N+h)).filter (near y)).card≤4*h+2 := by
    have sub : (range (N+h)).filter (near y)⊆Icc (y+q) (y+q+2*h) ∪ Icc (y-(q+h)) (y+h-q) := by
      intro s hs
      rcases (mem_filter.mp hs).2 with u|v
      · exact mem_union_left _ (mem_Icc.mpr u)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    simp only [Nat.card_Icc] at bound
    omega
  calc
    _ = ∑s∈range (N+h),∑y∈A,(if near y s then 1 else 0 : ℕ) := by simp [halo,near]
    _ = ∑y∈A,∑s∈range (N+h),(if near y s then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑_y∈A,(4*h+2) := by
      apply sum_le_sum
      intro y _
      simpa only [sum_boole,Nat.cast_id] using one y
    _ = _ := by simp [Nat.mul_comm]

/-- The test also forces progressions with steps outside an arbitrary family of
short intervals. Each further interval costs at most (4h+2)|A| incidences. -/
theorem away {k N h : ℕ} (hk : 2≤k) (M A W : Finset ℕ) (asub : A⊆range N)
    (af : APFree k A) (wsub : W⊆range N) (safe : ∀x∈W,¬BlockedAway k h M A x) :
    W.card*r k h ≤ (N+h)*(r k N-A.card)+
      ((2*(k*h)+1)+(4*h+2)*M.card)*A.card := by
  classical
  obtain ⟨C,csub,cf,sz⟩ := r_spec (by omega : 0<k) h
  let extra s := M.biUnion (halo A h s)
  have each (s : ℕ) : (patch W C s).card ≤
      (r k N-A.card)+(rim A k h s).card+(extra s).card := by
    let B := A\extra s
    let J := patch W C s
    have bfit : B⊆range N := sdiff_subset.trans asub
    have bcap : APFree k B := fun a d row=>af a d (fun j hj=>(mem_sdiff.mp (row j hj)).1)
    have no (x : ℕ) (hx : x∈J) : ¬Blocked k h B x := by
      rintro ⟨a,d,i,hd,dh,hi,rfl,row⟩
      obtain ⟨wx,c,hc,sc⟩ := mem_filter.mp hx
      have cl := mem_range.mp (csub hc)
      apply safe _ wx
      refine ⟨a,d,i,hd,dh,?_,hi,rfl,fun j hj ne=>(mem_sdiff.mp (row j hj ne)).1⟩
      intro q hq
      by_contra! inc
      by_cases zero : i=0
      · subst i
        obtain ⟨old,far⟩ := mem_sdiff.mp (row 1 (by omega) (by decide))
        apply far
        apply mem_biUnion.mpr
        refine ⟨q,hq,mem_filter.mpr ⟨old,Or.inr ?_⟩⟩
        simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at *
        exact ⟨by omega,by omega⟩
      · obtain ⟨old,far⟩ := mem_sdiff.mp (row (i-1) (by omega) (by omega))
        have eq : (i-1)*d+d=i*d := by rw [←Nat.succ_mul,show (i-1).succ=i by omega]
        apply far
        apply mem_biUnion.mpr
        exact ⟨q,hq,mem_filter.mpr ⟨old,Or.inl ⟨by omega,by omega⟩⟩⟩
    have place' := place (by omega : 0<k) B J C bfit ((filter_subset _ _).trans wsub) csub bcap cf no s
    have twice : patch J C s=J := by
      ext x
      exact ⟨fun hx=>(mem_filter.mp hx).1,fun hx=>mem_filter.mpr ⟨hx,(mem_filter.mp hx).2⟩⟩
    rw [twice] at place'
    have trim : (rim B k h s).card≤(rim A k h s).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have loss : A.card≤B.card+(extra s).card := card_le_card_sdiff_add_card
    have deficit := Nat.sub_add_cancel (le_r asub af)
    change J.card≤_
    omega
  have extraCost : ∑s∈range (N+h),(extra s).card≤((4*h+2)*M.card)*A.card := calc
    _ ≤ ∑s∈range (N+h),∑q∈M,(halo A h s q).card := sum_le_sum (fun _ _=>card_biUnion_le)
    _ = ∑q∈M,∑s∈range (N+h),(halo A h s q).card := sum_comm
    _ ≤ ∑_q∈M,(4*h+2)*A.card := sum_le_sum (fun q _=>halo_cost A N h q)
    _ = _ := by simp [Nat.mul_left_comm,Nat.mul_assoc]
  have sum := sum_le_sum (s:=range (N+h)) (fun s _=>each s)
  simp only [patch_sum C W csub wsub,sz,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at sum
  rw [Nat.add_mul (2*(k*h)+1),←Nat.add_assoc]
  exact sum.trans (Nat.add_le_add (Nat.add_le_add_left (rim_charge k h N A) _) extraCost)

/-- A completion satisfying a constraint involving both its marked site and
its integer common difference. -/
def Permitted (k h : ℕ) (accept : ℕ→ℕ→Prop) (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ a d i : ℕ, 0<d ∧ h≤d ∧ accept x d ∧ i<k ∧ x=a+i*d ∧ ∀j<k,j≠i → a+j*d∈A

/-- Local replacement against a family of forbidden direction laws. A test
selects a set of extra old sites to delete for each shift. Each old site is
charged at most H times. -/
theorem transport {k N h H : ℕ} (hk : 0<k) (accept : ℕ→ℕ→Prop) (hit : ℕ→ℕ→Prop)
    (rowHit : ∀s a d i : ℕ,h≤d → i<k → a+i*d≤s → s<a+i*d+h → ¬accept (a+i*d) d →
      ∃j<k,j≠i ∧ hit s (a+j*d))
    (cost : ∀y (S : Finset ℕ),(∀s∈S,hit s y) → S.card≤H)
    (A W : Finset ℕ) (asub : A⊆range N) (af : APFree k A) (wsub : W⊆range N)
    (safe : ∀x∈W,¬Permitted k h accept A x) :
    W.card*r k h≤(N+h)*(r k N-A.card)+(2*(k*h)+1+H)*A.card := by
  classical
  obtain ⟨C,csub,cf,sz⟩ := r_spec hk h
  let extra (s : ℕ) := A.filter (hit s)
  have each (s : ℕ) : (patch W C s).card≤
      (r k N-A.card)+(rim A k h s).card+(extra s).card := by
    let B := A\extra s
    let J := patch W C s
    have bfit : B⊆range N := sdiff_subset.trans asub
    have bcap : APFree k B := fun a d row=>af a d (fun j hj=>(mem_sdiff.mp (row j hj)).1)
    have no (x : ℕ) (hx : x∈J) : ¬Blocked k h B x := by
      rintro ⟨a,d,i,hd,dh,hi,rfl,row⟩
      obtain ⟨wx,c,hc,sc⟩ := mem_filter.mp hx
      have cl := mem_range.mp (csub hc)
      apply safe _ wx
      refine ⟨a,d,i,hd,dh,?_,hi,rfl,fun j hj ne=>(mem_sdiff.mp (row j hj ne)).1⟩
      by_contra deny
      obtain ⟨j,hj,ne,del⟩ := rowHit s a d i dh hi (by omega) (by omega) deny
      obtain ⟨ha,hn⟩ := mem_sdiff.mp (row j hj ne)
      exact hn (mem_filter.mpr ⟨ha,del⟩)
    have placed := place hk B J C bfit ((filter_subset _ _).trans wsub) csub bcap cf no s
    have twice : patch J C s=J := by
      ext x
      exact ⟨fun hx=>(mem_filter.mp hx).1,fun hx=>mem_filter.mpr ⟨hx,(mem_filter.mp hx).2⟩⟩
    rw [twice] at placed
    have trim : (rim B k h s).card≤(rim A k h s).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have loss : A.card≤B.card+(extra s).card := card_le_card_sdiff_add_card
    have deficit := Nat.sub_add_cancel (le_r asub af)
    change J.card≤_
    omega
  have other : ∑s∈range (N+h),(extra s).card≤H*A.card := calc
    _ = ∑s∈range (N+h),∑y∈A,(if hit s y then 1 else 0 : ℕ) := by simp [extra]
    _ = ∑y∈A,∑s∈range (N+h),(if hit s y then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑_y∈A,H := by
      apply sum_le_sum
      intro y _
      simp only [sum_boole,Nat.cast_id]
      exact cost y _ (fun s hs=>(mem_filter.mp hs).2)
    _ = _ := by simp [Nat.mul_comm]
  have comparison := sum_le_sum (s:=range (N+h)) (fun s _=>each s)
  simp only [patch_sum C W csub wsub,sz,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at comparison
  rw [Nat.add_mul (2*(k*h)+1),←Nat.add_assoc]
  exact comparison.trans (Nat.add_le_add (Nat.add_le_add_left (rim_charge k h N A) _) other)

/-- One vertex is in the test set and all other vertices are in the source. -/
def Edge (k h : ℕ) (accept : ℕ→ℕ→Prop) (A W E : Finset ℕ) : Prop :=
  ∃x∈W, x∈E ∧ Permitted k h accept (A∩E) x

/-- Many distinct interior targets must have disjoint remote completions when
the translated short extremizer gains more than the cost of clearing the
neighborhood. The bound also records the original extremal deficit. -/
theorem matching_of_estimate {k N h H : ℕ} (accept : ℕ→ℕ→Prop)
    (test : ∀B V : Finset ℕ,B⊆range N → APFree k B → V⊆range N →
      (∀x∈V,¬Permitted k h accept B x) → V.card*r k h≤(N+h)*(r k N-B.card)+H*B.card)
    (A W : Finset ℕ) (asub : A⊆range N)
    (af : APFree k A) (wsub : W⊆range N) :
    ∃ C, Folds.Matching k (Edge k h accept A W) (A∪W) C ∧
      W.card*r k h ≤ (N+h)*(r k N-A.card)+H*A.card+
        (N+h+r k h)*(k*C.card) := by
  classical
  let good := Folds.Matching k (Edge k h accept A W) (A∪W)
  let pool := (A∪W).powerset.powerset.filter good
  have empty : (∅ : Finset (Finset ℕ))∈pool := by simp [pool,good,Folds.Matching]
  obtain ⟨C,inC,maxC⟩ := pool.exists_max_image card ⟨∅,empty⟩
  have legal : good C := (mem_filter.mp inC).2
  let D := C.biUnion id
  have cost : D.card≤k*C.card := calc
    _ ≤ ∑E∈C,E.card := card_biUnion_le
    _ ≤ ∑_E∈C,k := sum_le_sum (fun E he=>(legal.1 E he).2.1)
    _ = _ := by simp [Nat.mul_comm]
  have safe : ∀x∈W\D,¬Permitted k h accept (A\D) x := by
    intro x hx witness
    obtain ⟨a,d,i,hd,hstep,ok,hi,rfl,row⟩ := witness
    let E := (range k).image (fun j=>a+j*d)
    have term (j : ℕ) (hj : j<k) : a+j*d∈E := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    have sub : E⊆(A∪W)\D := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      by_cases eq : j=i
      · subst j
        exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      · obtain ⟨ha,nn⟩ := mem_sdiff.mp (row j (mem_range.mp hj) eq)
        exact mem_sdiff.mpr ⟨mem_union_left _ ha,nn⟩
    have edge : Edge k h accept A W E := ⟨_,(mem_sdiff.mp hx).1,term i hi,_,_,_,hd,hstep,ok,hi,rfl,
      fun j hj neq=>mem_inter.mpr ⟨(mem_sdiff.mp (row j hj neq)).1,term j hj⟩⟩
    have apart (U : Finset ℕ) (hu : U∈C) : Disjoint E U := disjoint_left.mpr
      (fun z hz hu' => (mem_sdiff.mp (sub hz)).2 (mem_biUnion.mpr ⟨U,hu,hu'⟩))
    have fresh : E∉C := fun h=>disjoint_left.mp (apart E h) (term i hi) (term i hi)
    have larger : good (insert E C) := by
      constructor
      · intro U hu
        rcases mem_insert.mp hu with rfl|inC
        · exact ⟨sub.trans sdiff_subset,card_image_le.trans_eq (card_range k),edge⟩
        · exact legal.1 U inC
      · intro U hu V hv ne
        rcases mem_insert.mp hu with rfl|inU <;> rcases mem_insert.mp hv with rfl|inV
        · exact (ne rfl).elim
        · exact apart V inV
        · exact (apart U inU).symm
        · exact legal.2 U inU V inV ne
    have offer : insert E C∈pool := mem_filter.mpr ⟨mem_powerset.mpr
      (fun U hu=>mem_powerset.mpr (larger.1 U hu).1),larger⟩
    have no := maxC _ offer
    rw [card_insert_of_notMem fresh] at no
    omega
  have packed := test (A\D) (W\D) (sdiff_subset.trans asub)
    (fun a d row=>af a d (fun j hj=>(mem_sdiff.mp (row j hj)).1)) (sdiff_subset.trans wsub) safe
  have Wloss : W.card≤(W\D).card+D.card := card_le_card_sdiff_add_card
  have Aloss : A.card≤(A\D).card+D.card := card_le_card_sdiff_add_card
  have rA := le_r asub af
  have smallA : (A\D).card≤A.card := card_le_card sdiff_subset
  have diff : r k N-(A\D).card≤r k N-A.card+D.card := by omega
  refine ⟨C,legal,?_⟩
  calc
    W.card*r k h ≤ ((W\D).card+D.card)*r k h := Nat.mul_le_mul_right _ Wloss
    _ = (W\D).card*r k h+D.card*r k h := Nat.add_mul ..
    _ ≤ (N+h)*(r k N-(A\D).card)+H*(A\D).card+D.card*r k h :=
      Nat.add_le_add_right packed _
    _ ≤ (N+h)*(r k N-A.card+D.card)+H*A.card+D.card*r k h :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ diff) (Nat.mul_le_mul_left _ smallA)) _
    _ = (N+h)*(r k N-A.card)+H*A.card+(N+h+r k h)*D.card := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _

/-- A matching of ordinary remote completions. -/
theorem matching {k N h : ℕ} (hk : 0<k) (A W : Finset ℕ) (asub : A⊆range N)
    (af : APFree k A) (wsub : W⊆range N) :
    ∃ C, Folds.Matching k (Edge k h (fun _ _=>True) A W) (A∪W) C ∧
      W.card*r k h≤(N+h)*(r k N-A.card)+(2*(k*h)+1)*A.card+(N+h+r k h)*(k*C.card) := by
  apply matching_of_estimate _ _ A W asub af wsub
  intro B V bs bf vs safe
  apply remote hk B V bs bf vs
  simpa only [Permitted,Blocked,true_and] using safe

end Erdos142RemoteCompletions
