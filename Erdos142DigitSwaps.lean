import Erdos142DefectPatterns
import Mathlib.Algebra.BigOperators.Fin

/-! # Simultaneous adjacent-bit swaps at separated positions

Within each octal digit either keep its two low binary positions or exchange
them. A fixed source tuple prescribes every switch at which its displacement
fails to be affine, even if its free top bits are selected afterwards. -/
namespace Erdos142DigitSwaps
open Finset Erdos142General
open scoped Classical

abbrev Word (t : ℕ) := Fin t → Fin 8
abbrev Mask (t : ℕ) := Fin t → Bool

def read {t : ℕ} (w : Word t) : ℕ := (finFunctionFinEquiv w).val

def exchange (u : Fin 8) : Fin 8 :=
  ⟨u.val/4*4+u.val%2*2+u.val/2%2,by fin_cases u <;> decide⟩

private theorem exchange_twice (u : Fin 8) : exchange (exchange u)=u := by fin_cases u <;> decide

def displace (u : Fin 8) : ℤ := ((exchange u).val:ℤ)-u.val

private theorem bound (u : Fin 8) : -1≤displace u ∧ displace u≤1 := by fin_cases u <;> decide

def applyMask {t : ℕ} (s : Mask t) (w : Word t) : Word t :=
  fun i => if s i then exchange (w i) else w i

def place {t : ℕ} (s : Mask t) (w : Word t) (b : Fin 2) :=
  read (applyMask s w)+8^t*b.val

private theorem bit (s : Bool) (u : Fin 8) :
    (((if s then exchange u else u).val:ℕ):ℤ)=u.val+(if s then 1 else 0)*displace u := by
  cases s <;> simp [displace]

theorem place_injective {t : ℕ} (s : Mask t) :
    Function.Injective (fun z : Word t×Fin 2 => place s z.1 z.2) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ eq
  have xp : read (applyMask s x)<8^t := (finFunctionFinEquiv (applyMask s x)).isLt
  have yp : read (applyMask s y)<8^t := (finFunctionFinEquiv (applyMask s y)).isLt
  change read (applyMask s x)+8^t*b.val=read (applyMask s y)+8^t*c.val at eq
  have small := congrArg (·%8^t) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xp,Nat.mod_eq_of_lt yp] at small
  have words : applyMask s x=applyMask s y := finFunctionFinEquiv.injective (Fin.ext small)
  have keys : b=c := Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0<8^t) (Nat.add_left_cancel (small ▸ eq)))
  apply Prod.ext _ keys
  funext i
  have d := congrFun words i
  cases h : s i <;> simp [applyMask,h] at d
  · exact d
  · simpa only [exchange_twice] using congrArg exchange d

theorem place_lt {t : ℕ} (s : Mask t) (w : Word t) (b : Fin 2) : place s w b<2*8^t := by
  have g := (finFunctionFinEquiv (applyMask s w)).isLt
  change read (applyMask s w)<8^t at g
  unfold place
  fin_cases b <;> simp only [mul_zero,mul_one,add_zero] <;> omega

private def weight (v : Bool) : ℤ := if v then 1 else 0

private theorem exact_change {t : ℕ} (s : Mask t) (w : Word t) (b : Fin 2) :
    (place s w b:ℤ)=(read w:ℤ)+∑i,weight (s i)*displace (w i)*8^(i:ℕ) + (8:ℤ)^t*b.val := by
  simp only [place,read,finFunctionFinEquiv_apply,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,applyMask,bit,weight,add_mul,sum_add_distrib]

private theorem unique_digits {t : ℕ} (v : Fin t→ℤ) (sm : ∀i,-8<v i ∧ v i<8)
    (high : ∃u : ℤ, (∑i,v i*8^(i:ℕ))=8^t*u) : ∀i,v i=0 := by
  induction t with
  | zero => exact fun i => Fin.elim0 i
  | succ t ih =>
    obtain ⟨u,hu⟩ := high
    let rest := ∑i : Fin t,v i.succ*8^(i:ℕ)
    have decomp : v 0+8*rest=8*(8^t*u) := by
      rw [Fin.sum_univ_succ] at hu
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ] at hu
      dsimp [rest]
      rw [mul_sum]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hu
    have c : v 0=0 := by have := sm 0; omega
    have r : ∀i : Fin t,v i.succ=0 := ih (fun i => v i.succ) (fun i => sm i.succ)
      ⟨u,by change rest=8^t*u; omega⟩
    exact Fin.cases c r

private def dd (x y z : ℤ) := x+z-2*y

def active {t k : ℕ} (x : Fin k→Word t) (i : Fin t) : Prop :=
  ∃j : ℕ, ∃h : j+2<k,
    dd (displace (x ⟨j,by omega⟩ i)) (displace (x ⟨j+1,by omega⟩ i))
      (displace (x ⟨j+2,h⟩ i))≠0

private def adds (s : Bool) (x y z : Fin 8) : ℤ :=
  weight s * dd (displace x) (displace y) (displace z)

private theorem change_triple {t : ℕ} (s : Mask t) (x y z : Word t) (b c d : Fin 2) :
    dd (place s x b) (place s y c) (place s z d)=
      dd (read x) (read y) (read z)+(∑i,adds (s i) (x i) (y i) (z i)*8^(i:ℕ))+
        8^t*dd b.val c.val d.val := by
  let shift (v : Word t) := ∑i,weight (s i)*displace (v i)*8^(i:ℕ)
  have sums : (∑i,adds (s i) (x i) (y i) (z i)*8^(i:ℕ))=shift x+shift z-2*shift y := by
    dsimp [shift]
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold adds dd
    ring
  rw [sums]
  unfold dd
  rw [exact_change,exact_change,exact_change]
  dsimp only [shift]
  ring

/-- Lifting with a free high bit. A change of orientation of the resulting
progression is allowed. The source tuple must use at least two words. -/
def Viable {t k : ℕ} (x : Fin k→Word t) (s : Mask t) : Prop :=
  (∃u v,x u≠x v) ∧ ∃b : Fin k→Fin 2, ∀j : ℕ, ∀h : j+2<k,
    dd (place s (x ⟨j,by omega⟩) (b ⟨j,by omega⟩))
       (place s (x ⟨j+1,by omega⟩) (b ⟨j+1,by omega⟩))
       (place s (x ⟨j+2,h⟩) (b ⟨j+2,h⟩))=0

/-- All viable masks have the same bit at every active position. -/
theorem pins {t k : ℕ} {x : Fin k→Word t} {s v : Mask t}
    (hs : Viable x s) (hv : Viable x v) : ∀i,active x i → s i=v i := by
  obtain ⟨_,b,hb⟩ := hs
  obtain ⟨_,c,hc⟩ := hv
  rintro i ⟨j,hj,hn⟩
  let x0 := x ⟨j,by omega⟩
  let x1 := x ⟨j+1,by omega⟩
  let x2 := x ⟨j+2,hj⟩
  let num (i : Fin t) := adds (s i) (x0 i) (x1 i) (x2 i)-adds (v i) (x0 i) (x1 i) (x2 i)
  have tiny (n : Fin t) : -8<num n ∧ num n<8 := by
    have a := bound (x0 n); have b := bound (x1 n); have c := bound (x2 n)
    cases e : s n <;> cases f : v n <;> simp [num,adds,weight,dd,e,f] <;> omega
  have bs := hb j hj
  have cs := hc j hj
  rw [change_triple] at bs cs
  let d0 : Fin k := ⟨j,by omega⟩
  let d1 : Fin k := ⟨j+1,by omega⟩
  let d2 : Fin k := ⟨j+2,hj⟩
  have div : ∃u : ℤ, (∑i,num i*8^(i:ℕ))=8^t*u := by
    refine ⟨dd (c d0).val (c d1).val (c d2).val-dd (b d0).val (b d1).val (b d2).val,?_⟩
    simp only [num,sub_mul,sum_sub_distrib]
    dsimp only [x0,x1,x2,d0,d1,d2]
    linear_combination bs-cs
  have eq := unique_digits num tiny div i
  change dd (displace (x0 i)) (displace (x1 i)) (displace (x2 i))≠0 at hn
  cases e : s i <;> cases f : v i <;> simp_all [num,adds,weight]

theorem viable_of_agree {t k : ℕ} {x : Fin k→Word t} {s v : Mask t} (h : Viable x s)
    (same : ∀i,active x i → s i=v i) : Viable x v := by
  obtain ⟨distinct,b,hb⟩ := h
  refine ⟨distinct,b,?_⟩
  intro j hj
  have z := hb j hj
  rw [change_triple] at z ⊢
  let x0 := x ⟨j,by omega⟩
  let x1 := x ⟨j+1,by omega⟩
  let x2 := x ⟨j+2,hj⟩
  have eq (i : Fin t) : adds (v i) (x0 i) (x1 i) (x2 i)=adds (s i) (x0 i) (x1 i) (x2 i) := by
    by_cases act : active x i
    · rw [same i act]
    · have zero : dd (displace (x0 i)) (displace (x1 i)) (displace (x2 i))=0 := by
        by_contra nz
        exact act ⟨j,hj,nz⟩
      simp only [adds,zero,mul_zero]
  dsimp only [x0,x1,x2] at eq
  simpa only [eq] using z

/-- The entire nonempty set of witnesses for a fixed source tuple is one
coordinate subcube of the independent choices. -/
theorem mask_subcube {t k : ℕ} {x : Fin k→Word t} {s v : Mask t} (h : Viable x s) :
    Viable x v ↔ ∀i, active x i → s i=v i :=
  ⟨pins h,viable_of_agree h⟩

noncomputable def freePositions {t k : ℕ} (x : Fin k→Word t) : ℕ :=
  (univ.filter fun i=>¬active x i).card

theorem count_masks {t k : ℕ} {x : Fin k→Word t} {s : Mask t} (h : Viable x s) :
    (univ.filter (Viable x)).card=2^freePositions x := by
  let choices (i : Fin t) : Finset Bool := if active x i then {s i} else univ
  have eq : univ.filter (Viable x)=Fintype.piFinset choices := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,mask_subcube h]
    constructor
    · intro a i
      by_cases hi : active x i <;> simp [choices,hi,fun h=>a i h]
    · intro a i hi
      simpa [choices,hi,eq_comm] using a i
  rw [eq,Fintype.card_piFinset]
  have cards (i : Fin t) : (choices i).card=if ¬active x i then 2 else 1 := by
    by_cases hi : active x i <;> simp [choices,hi]
  simp_rw [cards]
  rw [←Finset.prod_filter]
  simp [freePositions]

/-- If no surviving source tuple is viable, both copies of every surviving word
fit in the doubled interval. This applies to every choice of erasures. -/
theorem pack {t k : ℕ} (hk : 3≤k) (s : Mask t) (D : Finset (Word t))
    (good : ∀x : Fin k→Word t, (∀j,x j∈D) → ¬Viable x s) :
    2*D.card≤r k (2*8^t) := by
  let f (z : Word t×Fin 2) := place s z.1 z.2
  let B := (D×ˢ(univ : Finset (Fin 2))).image f
  have fit : B⊆range (2*8^t) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (place_lt s z.1 z.2)
  have free : APFree k B := by
    intro a d hits
    by_contra nz
    have each (i : Fin k) := mem_image.mp (hits i i.isLt)
    choose z hz using each
    let x (j : Fin k) := (z j).1
    let b (j : Fin k) := (z j).2
    have sites (j : Fin k) : x j∈D := (mem_product.mp (hz j).1).1
    have line (j : Fin k) : place s (x j) (b j)=a+j.val*d := (hz j).2
    apply good x sites
    refine ⟨?_,b,?_⟩
    · by_contra! same
      let u : Fin k := ⟨0,by omega⟩
      let v : Fin k := ⟨1,by omega⟩
      let w : Fin k := ⟨2,by omega⟩
      have e0 := line u
      have e1 := line v
      have e2 := line w
      rw [same v u] at e1
      rw [same w u] at e2
      have one := (b u).isLt
      have two := (b v).isLt
      have three := (b w).isLt
      have bitEq : b u=b v ∨ b v=b w ∨ b u=b w := by
        simp only [Fin.ext_iff]; omega
      dsimp only [u,v,w] at e0 e1 e2 bitEq
      rcases bitEq with h|h|h <;> simp only [h,zero_mul,one_mul,add_zero] at e0 e1 e2 <;> omega
    · intro j hj
      unfold dd
      rw [line,line,line]
      push_cast
      ring
  have q := le_r fit free
  simpa [B,card_image_of_injective _ (place_injective s),Nat.mul_comm,f] using q

/-- Each uncovered viable tuple can be destroyed by erasing its first site. -/
theorem count_for_mask {t k : ℕ} (hk : 3≤k) (s : Mask t) (A : Finset (Word t)) :
    2*A.card≤r k (2*8^t)+2*((Fintype.piFinset fun _ : Fin k => A).filter
      (fun x => Viable x s)).card := by
  let T := (Fintype.piFinset fun _ : Fin k => A).filter (fun x=>Viable x s)
  let first (x : Fin k→Word t) := x ⟨0,by omega⟩
  let erased := T.image first
  let D := A \ erased
  have p := pack hk s D (by
    intro x hx h
    have member : x∈T := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i=> (mem_sdiff.mp (hx i)).1),h⟩
    exact (mem_sdiff.mp (hx ⟨0,by omega⟩)).2 (mem_image_of_mem first member))
  have a : A.card≤D.card+erased.card := card_le_card_sdiff_add_card
  have e : erased.card≤T.card := card_image_le
  change 2*A.card≤r k (2*8^t)+2*T.card
  omega

/-- Across all masks each viable tuple is counted exactly once for every choice
at its inactive positions. In particular sparse tuples can be discarded before
applying this bound to any remaining subfamily of the source. -/
theorem weighted_obstruction {t k : ℕ} (hk : 3≤k) (A : Finset (Word t)) :
    2^t*(2*A.card)≤2^t*r k (2*8^t)+
      2*∑x∈(Fintype.piFinset (fun _ : Fin k=>A)).filter (fun x=>∃s,Viable x s),
        2^freePositions x := by
  let T := Fintype.piFinset fun _ : Fin k=>A
  have count (x : Fin k→Word t) : (univ.filter (Viable x)).card=
      if ∃s,Viable x s then 2^freePositions x else 0 := by
    split_ifs with h
    · obtain ⟨s,hs⟩ := h
      exact count_masks hs
    · have no (s : Mask t) : ¬Viable x s := fun p => h ⟨s,p⟩
      simp [no]
  have exchangeSums : (∑s : Mask t,(T.filter fun x=>Viable x s).card)=
      ∑x∈T.filter (fun x=>∃s,Viable x s),2^freePositions x := by
    simp only [card_filter]
    rw [sum_comm]
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    simpa only [card_filter] using count x
  have h := sum_le_sum (s:=univ) (fun (s : Mask t) _ => count_for_mask hk s A)
  change (∑_s : Mask t,2*A.card) ≤ ∑s : Mask t,(r k (2*8^t)+2*(T.filter fun x=>Viable x s).card) at h
  rw [sum_add_distrib] at h
  rw [←mul_sum (s:=univ) (f:=fun s : Mask t => (T.filter (fun x=>Viable x s)).card),exchangeSums] at h
  simpa [T,Mask] using h

theorem read_injective (t : ℕ) : Function.Injective (read (t:=t)) := by
  intro x y e
  exact finFunctionFinEquiv.injective (Fin.ext e)

noncomputable def fromInterval {t : ℕ} (A : Finset ℕ) : Finset (Word t) :=
  univ.filter fun w=>read w∈A

theorem fromInterval_image {t : ℕ} {A : Finset ℕ} (fit : A⊆range (8^t)) :
    (fromInterval (t:=t) A).image read=A := by
  ext y
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hw).2
  · intro hy
    let n : Fin (8^t) := ⟨y,mem_range.mp (fit hy)⟩
    let w : Word t := finFunctionFinEquiv.symm n
    have e : read w=y := by simp [w,read,n]
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,e ▸ hy⟩,e⟩

theorem fromInterval_card {t : ℕ} {A : Finset ℕ} (fit : A⊆range (8^t)) :
    (fromInterval (t:=t) A).card=A.card := by
  exact (card_image_of_injective _ (read_injective t)).symm.trans
    (congrArg card (fromInterval_image fit))

/-- Near-maximal sources with a doubling loss have a matching of viable tuples
for each one of the exponentially many masks. The vertices are the original
interval sites, so disjointness here is independent of the choice of new top bits. -/
theorem matching {t k : ℕ} (hk : 3≤k) (s : Mask t) (A : Finset ℕ) (fit : A⊆range (8^t)) :
    ∃M : Finset (Finset ℕ), (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      (∀S∈M, ∃x : Fin k→Word t, (∀j,read (x j)∈A) ∧ Viable x s ∧ S=univ.image (read ∘ x)) ∧
      2*A.card ≤ r k (2*8^t)+2*k*M.card := by
  let F := A.powerset.filter fun S=>∃x : Fin k→Word t,
    (∀j,read (x j)∈A) ∧ Viable x s ∧ S=univ.image (read ∘ x)
  have sizes (S) (hS : S∈F) : S.Nonempty ∧ S.card≤k := by
    obtain ⟨x,_,_,rfl⟩ := (mem_filter.mp hS).2
    exact ⟨⟨_,mem_image_of_mem (read ∘ x) (mem_univ (⟨0,by omega⟩ : Fin k))⟩,
      card_image_le.trans_eq (by simp)⟩
  obtain ⟨M,sub,disjoint,hits,budget⟩ := Erdos142DefectPatterns.maximal F k sizes
  refine ⟨M,disjoint,fun S hS => (mem_filter.mp (sub hS)).2,?_⟩
  let marks := M.biUnion id
  let D := A \ marks
  have fitD : D⊆range (8^t) := sdiff_subset.trans fit
  have p := pack hk s (fromInterval (t:=t) D) (by
    intro x hx hv
    have memD (j : Fin k) : read (x j)∈D := (mem_filter.mp (hx j)).2
    have memA (j : Fin k) : read (x j)∈A := (mem_sdiff.mp (memD j)).1
    have feature : univ.image (read ∘ x) ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (by
      intro y hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hy; exact memA j),x,memA,hv,rfl⟩
    obtain ⟨y,hy,marked⟩ := hits _ feature
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (mem_sdiff.mp (memD j)).2 marked)
  rw [fromInterval_card fitD] at p
  have h : A.card≤D.card+marks.card := card_le_card_sdiff_add_card
  change marks.card≤k*M.card at budget
  rw [Nat.mul_assoc]
  omega


end Erdos142DigitSwaps
