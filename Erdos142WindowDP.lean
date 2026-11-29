import Erdos142FiniteCycles

/-! # Dynamic programming for finite words with bounded progression steps -/
namespace Erdos142WindowDP

open Finset Erdos142General Erdos142General.Periodic Erdos142FiniteCycles

/-- Remove the first letter, translating all surviving sites down one. -/
def tail (S : Finset ℕ) : Finset ℕ := (S.erase 0).image (·-1)

@[simp] theorem mem_tail {x : ℕ} {S : Finset ℕ} : x∈tail S ↔ x+1∈S := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hz := (mem_erase.mp hi).1
    rw [show i-1+1=i by omega]
    exact (mem_erase.mp hi).2
  · exact fun h=>mem_image.mpr ⟨x+1,mem_erase.mpr ⟨by omega,h⟩,by omega⟩

/-- Prepend an empty or occupied letter. -/
def cons (b : Bool) (S : Finset ℕ) : Finset ℕ :=
  if b then insert 0 (S.image (·+1)) else S.image (·+1)

@[simp] theorem zero_cons {b : Bool} {S : Finset ℕ} : 0∈cons b S ↔ b=true := by
  cases b <;> simp [cons]

@[simp] theorem succ_cons {x : ℕ} {b : Bool} {S : Finset ℕ} :
    x+1∈cons b S ↔ x∈S := by cases b <;> simp [cons]

theorem cons_tail (S : Finset ℕ) : cons (decide (0∈S)) (tail S)=S := by
  ext x
  cases x <;> simp

theorem card_cons (b : Bool) (S : Finset ℕ) :
    (cons b S).card=S.card+(if b then 1 else 0) := by
  have sz : (S.image (·+1)).card=S.card := card_image_of_injective _ (fun a c h=>by omega)
  cases b <;> simp [cons,sz]

def attach (M : ℕ) (H B : Finset ℕ) : Finset ℕ := H ∪ B.image (M+·)

theorem attach_left {M x : ℕ} {H B : Finset ℕ} (hx : x<M) :
    x∈attach M H B ↔ x∈H := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact h
    · obtain ⟨z,hz,eq⟩ := mem_image.mp h
      omega
  · exact mem_union_left _

@[simp] theorem attach_right {M : ℕ} {H B : Finset ℕ} (fit : H⊆range M) (x : ℕ) :
    M+x∈attach M H B ↔ x∈B := by
  simp only [attach,mem_union,mem_image,Nat.add_right_inj,exists_eq_right]
  constructor
  · rintro (h|h)
    · have := mem_range.mp (fit h)
      omega
    · exact h
  · exact Or.inr

def appendBit (M : ℕ) (H : Finset ℕ) (b : Bool) : Finset ℕ :=
  if b then insert M H else H

theorem append_fit {M : ℕ} {H : Finset ℕ} (fit : H⊆range M) (b : Bool) :
    appendBit M H b ⊆ range (M+1) := by
  cases b <;> simp only [appendBit,Bool.false_eq_true,ite_false,ite_true]
  · exact fun x hx=>mem_range.mpr (by have := mem_range.mp (fit hx); omega)
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx <;> apply mem_range.mpr
    · omega
    · have := mem_range.mp (fit hx)
      omega

theorem tail_fit {M : ℕ} {S : Finset ℕ} (fit : S⊆range (M+1)) :
    tail S⊆range M := by
  intro x hx
  exact mem_range.mpr (by have := mem_range.mp (fit (mem_tail.mp hx)); omega)

theorem cons_fit {L : ℕ} {S : Finset ℕ} (fit : S⊆range L) (b : Bool) :
    cons b S ⊆range (L+1) := by
  intro x hx
  cases x with
  | zero => exact mem_range.mpr (by omega)
  | succ x => exact mem_range.mpr (by have := mem_range.mp (fit (succ_cons.mp hx)); omega)

theorem front {M : ℕ} {H B : Finset ℕ} (fit : H⊆range M) (b : Bool) :
    attach M H (cons b B) ∩ range (M+1)=appendBit M H b := by
  ext x
  rcases lt_trichotomy x M with lo|eq|hi
  · simp only [mem_inter,attach_left lo,mem_range,show x<M+1 by omega,and_true]
    cases b <;> simp [appendBit,lo.ne]
  · subst x
    have hM : M∉H := fun h=>(Nat.lt_irrefl _ (mem_range.mp (fit h)))
    simp only [mem_inter,mem_range,show M<M+1 by omega,and_true]
    have atM := attach_right (B:=cons b B) fit 0
    simp only [Nat.add_zero,zero_cons] at atM
    rw [atM]
    cases b <;> simp [appendBit,hM]
  · have outside (hm : x∈appendBit M H b) := mem_range.mp (append_fit fit b hm)
    simp only [mem_inter,mem_range,show ¬ x<M+1 by omega,and_false,false_iff]
    exact fun h=>by have := outside h; omega

theorem shift_attach {M : ℕ} {H B : Finset ℕ} (fit : H⊆range M) (b : Bool) :
    tail (attach M H (cons b B))=attach M (tail (appendBit M H b)) B := by
  ext x
  rw [mem_tail]
  by_cases lo : x<M
  · rw [attach_left lo,mem_tail]
    have eq := Finset.ext_iff.mp (front (B:=B) fit b) (x+1)
    simpa only [mem_inter,mem_range,show x+1<M+1 by omega,and_true] using eq
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lo)
    rw [attach_right (tail_fit (append_fit fit b)),Nat.add_assoc,attach_right fit,succ_cons]

theorem local_split {k D : ℕ} (S : Finset ℕ) :
    LocalFree k D S ↔ LocalFree k D (S∩range ((k-1)*D+1)) ∧ LocalFree k D (tail S) := by
  constructor
  · intro hf
    constructor
    · exact fun a d hd h=>hf a d hd (fun j hj=>(mem_inter.mp (h j hj)).1)
    · intro a d hd h
      exact hf (a+1) d hd (fun j hj=>by
        have sj := mem_tail.mp (h j hj)
        rwa [show a+1+j*d=a+j*d+1 by omega])
  · rintro ⟨head,next⟩ a d hd h
    cases a with
    | zero =>
      apply head 0 d hd
      intro j hj
      exact mem_inter.mpr ⟨h j hj,mem_range.mpr (by have := Nat.mul_le_mul (show j≤k-1 by omega) hd; omega)⟩
    | succ a =>
      apply next a d hd
      intro j hj
      apply mem_tail.mpr
      simpa only [show a+1+j*d=a+j*d+1 by omega] using h j hj

theorem peel {k D : ℕ} {H B : Finset ℕ} (fit : H⊆range ((k-1)*D)) (b : Bool) :
    LocalFree k D (attach ((k-1)*D) H (cons b B)) ↔
      LocalFree k D (appendBit ((k-1)*D) H b) ∧
      LocalFree k D (attach ((k-1)*D) (tail (appendBit ((k-1)*D) H b)) B) := by
  rw [local_split,front fit,shift_attach fit]

def continuations (k D L : ℕ) (H : Finset ℕ) : Finset (Finset ℕ) :=
  let M := (k-1)*D
  (range L).powerset.filter (fun B=>wordTest k D (M+L) (attach M H B))

private def opt (k D L : ℕ) (H : Finset ℕ) : ℕ :=
  (continuations k D L H).sup Finset.card

private theorem continuation_iff {k D L : ℕ} (hk : 0<k) {H B : Finset ℕ}
    (fit : H⊆range ((k-1)*D)) :
    B∈continuations k D L H ↔ B⊆range L ∧ LocalFree k D (attach ((k-1)*D) H B) := by
  have joined (hb : B⊆range L) : attach ((k-1)*D) H B⊆range ((k-1)*D+L) := by
    intro i hi
    rcases mem_union.mp hi with old|new
    · exact mem_range.mpr (by have := mem_range.mp (fit old); omega)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp new
      exact mem_range.mpr (by have := mem_range.mp (hb hj); omega)
  simp only [continuations,mem_filter,mem_powerset]
  constructor
  · exact fun ⟨h,t⟩=>⟨h,(test_iff hk (joined h)).mp t⟩
  · exact fun ⟨h,t⟩=>⟨h,(test_iff hk (joined h)).mpr t⟩

private theorem opt_spec {k D : ℕ} (hk : 0<k) {H : Finset ℕ} (fit : H⊆range ((k-1)*D))
    (ok : LocalFree k D H) (L : ℕ) :
    ∃B : Finset ℕ, B⊆range L ∧ LocalFree k D (attach ((k-1)*D) H B) ∧
      B.card=opt k D L H := by
  let S := continuations k D L H
  have ne : S.Nonempty := ⟨∅,(continuation_iff hk fit).mpr ⟨empty_subset _,by simpa [attach] using ok⟩⟩
  obtain ⟨B,hb,hmax⟩ := S.exists_max_image Finset.card ne
  obtain ⟨hb1,hb2⟩ := (continuation_iff hk fit).mp hb
  exact ⟨B,hb1,hb2,le_antisymm (le_sup (f:=Finset.card) hb) (Finset.sup_le hmax)⟩

private theorem opt_bound {k D L : ℕ} (hk : 0<k) {H B : Finset ℕ}
    (fit : H⊆range ((k-1)*D)) (hb : B⊆range L) (ok : LocalFree k D (attach ((k-1)*D) H B)) :
    B.card≤opt k D L H :=
  le_sup (f:=Finset.card) ((continuation_iff hk fit).mpr ⟨hb,ok⟩)

private theorem extend_bound {k D L : ℕ} (hk : 0<k) {H : Finset ℕ}
    (fit : H⊆range ((k-1)*D)) (b : Bool) (ok : LocalFree k D (appendBit ((k-1)*D) H b)) :
    opt k D L (tail (appendBit ((k-1)*D) H b))+(if b then 1 else 0)≤opt k D (L+1) H := by
  have tfit := tail_fit (append_fit fit b)
  obtain ⟨B,hb,word,sz⟩ := opt_spec hk tfit ((local_split _).mp ok).2 L
  have h := opt_bound hk fit (cons_fit hb b) ((peel fit b).mpr ⟨ok,word⟩)
  rwa [card_cons,sz] at h

/-- One Bellman step, using the previous row's values at the successor histories. -/
def step (k D : ℕ) (previous : Finset ℕ→ℕ) (H : Finset ℕ) : ℕ :=
  let M := (k-1)*D
  let skip := previous (tail H)
  if wordTest k D (M+1) (insert M H) then
    max skip (previous (tail (insert M H))+1)
  else skip

private theorem opt_succ {k D : ℕ} (hk : 0<k) {H : Finset ℕ} (fit : H⊆range ((k-1)*D))
    (ok : LocalFree k D H) (L : ℕ) :
    opt k D (L+1) H=step k D (opt k D L) H := by
  let M := (k-1)*D
  have tested : wordTest k D (M+1) (insert M H)=true ↔ LocalFree k D (insert M H) :=
    test_iff hk (append_fit fit true)
  have lower0 : opt k D L (tail H)≤opt k D (L+1) H := by
    simpa [appendBit] using extend_bound (L:=L) hk fit false ok
  have lower1 (h : LocalFree k D (insert M H)) : opt k D L (tail (insert M H))+1≤opt k D (L+1) H :=
    extend_bound hk fit true h
  change _=if wordTest k D (M+1) (insert M H) then _ else _
  apply le_antisymm
  · obtain ⟨B,hb,hf,sz⟩ := opt_spec hk fit ok (L+1)
    let b := decide (0∈B)
    have eq : cons b (tail B)=B := cons_tail B
    rw [←eq] at hf
    obtain ⟨head,next⟩ := (peel fit b).mp hf
    have bound := opt_bound hk (tail_fit (append_fit fit b)) (tail_fit hb) next
    have size : (tail B).card+(if b then 1 else 0)=opt k D (L+1) H := by rw [←card_cons,eq,sz]
    rw [←size]
    cases hb' : b with
    | false =>
      simp only [hb',appendBit,Bool.false_eq_true,ite_false,Nat.add_zero] at bound ⊢
      split
      · exact bound.trans (le_max_left _ _)
      · exact bound
    | true =>
      have h1 : LocalFree k D (insert M H) := by simpa [hb',appendBit,M] using head
      rw [ite_eq_left (tested.mpr h1)]
      simp only [hb',appendBit,ite_true] at bound ⊢
      exact (Nat.add_le_add_right bound 1).trans (le_max_right _ _)
  · split
    · rename_i test
      exact max_le lower0 (lower1 (tested.mp test))
    · exact lower0

/-- Grow feasible prefixes one position at a time. The empty-letter branch reuses
the old prefix, and the occupied-letter branch is kept only when admissible. -/
def prefixes (k D : ℕ) : ℕ→Finset (Finset ℕ)
  | 0 => {∅}
  | L+1 =>
    let old := prefixes k D L
    old ∪ (old.filter (fun H=>wordTest k D (L+1) (insert L H))).image (insert L)

theorem mem_prefixes {k D L : ℕ} (hk : 0<k) (H : Finset ℕ) :
    H∈prefixes k D L ↔ H⊆range L ∧ LocalFree k D H := by
  induction L generalizing H with
  | zero =>
    have emptyFree : LocalFree k D ∅ := fun a d hd h=>False.elim (notMem_empty _ (h 0 hk))
    simp only [prefixes,mem_singleton,range_zero,subset_empty]
    constructor
    · rintro rfl
      exact ⟨rfl,emptyFree⟩
    · exact And.left
  | succ L ih =>
    simp only [prefixes,mem_union,mem_image,mem_filter]
    constructor
    · rintro (old|⟨T,⟨old,h⟩,rfl⟩)
      · obtain ⟨fit,free⟩ := (ih _).mp old
        exact ⟨(append_fit fit false),free⟩
      · have fit := append_fit ((ih _).mp old).1 true
        exact ⟨fit,(test_iff hk fit).mp h⟩
    · rintro ⟨fit,free⟩
      by_cases last : L∈H
      · right
        have fit0 : H.erase L⊆range L := by
          intro x hx
          exact mem_range.mpr (by have := mem_range.mp (fit (mem_of_mem_erase hx)); have := (mem_erase.mp hx).1; omega)
        have free0 : LocalFree k D (H.erase L) :=
          fun a d hd h=>free a d hd (fun j hj=>mem_of_mem_erase (h j hj))
        have eq := insert_erase last
        exact ⟨H.erase L,⟨(ih _).mpr ⟨fit0,free0⟩,by rw [eq]; exact (test_iff hk fit).mpr free⟩,eq⟩
      · left
        apply (ih _).mpr ⟨?_,free⟩
        intro x hx
        exact mem_range.mpr (by have := mem_range.mp (fit hx); have : x≠L := fun e=>last (e ▸ hx); omega)

theorem prefixes_histories {k : ℕ} (hk : 0<k) (D : ℕ) :
    prefixes k D ((k-1)*D)=histories k D := by
  ext H
  rw [mem_prefixes hk]
  simp only [histories,mem_filter,mem_powerset]
  constructor
  · rintro ⟨fit,free⟩
    exact ⟨fit,fun a ha d hd h=>free a d (by have := mem_range.mp hd; omega)
      (fun j hj=>h j (mem_range.mpr hj))⟩
  · rintro ⟨fit,good⟩
    refine ⟨fit,?_⟩
    intro a d hd h
    have start : a∈H := by simpa using h 0 hk
    exact good a (fit start) d (mem_range.mpr (by omega)) (fun j hj=>h j (mem_range.mp hj))

def lookup (row : Finset (Finset ℕ × ℕ)) (H : Finset ℕ) : ℕ :=
  (row.filter (fun p=>p.1=H)).sup Prod.snd

private theorem lookup_image (states : Finset (Finset ℕ)) (f : Finset ℕ→ℕ)
    {H : Finset ℕ} (member : H∈states) :
    lookup (states.image (fun S=>(S,f S))) H=f H := by
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨p0,p1⟩ := mem_filter.mp hp
    obtain ⟨T,hm,rfl⟩ := mem_image.mp p0
    change T=H at p1
    simp [p1]
  · unfold lookup
    apply le_sup (f:=Prod.snd) (b:=(H,f H))
    exact mem_filter.mpr ⟨mem_image_of_mem (fun S=>(S,f S)) member,rfl⟩

/-- Store a single value for each history. Each row uses just its predecessor. -/
def table (k D : ℕ) (states : Finset (Finset ℕ)) : ℕ→Finset (Finset ℕ × ℕ)
  | 0 => states.image (fun H=>(H,0))
  | L+1 =>
    let old := table k D states L
    states.image (fun H=>(H,step k D (lookup old) H))

private theorem table_spec {k D : ℕ} (hk : 0<k) (L : ℕ) (H : Finset ℕ)
    (fit : H⊆range ((k-1)*D)) (ok : LocalFree k D H) :
    lookup (table k D (prefixes k D ((k-1)*D)) L) H=opt k D L H := by
  let M := (k-1)*D
  let S := prefixes k D M
  have member : H∈S := (mem_prefixes hk _).mpr ⟨fit,ok⟩
  induction L generalizing H with
  | zero =>
    rw [table,lookup_image _ _ member]
    obtain ⟨B,hb,_,sz⟩ := opt_spec hk fit ok 0
    have empty : B=∅ := by simpa using hb
    simpa [empty] using sz
  | succ L ih =>
    rw [table,lookup_image _ _ member,opt_succ hk fit ok L]
    have child (b : Bool) (good : LocalFree k D (appendBit M H b)) :
        lookup (table k D S L) (tail (appendBit M H b))=opt k D L (tail (appendBit M H b)) := by
      have hf := tail_fit (append_fit fit b)
      have ok' := ((local_split _).mp good).2
      exact ih _ hf ok' ((mem_prefixes hk _).mpr ⟨hf,ok'⟩)
    have skip : lookup (table k D S L) (tail H)=opt k D L (tail H) := child false ok
    unfold step
    dsimp only
    change (if wordTest k D (M+1) (insert M H) then _ else _)=_
    split
    · rename_i allow
      have tok : LocalFree k D (insert M H) := (test_iff hk (append_fit fit true)).mp allow
      have take : lookup (table k D S L) (tail (insert M H))=opt k D L (tail (insert M H)) :=
        child true tok
      change max (lookup (table k D S L) (tail H)) (lookup (table k D S L) (tail (insert M H))+1)=_
      simp only [M,S,skip,take,allow] at *
    · rename_i deny
      simpa only [M,S,deny,ite_false] using skip

/-- Compute the maximum by finite integer operations on the history table. -/
def maximum (k D L : ℕ) : ℕ :=
  let states := prefixes k D ((k-1)*D)
  lookup (table k D states L) ∅

private theorem translated {k D M : ℕ} (hk : 0<k) (B : Finset ℕ) :
    LocalFree k D (attach M ∅ B) ↔ LocalFree k D B := by
  have sub : (∅:Finset ℕ)⊆range M := empty_subset _
  constructor
  · intro h a d hd seq
    apply h (M+a) d hd
    intro j hj
    rw [Nat.add_assoc,attach_right sub]
    exact seq j hj
  · intro h a d hd seq
    have occupied : a∈attach M ∅ B := by simpa using seq 0 hk
    have ma : M≤a := by
      by_contra! hi
      exact notMem_empty _ ((attach_left hi).mp occupied)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ma
    apply h s d hd
    intro j hj
    have := seq j hj
    rwa [Nat.add_assoc,attach_right sub] at this

theorem maximum_eq {k : ℕ} (hk : 0<k) (D L : ℕ) : maximum k D L=localMax k D L := by
  have emptyFree : LocalFree k D ∅ := fun a d hd h=>False.elim (notMem_empty _ (h 0 hk))
  rw [maximum,table_spec hk L _ (empty_subset _) emptyFree]
  apply le_antisymm
  · obtain ⟨B,hb,free,sz⟩ := opt_spec hk (empty_subset _) emptyFree L
    rw [←sz]
    exact local_le_max hk hb ((translated hk _).mp free)
  · obtain ⟨B,hb,free,sz⟩ := local_spec (D:=D) hk L
    rw [←sz]
    exact opt_bound hk (empty_subset _) hb ((translated hk _).mpr free)

/-- When the trial word fits in one history, its legal prefixes are cheaper
to generate directly than the full table of possible incoming histories. -/
def wordMaximum (k D L : ℕ) : ℕ :=
  if L≤(k-1)*D+1 then (prefixes k D L).sup Finset.card else maximum k D L

theorem wordMaximum_eq {k : ℕ} (hk : 0<k) (D L : ℕ) : wordMaximum k D L=localMax k D L := by
  unfold wordMaximum
  split
  · apply le_antisymm
    · apply Finset.sup_le
      intro B member
      obtain ⟨fit,free⟩ := (mem_prefixes hk B).mp member
      exact local_le_max hk fit free
    · obtain ⟨B,hb,free,sz⟩ := local_spec (D:=D) hk L
      rw [←sz]
      exact le_sup (f:=Finset.card) ((mem_prefixes hk _).mpr ⟨hb,free⟩)
  · exact maximum_eq hk D L

theorem prefix_card_le {k D : ℕ} (hk : 0<k) {t : ℕ} (ht : t≤(k-1)*D) :
    (prefixes k D t).card≤historyBound k D := by
  apply card_le_card
  rw [←prefixes_histories hk]
  intro H hm
  obtain ⟨fit,free⟩ := (mem_prefixes hk H).mp hm
  exact (mem_prefixes hk H).mpr ⟨fit.trans (range_mono ht),free⟩

private theorem prefixes_nonempty (k D : ℕ) (t : ℕ) : (prefixes k D t).Nonempty := by
  induction t with
  | zero => exact ⟨∅,mem_singleton_self _⟩
  | succ t ih => exact ih.mono (subset_union_left)

def periodicValue (k D : ℕ) : ℚ :=
  let states := prefixes k D ((k-1)*D)
  let C := states.card
  let L := D*C^2+1
  reconstruct C L (lookup (table k D states L) ∅) (card_pos.mpr (prefixes_nonempty k D _))

theorem periodicValue_eq {k : ℕ} (hk : 2≤k) (D : ℕ) :
    (periodicValue k D:ℝ)=rho k D := by
  rw [←value_eq hk]
  apply congrArg (fun q : ℚ=>(q:ℝ))
  have size : (prefixes k D ((k-1)*D)).card=historyBound k D :=
    congrArg Finset.card (prefixes_histories (by omega) D)
  unfold periodicValue value
  dsimp only
  simp only [size]
  change reconstruct _ (trialLength k D) (maximum k D (trialLength k D)) _ = _
  rw [maximum_eq (by omega : 0<k)]


/-- Read a row of the bounded-step dynamic program at a prescribed history. -/
def rowValue (k D L : ℕ) (H : Finset ℕ) : ℕ :=
  lookup (table k D (prefixes k D ((k-1)*D)) L) H

private theorem advance {k D t u x y : ℕ} (hk : 0<k)
    (bound : ∀H∈prefixes k D ((k-1)*D), opt k D t H+x≤opt k D u H+y) :
    ∀H∈prefixes k D ((k-1)*D), opt k D (t+1) H+x≤opt k D (u+1) H+y := by
  intro H member
  let M := (k-1)*D
  obtain ⟨fit,ok⟩ := (mem_prefixes hk _).mp member
  rw [opt_succ hk fit ok,opt_succ hk fit ok]
  have child (b : Bool) (admit : LocalFree k D (appendBit M H b)) :=
    bound (tail (appendBit M H b)) ((mem_prefixes hk _).mpr
      ⟨tail_fit (append_fit fit b),((local_split _).mp admit).2⟩)
  have skip : opt k D t (tail H)+x≤opt k D u (tail H)+y := child false ok
  unfold step
  dsimp only
  split
  · rename_i test
    have h : LocalFree k D (insert M H) := (test_iff hk (append_fit fit true)).mp test
    have next : opt k D t (tail (insert M H))+x≤opt k D u (tail (insert M H))+y := child true h
    dsimp [M] at next
    omega
  · exact skip

private theorem propagate {k D t u x y : ℕ} (hk : 0<k)
    (bound : ∀H∈prefixes k D ((k-1)*D), opt k D t H+x≤opt k D u H+y) (j : ℕ) :
    ∀H∈prefixes k D ((k-1)*D), opt k D (t+j) H+x≤opt k D (u+j) H+y := by
  induction j with
  | zero => exact bound
  | succ j ih => exact advance hk ih

private theorem from_row {k D t u x y : ℕ} (hk : 0<k)
    (bound : ∀H∈prefixes k D ((k-1)*D), rowValue k D t H+x≤rowValue k D u H+y) :
    ∀H∈prefixes k D ((k-1)*D), opt k D t H+x≤opt k D u H+y := by
  intro H member
  obtain ⟨fit,hf⟩ := (mem_prefixes hk _).mp member
  simpa only [rowValue,table_spec hk _ _ fit hf] using bound H member

private theorem parallel {k D t u x y : ℕ} (hk : 0<k)
    (bound : ∀H∈prefixes k D ((k-1)*D), rowValue k D t H+x≤rowValue k D u H+y)
    (j : ℕ) : localMax k D (t+j)+x≤localMax k D (u+j)+y := by
  have emptyFree : LocalFree k D ∅ := fun a d hd h=>False.elim (notMem_empty _ (h 0 hk))
  have member := (mem_prefixes (D:=D) (L:=(k-1)*D) hk ∅).mpr ⟨empty_subset _,emptyFree⟩
  have h := propagate hk (from_row hk bound) j ∅ member
  have empty (L : ℕ) : opt k D L ∅=localMax k D L :=
    (table_spec hk L ∅ (empty_subset _) emptyFree).symm.trans (maximum_eq hk D L)
  rwa [empty,empty] at h

/-- A componentwise comparison of two computed rows bounds the limiting
density from above. -/
theorem row_upper {k D a h c : ℕ} (hk : 0<k) (hh : 0<h)
    (bound : ∀H∈prefixes k D ((k-1)*D), rowValue k D (a+h) H≤rowValue k D a H+c) :
    rho k D≤(c:ℝ)/h := by
  have all (j : ℕ) : localMax k D (a+j*h)≤localMax k D a+j*c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have move := parallel (x:=0) (y:=c) hk (by simpa only [Nat.add_zero] using bound) (j*h)
      simp only [Nat.add_zero] at move
      rw [show a+h+j*h=a+(j+1)*h by ring] at move
      exact move.trans (by rw [Nat.succ_mul j c]; omega)
  apply (le_div_iff₀ (by exact_mod_cast hh : 0<(h:ℝ))).mpr
  by_contra! bigger
  obtain ⟨j,large⟩ := exists_nat_gt ((localMax k D a:ℝ)/(rho k D*h-c))
  have gap : 0<rho k D*h-c := by linarith
  have jl := (div_lt_iff₀ gap).mp large
  have jp : 0<j := by
    contrapose! jl
    have : j=0 := by omega
    simp [this]
  have len : 0<a+j*h := by positivity
  have upper := (le_div_iff₀ (by exact_mod_cast len : 0<((a+j*h:ℕ):ℝ))).mp (local_upper (D:=D) hk len)
  have lim : (localMax k D (a+j*h):ℝ)≤localMax k D a+(j:ℝ)*c := by exact_mod_cast all j
  have nonneg : 0≤rho k D := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg h : (0:ℝ)≤h)
    linarith [Nat.cast_nonneg (α:=ℝ) c]
  push_cast at upper
  nlinarith only [jl,upper,lim,mul_nonneg nonneg (Nat.cast_nonneg (α:=ℝ) a)]

/-- A positive componentwise gain gives a lower bound, even when different
histories realize their gains through different continuations. -/
theorem row_lower {k D a h c : ℕ} (hk : 0<k) (hh : 0<h)
    (bound : ∀H∈prefixes k D ((k-1)*D), rowValue k D a H+c≤rowValue k D (a+h) H) :
    (c:ℝ)/h≤rho k D := by
  have all (j : ℕ) : j*c≤localMax k D (a+j*h) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have s := parallel (x:=c) (y:=0) hk (by simpa only [Nat.add_zero] using bound) (j*h)
      simp only [Nat.add_zero,show a+h+j*h=a+(j+1)*h by ring] at s
      exact (by rw [Nat.succ_mul]; exact Nat.add_le_add_right ih c : (j+1)*c≤localMax k D (a+j*h)+c).trans s
  apply (div_le_iff₀ (by exact_mod_cast hh : 0<(h:ℝ))).mpr
  by_contra! bigger
  have gap : 0<(c:ℝ)-rho k D*h := by linarith
  obtain ⟨t,large⟩ := exists_nat_gt (rho k D*((a:ℝ)+D)/((c:ℝ)-rho k D*h))
  let j := t+1
  have jl := (div_lt_iff₀ gap).mp (large.trans_le (show (t:ℝ)≤j by dsimp [j]; push_cast; linarith))
  have jp : 0<j := by dsimp [j]; omega
  have len : 0<a+j*h+D := by positivity
  have low := (div_le_iff₀ (by exact_mod_cast len : 0<((a+j*h+D:ℕ):ℝ))).mp (local_lower (k:=k) (D:=D) hk len)
  have lim : (j:ℝ)*c≤localMax k D (a+j*h) := by exact_mod_cast all j
  push_cast at low
  nlinarith only [jl,low,lim]

theorem row_certificate {k D a h c : ℕ} (hk : 0<k) (hh : 0<h)
    (eqn : ∀H∈prefixes k D ((k-1)*D), rowValue k D (a+h) H=rowValue k D a H+c) :
    rho k D=(c:ℝ)/h :=
  le_antisymm (row_upper hk hh (fun H m=>(eqn H m).le)) (row_lower hk hh (fun H m=>(eqn H m).ge))

end Erdos142WindowDP
