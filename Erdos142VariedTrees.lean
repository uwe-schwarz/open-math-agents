import Erdos142CantorPruning

/-! Independently perturbed binary trees on ternary scales. Their mixed
midpoint stencils still fill an interval, including across different trees. -/
namespace Erdos142VariedTrees
open Finset Erdos142General Erdos142CantorPruning Erdos142UnitGap

/-- Left and right children may be unrelated. At height j the right child's
offset can vary from the ternary step by one quarter of that step's excess over one. -/
inductive Tree : ℕ → Finset ℕ → ℕ → Prop where
  | leaf : Tree 0 {0} 0
  | split {j L R p q d} : Tree j L p → Tree j R q → 3^j≤d →
      d≤3^j+(3^j-1)/4 → Tree (j+1) (L ∪ block R d) (d+q)

private theorem lower {j M p} (h : Tree j M p) : diameter j≤p := by
  induction h with
  | leaf => decide
  | split lh rh dl dh ill irr => rw [diameter]; omega

private theorem upper {j M p} (h : Tree j M p) : 4*p≤5*diameter j := by
  induction h with
  | leaf => decide
  | split lh rh dl dh ill irr => rw [diameter]; omega

theorem edges {j M p} (h : Tree j M p) : 0∈M ∧ p∈M ∧ ∀a∈M,a≤p := by
  induction h with
  | leaf => simp
  | @split j L R p q d hl hr lo high ihl ihr =>
    refine ⟨mem_union_left _ ihl.1,mem_union_right _ (mem_image_of_mem _ ihr.2.1),?_⟩
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · have := ihl.2.2 _ ha
      have := upper hl
      have := diameter_eq j
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact Nat.add_le_add_left (ihr.2.2 _ hb) _

theorem leaf_count {j M p} (h : Tree j M p) : M.card=2^j := by
  induction h with
  | leaf => simp
  | @split j L R p q d hl hr lo high ihl ihr =>
    have dis : Disjoint L (block R d) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,hb,e⟩ := mem_image.mp hb
      have := (edges hl).2.2 _ ha
      have := upper hl
      have := diameter_eq j
      omega
    rw [card_union_of_disjoint dis]
    simp [block,card_image_of_injective _ (add_right_injective _),ihl,ihr,pow_succ]
    omega

private def part {α : Type*} (i : Bool) (l r : α) : α := if i then r else l
private def shift (i : Bool) (d : ℕ) := part i 0 d

private theorem child {i : Bool} {L R : Finset ℕ} {a d : ℕ} (ha : a∈part i L R) :
    shift i d+a ∈ L ∪ block R d := by
  cases i
  · exact mem_union_left _ (by simpa [shift,part] using ha)
  · exact mem_union_right _ (mem_image_of_mem _ ha)

private def Two (j : ℕ) : Prop := ∀ {X Y p q}, Tree j X p → Tree j Y q →
    ∀ v : ℤ, -(q:ℤ)≤v → v≤2*(p:ℤ) → ∃a∈X,∃b∈Y,2*(a:ℤ)-b=v

/-- Every integer between the two extreme possible values occurs as 2a−b,
even when a and b belong to independently chosen trees of the same height. -/
theorem mixed_two (j : ℕ) : Two j := by
  induction j with
  | zero =>
    intro X Y p q hx hy v lo hi
    cases hx; cases hy
    exact ⟨0,by decide,0,by decide,by omega⟩
  | succ j ih =>
    intro X Y p q hx hy v lo hi
    cases hx with
    | @split _ L R l r d hl hr hd du =>
      cases hy with
      | @split _ L' R' l' r' e hl' hr' he eu =>
        have dec := diameter_eq j
        have dl := lower hl
        have dr := lower hr
        have dl' := lower hl'
        have dr' := lower hr'
        have select : ∃i k : Bool,
            -((part k l' r':ℕ):ℤ) ≤ v-(2*(shift i d:ℤ)-shift k e) ∧
            v-(2*(shift i d:ℤ)-shift k e) ≤ 2*((part i l r:ℕ):ℤ) := by
          by_contra! no
          have n0 := no false true
          have n1 := no false false
          have n2 := no true true
          have n3 := no true false
          simp [shift,part] at n0 n1 n2 n3
          omega
        obtain ⟨i,k,lv,uv⟩ := select
        have hX : Tree j (part i L R) (part i l r) := by cases i <;> assumption
        have hY : Tree j (part k L' R') (part k l' r') := by cases k <;> assumption
        obtain ⟨a,ha,b,hb,eq⟩ := ih hX hY _ lv uv
        refine ⟨shift i d+a,child ha,shift k e+b,child hb,?_⟩
        push_cast
        omega

private def Three (j : ℕ) : Prop := ∀ {X Y Z p q s}, Tree j X p → Tree j Y q → Tree j Z s →
    ∀ v : ℤ, -2*(q:ℤ)≤v → v≤(p:ℤ)+s → ∃a∈X,∃b∈Y,∃c∈Z,(a:ℤ)+c-2*b=v

/-- Mixed three-point defects fill their entire integer interval. -/
theorem mixed_three (j : ℕ) : Three j := by
  induction j with
  | zero =>
    intro X Y Z p q s hx hy hz v lo hi
    cases hx; cases hy; cases hz
    exact ⟨0,by decide,0,by decide,0,by decide,by omega⟩
  | succ j ih =>
    intro X Y Z p q s hx hy hz v lo hi
    cases hx with
    | @split _ L R l r d hl hr hd du =>
      cases hy with
      | @split _ L' R' l' r' e hl' hr' he eu =>
        cases hz with
        | @split _ L'' R'' l'' r'' f hl'' hr'' hf fu =>
          have dec := diameter_eq j
          have dl := lower hl
          have dr := lower hr
          have dl' := lower hl'
          have dr' := lower hr'
          have dl'' := lower hl''
          have dr'' := lower hr''
          have select : ∃i k m : Bool,
              -2*((part k l' r':ℕ):ℤ) ≤ v-((shift i d:ℤ)+shift m f-2*shift k e) ∧
              v-((shift i d:ℤ)+shift m f-2*shift k e) ≤ ((part i l r:ℕ):ℤ)+((part m l'' r'':ℕ):ℤ) := by
            by_contra! no
            have n000 := no false false false
            have n001 := no false false true
            have n010 := no false true false
            have n011 := no false true true
            have n100 := no true false false
            have n101 := no true false true
            have n110 := no true true false
            have n111 := no true true true
            simp [shift,part] at n000 n001 n010 n011 n100 n101 n110 n111
            omega
          obtain ⟨i,k,m,lv,uv⟩ := select
          have hX : Tree j (part i L R) (part i l r) := by cases i <;> assumption
          have hY : Tree j (part k L' R') (part k l' r') := by cases k <;> assumption
          have hZ : Tree j (part m L'' R'') (part m l'' r'') := by cases m <;> assumption
          obtain ⟨a,ha,b,hb,c,hc,eq⟩ := ih hX hY hZ _ lv uv
          refine ⟨shift i d+a,child ha,shift k e+b,child hb,shift m f+c,child hc,?_⟩
          push_cast
          omega

private theorem halo {j p x z : ℕ} {A M : Finset ℕ} (cap : Cap A) (h : Tree j M p)
    (sub : block M x⊆A) (hz : z∈A) (lo : x≤z+p) (hi : z≤x+2*p) : z∈block M x := by
  obtain ⟨a,ha,b,hb,eq⟩ := mixed_two j h h ((z:ℤ)-x) (by omega) (by omega)
  have xa : x+a∈A := sub (mem_image_of_mem _ ha)
  have xb : x+b∈A := sub (mem_image_of_mem _ hb)
  have ab := cap _ xb _ xa _ hz (by omega)
  exact mem_image.mpr ⟨a,ha,by omega⟩

private theorem block_card {j M p} (h : Tree j M p) (x : ℕ) : (block M x).card=2^j := by
  rw [block,card_image_of_injective _ (add_right_injective _),leaf_count h]

/-- At a fixed scale distinct full occurrences have disjoint physical hulls,
including when different branches have different offsets. -/
theorem overlap {j M R p q x y} {A : Finset ℕ} (cap : Cap A)
    (hM : Tree j M p) (hR : Tree j R q) (sx : block M x⊆A) (sy : block R y⊆A)
    (lo : x≤y+q) (hi : y≤x+p) : x=y ∧ block M x=block R y := by
  have one {M R p q x y} (hM : Tree j M p) (hR : Tree j R q) (sx : block M x⊆A)
      (sy : block R y⊆A) (lo : x≤y+q) (hi : y≤x+p) (sz : q≤p) :
      block R y=block M x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      have := (edges hR).2.2 b hb
      exact halo cap hM sx (sy (mem_image_of_mem _ hb)) (by omega) (by omega)
    · rw [block_card hM,block_card hR]
  have equal : block M x=block R y := by
    rcases le_total p q with l|l
    · exact one hR hM sy sx hi lo l
    · exact (one hM hR sx sy lo hi l).symm
  have xmin : x∈block M x := by simpa [block] using mem_image_of_mem (x+·) (edges hM).1
  have ymin : y∈block R y := by simpa [block] using mem_image_of_mem (y+·) (edges hR).1
  rw [equal] at xmin
  rw [←equal] at ymin
  obtain ⟨a,ha,e⟩ := mem_image.mp xmin
  obtain ⟨b,hb,e'⟩ := mem_image.mp ymin
  exact ⟨by omega,equal⟩

/-- This bound holds for an indexed family of potentially unrelated
occurrences, with no multiplicity penalty for the number of shapes. -/
theorem count {j N : ℕ} {A C : Finset ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (M : ℕ → Finset ℕ) (p : ℕ → ℕ) (tree : ∀x∈C,Tree j (M x) (p x))
    (sub : ∀x∈C,block (M x) x⊆A) : C.card*r 3 (diameter j+1)≤r 3 N := by
  classical
  have cap := of_free free
  obtain ⟨U,subU,freeU,szU⟩ := r_spec (by decide : 0<3) (diameter j+1)
  have width {u : ℕ} (hu : u∈U) : u≤diameter j := by have := mem_range.mp (subU hu); omega
  let Y := C.biUnion (block U)
  have info {v : ℕ} (hv : v∈Y) : ∃x∈C,∃u∈U,v=x+u := by
    obtain ⟨x,hx,hblock⟩ := mem_biUnion.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hblock
    exact ⟨x,hx,u,hu,rfl⟩
  have old {x u : ℕ} (hx : x∈C) (hu : u∈M x) : x+u∈A := sub x hx (mem_image_of_mem _ hu)
  have same {x y a b : ℕ} (hx : x∈C) (hy : y∈C) (aa : a≤p x) (bb : b≤p y)
      (e : x+a=y+b) : x=y := (overlap cap (tree _ hx) (tree _ hy) (sub _ hx)
        (sub _ hy) (by omega) (by omega)).1
  have newFree : Cap Y := by
    intro a ha b hb c hc eq
    obtain ⟨x,hx,i,hi,rfl⟩ := info ha
    obtain ⟨y,hy,k,hk,rfl⟩ := info hb
    obtain ⟨z,hz,m,hm,rfl⟩ := info hc
    have wi := (width hi).trans (lower (tree _ hx))
    have wk := (width hk).trans (lower (tree _ hy))
    have wm := (width hm).trans (lower (tree _ hz))
    obtain ⟨l,hl,v,hv,n,hn,em⟩ := mixed_three j (tree _ hx) (tree _ hy) (tree _ hz)
      ((i:ℤ)+m-2*k) (by omega) (by omega)
    have aeq := cap _ (old hx hl) _ (old hy hv) _ (old hz hn) (by omega)
    have ceq : z+n=y+v := by omega
    have ex := same hx hy ((edges (tree _ hx)).2.2 _ hl) ((edges (tree _ hy)).2.2 _ hv) aeq
    have ez := same hz hy ((edges (tree _ hz)).2.2 _ hn) ((edges (tree _ hy)).2.2 _ hv) ceq
    have := of_free freeU _ hi _ hk _ hm (by omega)
    omega
  have newFit : Y⊆range N := by
    intro v hv
    obtain ⟨x,hx,a,ha,rfl⟩ := info hv
    have capx := mem_range.mp (fit (old hx (edges (tree _ hx)).2.1))
    have wa := (width ha).trans (lower (tree _ hx))
    exact mem_range.mpr (by omega)
  have sz : Y.card=C.card*U.card := by
    dsimp only [Y]
    rw [card_biUnion]
    · simp [block,card_image_of_injective _ (add_right_injective _)]
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨a,ha,e⟩ := mem_image.mp hv
      obtain ⟨b,hb,e'⟩ := mem_image.mp hw
      exact ne (same hx hy ((width ha).trans (lower (tree _ hx))) ((width hb).trans (lower (tree _ hy)))
        (e.trans e'.symm))
  simpa only [sz,szU] using le_r newFit (free_of_cap newFree)

def Occurs (j : ℕ) (A : Finset ℕ) (x : ℕ) : Prop := ∃M p, Tree j M p ∧ block M x⊆A

noncomputable def centers (j : ℕ) (A : Finset ℕ) := by
  classical
  exact A.filter (Occurs j A)

noncomputable def population (j : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun y => ∃ x M p, Tree j M p ∧ block M x⊆A ∧ y∈block M x)

theorem cost {N : ℕ} {A : Finset ℕ} (fit : A⊆range N) (free : APFree 3 A) (j : ℕ) :
    (population j A).card*r 3 (diameter j+1) ≤ 2^j*r 3 N := by
  classical
  let C := centers j A
  have all : ∀x∈C, ∃M p, Tree j M p ∧ block M x⊆A := fun x hx => (mem_filter.mp hx).2
  choose! M p tree sub using all
  have small := count fit free M p tree sub
  have cover : population j A⊆C.biUnion (fun x => block (M x) x) := by
    intro y hy
    obtain ⟨x,T,q,tr,st,mem⟩ := (mem_filter.mp hy).2
    have xmin : x∈block T x := by simpa [block] using mem_image_of_mem (x+·) (edges tr).1
    have hx : x∈C := mem_filter.mpr ⟨st xmin,T,q,tr,st⟩
    have equal := (overlap (of_free free) tr (tree _ hx) st (sub _ hx) (by omega) (by omega)).2
    exact mem_biUnion.mpr ⟨x,hx,equal ▸ mem⟩
  have size : (population j A).card ≤ C.card*2^j := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑x∈C,(block (M x) x).card := card_biUnion_le
    _ = _ := by rw [sum_congr rfl (fun x hx => block_card (tree x hx) x)]; simp
  calc
    _ ≤ (C.card*2^j)*r 3 (diameter j+1) := Nat.mul_le_mul_right _ size
    _ = 2^j*(C.card*r 3 (diameter j+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

/-- A single deletion handles every translate of every larger perturbed tree,
rather than just the shape used to define an occurrence. -/
theorem puncture (A : Finset ℕ) (j t x : ℕ) {M p} (tr : Tree (j+t) M p) :
    (block M x ∩ (A\population j A)).card ≤ (2^j-1)*(block M x\A).card := by
  classical
  induction t generalizing x M p with
  | zero =>
    rw [Nat.add_zero] at tr
    let B := block M x
    have card : B.card=2^j := block_card tr x
    by_cases sub : B⊆A
    · have e : (B∩(A\population j A))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hB := (mem_inter.mp ha).1
        apply (mem_sdiff.mp (mem_inter.mp ha).2).2
        exact mem_filter.mpr ⟨sub hB,x,M,p,tr,sub,hB⟩
      change (B∩_).card≤_
      rw [e]
      simp
    · have miss : 0<(B\A).card := card_pos.mpr (sdiff_nonempty.mpr sub)
      have count := card_sdiff_add_card_inter B A
      have left : (B∩(A\population j A)).card≤(B∩A).card :=
        card_le_card (inter_subset_inter_left sdiff_subset)
      have lim : (B∩A).card≤2^j-1 := by omega
      exact left.trans (lim.trans (Nat.le_mul_of_pos_right _ miss))
  | succ t ih =>
    rw [Nat.add_succ] at tr
    cases tr with
    | @split _ L R p q d hl hr lo high =>
      have split : block (L ∪ block R d) x = block L x ∪ block R (x+d) := by
        simp [block,image_union,image_image,Nat.add_assoc]
      have dis : Disjoint (block L x) (block R (x+d)) := by
        apply disjoint_left.mpr
        intro v hv hw
        obtain ⟨a,ha,e⟩ := mem_image.mp hv
        obtain ⟨b,hb,e'⟩ := mem_image.mp hw
        have := (edges hl).2.2 _ ha
        have := upper hl
        have := diameter_eq (j+t)
        omega
      rw [split,union_inter_distrib_right,union_sdiff_distrib,
        card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset),Nat.mul_add]
      exact (card_union_le ..).trans (Nat.add_le_add (ih x hl) (ih (x+d) hr))

open Filter
theorem small_cost {ε : ℝ} (he : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (N : ℕ) (A : Finset ℕ), A⊆range N → APFree 3 A →
      ((population j A).card:ℝ) ≤ ε*r 3 N := by
  filter_upwards [filler_room he] with j room N A fit free
  have bound : ((population j A).card:ℝ)*r 3 (diameter j+1) ≤ (2:ℝ)^j*r 3 N := by
    exact_mod_cast cost fit free j
  have positive : 0<(r 3 (diameter j+1):ℝ) := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos he.le bad
    have := pow_pos (by norm_num : (0:ℝ)<2) j
    linarith
  exact le_of_mul_le_mul_right (a:=((r 3 (diameter j+1)):ℝ))
    (bound.trans ((mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (r 3 N))).trans_eq (by ring))) positive

/-- An ordered binary hierarchy whose right child is separated from the left
by a gap exceeding the diameter of each child. There is no upper restriction
on any displacement. -/
inductive SeparatedTree : ℕ → Finset ℕ → ℕ → Prop where
  | leaf : SeparatedTree 0 {0} 0
  | split {j L R p q d} : SeparatedTree j L p → SeparatedTree j R q →
      p+max p q<d → SeparatedTree (j+1) (L ∪ block R d) (d+q)

private theorem varied_cube (j : ℕ) : Tree j (cube j) (diameter j) := by
  induction j with
  | zero => exact Tree.leaf
  | succ j ih =>
    have tr := Tree.split ih ih (d:=3^j) le_rfl (by omega)
    simpa only [cube,diameter,Nat.add_comm (3^j) (diameter j)] using tr

private theorem separated_width {j M p} (h : SeparatedTree j M p) :
    3^j≤2*p+1 ∧ (∀a∈M,a≤p) ∧ M.card=2^j := by
  induction h with
  | leaf => simp
  | @split j L R p q d hl hr far il ir =>
    obtain ⟨lw,ls,lc⟩ := il
    obtain ⟨rw,rs,rc⟩ := ir
    have dis : Disjoint L (block R d) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,hb,e⟩ := mem_image.mp hb
      have := ls _ ha
      omega
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ]; omega
    · intro a ha
      rcases mem_union.mp ha with l|r
      · have := ls a l; omega
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp r
        exact Nat.add_le_add_left (rs _ hb) _
    · rw [card_union_of_disjoint dis]
      simp [block,card_image_of_injective _ (add_right_injective _),lc,rc,pow_succ]
      omega

private theorem changed_union (L R L' R' : Finset ℕ) (d : ℕ) :
    ((L∪block R d)\(L'∪block R' d)).card ≤ (L\L').card+(R\R').card := by
  have sub : (L∪block R d)\(L'∪block R' d) ⊆ (L\L')∪block (R\R') d := by
    intro a ha
    obtain ⟨h,hn⟩ := mem_sdiff.mp ha
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun he => hn (mem_union_left _ he)⟩)
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hb,fun he =>
        hn (mem_union_right _ (mem_image_of_mem _ he))⟩))
  apply (card_le_card sub).trans
  simpa [block,card_image_of_injective _ (add_right_injective _)] using card_union_le (L\L') (block (R\R') d)

/-- A separated tree with arbitrary displacements can be repaired to the
bounded-displacement family. The normalized number of changed leaves is at
most six times the excess in its normalized total diameter. -/
theorem repair {t M p} (h : SeparatedTree t M p) :
    ∃ R q, Tree t R q ∧
      3^t*(M\R).card ≤ 6*2^t*(2*p+1-3^t) := by
  induction h with
  | leaf => exact ⟨{0},0,Tree.leaf,by decide⟩
  | @split j L R p q d hl hr far il ir =>
    have lw := (separated_width hl).1
    have rw := (separated_width hr).1
    have parent := SeparatedTree.split hl hr far
    have width := (separated_width parent).1
    have factor : 3^j≤d := by omega
    by_cases good : d≤3^j+(3^j-1)/4
    · obtain ⟨L',p',tl,cl⟩ := il
      obtain ⟨R',q',tr,cr⟩ := ir
      refine ⟨L'∪block R' d,d+q',Tree.split tl tr factor good,?_⟩
      have change := changed_union L R L' R' d
      have slack : 3*((2*p+1-3^j)+(2*q+1-3^j)) ≤ 2*(2*(d+q)+1-3^(j+1)) := by
        rw [pow_succ] at width ⊢
        omega
      have sums := Nat.add_le_add cl cr
      have charged := Nat.mul_le_mul_left (6*2^j) slack
      have spread := Nat.mul_le_mul_left (3^j) change
      rw [pow_succ 2,pow_succ 3]
      rw [pow_succ 3] at charged
      nlinarith only [sums,charged,spread]
    · refine ⟨cube (j+1),diameter (j+1),varied_cube _,?_⟩
      have many : ((L∪block R d)\cube (j+1)).card≤2^(j+1) :=
        (card_le_card sdiff_subset).trans_eq (separated_width parent).2.2
      have excess : 3^(j+1)≤6*(2*(d+q)+1-3^(j+1)) := by
        rw [pow_succ] at width ⊢
        omega
      calc
        _ ≤ 3^(j+1)*2^(j+1) := Nat.mul_le_mul_left _ many
        _ ≤ (6*(2*(d+q)+1-3^(j+1)))*2^(j+1) := Nat.mul_le_mul_right _ excess
        _ = _ := by ring

end Erdos142VariedTrees
