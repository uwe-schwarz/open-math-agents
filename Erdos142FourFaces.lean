import Erdos142JumpDoubling

/-!
# Interval and parity faces of an arithmetic-progression-free set
The occupied runs of a single word behave differently under concatenation
and duplication of its individual sites. This gives a quantitative separation
between the two pairs of faces of an actual near maximizer.
-/

namespace Erdos142FourFaces

open Finset Erdos142General

def exits (S : Finset ℕ) : Finset ℕ := S.filter (fun x => x+1 ∉ S)

def mismatch (S T : Finset ℕ) : ℕ := (S \ T).card + (T \ S).card

def tiled (M : ℕ) (S T : Finset ℕ) : Finset ℕ := S ∪ T.image (M+·)

def doubled (S T : Finset ℕ) : Finset ℕ :=
  S.image (2*·) ∪ T.image (fun x => 2*x+1)

theorem exits_cover {k : ℕ} {B : Finset ℕ} (free : APFree k B) :
    B.card ≤ (k-1)*(exits B).card := by
  classical
  have cover : B ⊆ (exits B).biUnion (fun z => (range (k-1)).image (z-·)) := by
    intro x hx
    have hit : ∃ i < k-1, x+i∈B ∧ x+i+1∉B := by
      by_contra! no
      have impossible := free x 1 (by
        intro j hj
        simp only [Nat.mul_one]
        induction j with
        | zero => simpa using hx
        | succ j ih => exact no j (by omega) (ih (by omega)))
      contradiction
    obtain ⟨i,hi,mem,miss⟩ := hit
    exact mem_biUnion.mpr ⟨x+i,mem_filter.mpr ⟨mem,miss⟩,
      mem_image.mpr ⟨i,mem_range.mpr hi,by omega⟩⟩
  calc
    B.card ≤ _ := card_le_card cover
    _ ≤ ∑ z ∈ exits B, ((range (k-1)).image (z-·)).card := card_biUnion_le
    _ ≤ ∑ _z ∈ exits B, (k-1) := sum_le_sum (fun (z : ℕ) _ => by
      have size : ((range (k-1)).image (z-·)).card ≤ (range (k-1)).card := card_image_le
      simpa using size)
    _ = (k-1)*(exits B).card := by simp [Nat.mul_comm]

theorem exits_lipschitz (S T : Finset ℕ) :
    (exits S).card ≤ (exits T).card+mismatch S T := by
  classical
  have cover : exits S ⊆ exits T ∪ ((S\T) ∪ (T\S).image (·-1)) := by
    intro x hx
    obtain ⟨xs,miss⟩ := mem_filter.mp hx
    by_cases xt : x ∈ T
    · by_cases nxt : x+1 ∈ T
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨x+1,mem_sdiff.mpr ⟨nxt,miss⟩,by omega⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨xt,nxt⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨xs,xt⟩))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _))

private theorem doubled_exits (B : Finset ℕ) :
    (exits (doubled B B)).card ≤ (exits B).card := by
  classical
  have cover : exits (doubled B B) ⊆ (exits B).image (fun t => 2*t+1) := by
    intro x hx
    obtain ⟨h,miss⟩ := mem_filter.mp hx
    rcases mem_union.mp h with even | odd
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp even
      exact False.elim (miss (mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩)))
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp odd
      apply mem_image.mpr
      refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,rfl⟩
      intro hnext
      exact miss (mem_union_left _ (mem_image.mpr ⟨b+1,hnext,by omega⟩))
  exact (card_le_card cover).trans card_image_le

private theorem tile_exits {M : ℕ} {B : Finset ℕ} (fit : B ⊆ range M) :
    2*(exits B).card ≤ (exits (tiled M B B)).card+1 := by
  classical
  let S := exits B
  have bound (x : ℕ) (hx : x∈S) : x<M := mem_range.mp (fit (mem_filter.mp hx).1)
  have separate : Disjoint S (S.image (M+·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have := bound _ hx
    omega
  have cover : S ∪ S.image (M+·) ⊆ exits (tiled M B B) ∪ {M-1} := by
    intro x hx
    rcases mem_union.mp hx with low | high
    · by_cases he : x=M-1
      · exact mem_union_right _ (mem_singleton.mpr he)
      · obtain ⟨xb,miss⟩ := mem_filter.mp low
        have small := bound x low
        apply mem_union_left
        apply mem_filter.mpr
        refine ⟨mem_union_left _ xb,?_⟩
        intro both
        rcases mem_union.mp both with a|b
        · exact miss a
        · obtain ⟨z,_,hz⟩ := mem_image.mp b
          omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp high
      obtain ⟨xb,miss⟩ := mem_filter.mp hb
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_union_right _ (mem_image.mpr ⟨b,xb,rfl⟩),?_⟩
      intro both
      rcases mem_union.mp both with a|c
      · have := mem_range.mp (fit a)
        omega
      · obtain ⟨z,hz,e⟩ := mem_image.mp c
        exact miss ((show z=b+1 by omega) ▸ hz)
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [card_union_of_disjoint separate,card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he),
    card_singleton] at h
  simpa only [two_mul,S] using h

/-- A single cap cannot simultaneously approximate parity and interval tilings
without paying for the number of occupied runs in the proposed common face. -/
theorem split_mismatch {k M : ℕ} {B : Finset ℕ} (fit : B ⊆ range M)
    (free : APFree k B) (A : Finset ℕ) : B.card ≤
    (k-1)*(mismatch (tiled M B B) A + mismatch A (doubled B B) + 1) := by
  have c := tile_exits fit
  have t := exits_lipschitz (tiled M B B) A
  have d := exits_lipschitz A (doubled B B)
  have b := doubled_exits B
  exact (exits_cover free).trans (Nat.mul_le_mul_left _ (by omega))

private theorem mismatch_union (a b c d : Finset ℕ) :
    mismatch (a ∪ b) (c ∪ d) ≤ mismatch a c + mismatch b d := by
  have part (a b c d : Finset ℕ) : ((a∪b)\(c∪d)).card ≤ (a\c).card+(b\d).card := by
    have cover : (a∪b)\(c∪d) ⊆ (a\c)∪(b\d) := by
      intro x hx
      simp only [mem_sdiff,mem_union,not_or] at hx ⊢
      rcases hx with ⟨ha|hb,hc,hd⟩
      · exact Or.inl ⟨ha,hc⟩
      · exact Or.inr ⟨hb,hd⟩
    exact (card_le_card cover).trans (card_union_le _ _)
  have u := part a b c d
  have v := part c d a b
  unfold mismatch
  omega

private theorem mismatch_image (a b : Finset ℕ) (f : ℕ → ℕ) :
    mismatch (a.image f) (b.image f) ≤ mismatch a b := by
  have part (a b : Finset ℕ) : (a.image f \ b.image f).card ≤ (a\b).card := by
    have cover : a.image f \ b.image f ⊆ (a\b).image f := by
      intro x hx
      obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,fun h => miss (mem_image_of_mem _ h)⟩,rfl⟩
    exact (card_le_card cover).trans card_image_le
  exact Nat.add_le_add (part a b) (part b a)

def face (A : Finset ℕ) (M o d : ℕ) : Finset ℕ :=
  (range M).filter (fun x => o+d*x ∈ A)

theorem face_free {k : ℕ} {A : Finset ℕ} (free : APFree k A) (M o d : ℕ) (hd : 0<d) :
    APFree k (face A M o d) := by
  intro a v h
  have no := free (o+d*a) (d*v) (by
    intro j hj
    rw [show o+d*a+j*(d*v)=o+d*(a+j*v) by ring]
    exact (mem_filter.mp (h j hj)).2)
  exact (Nat.mul_eq_zero.mp no).resolve_left (by omega)

private theorem tile_faces {A : Finset ℕ} {M : ℕ} (fit : A ⊆ range (2*M)) :
    tiled M (face A M 0 1) (face A M M 1)=A := by
  ext x
  simp only [tiled,face,mem_union,mem_image,mem_filter,mem_range,zero_add,one_mul]
  constructor
  · rintro (⟨_,h⟩|⟨y,⟨_,h⟩,rfl⟩) <;> exact h
  · intro h
    have hx := mem_range.mp (fit h)
    by_cases hl : x<M
    · exact Or.inl ⟨hl,h⟩
    · exact Or.inr ⟨x-M,⟨by omega,by rwa [show M+(x-M)=x by omega]⟩,by omega⟩

private theorem double_faces {A : Finset ℕ} {M : ℕ} (fit : A ⊆ range (2*M)) :
    doubled (face A M 0 2) (face A M 1 2)=A := by
  ext x
  simp only [doubled,face,mem_union,mem_image,mem_filter,mem_range,zero_add]
  constructor
  · rintro (⟨y,⟨_,h⟩,rfl⟩|⟨y,⟨_,h⟩,rfl⟩)
    · exact h
    · simpa [Nat.add_comm] using h
  · intro h
    have hx := mem_range.mp (fit h)
    by_cases he : x%2=0
    · exact Or.inl ⟨x/2,⟨by omega,by rwa [show 2*(x/2)=x by omega]⟩,by omega⟩
    · exact Or.inr ⟨x/2,⟨by omega,by rwa [show 1+2*(x/2)=x by omega]⟩,by omega⟩

/-- Total symmetric difference of the other three faces from the even face.
All four are ordinary caps on the same interval. -/
def faceMismatch (A : Finset ℕ) (M : ℕ) : ℕ :=
  let V := face A M 0 2
  mismatch V (face A M 0 1) + mismatch V (face A M M 1) + mismatch (face A M 1 2) V

theorem separated_faces {k M : ℕ} {A : Finset ℕ} (fit : A ⊆ range (2*M))
    (free : APFree k A) : (face A M 0 2).card ≤ (k-1)*(faceMismatch A M+1) := by
  let V := face A M 0 2
  let U := face A M 0 1
  let W := face A M M 1
  let Z := face A M 1 2
  have total := split_mismatch (B:=V) (M:=M) (fun _ h => (mem_filter.mp h).1)
    (face_free free M 0 2 (by decide)) A
  have tile : mismatch (tiled M V V) A ≤ mismatch V U + mismatch V W := by
    rw [←tile_faces fit]
    exact (mismatch_union _ _ _ _).trans (Nat.add_le_add_left (mismatch_image _ _ _) _)
  have dup : mismatch A (doubled V V) ≤ mismatch Z V := by
    rw [←double_faces fit]
    have h := mismatch_union (V.image (2*·)) (Z.image (fun x => 2*x+1))
      (V.image (2*·)) (V.image (fun x => 2*x+1))
    simpa [V,Z,mismatch,doubled] using h.trans
      (Nat.add_le_add_left (mismatch_image Z V (fun x => 2*x+1)) _)
  exact total.trans (Nat.mul_le_mul_left _ (by change _ ≤ mismatch V U+mismatch V W+mismatch Z V+1; omega))

/-- With a deficit of D at a doubled interval, its parity face loses at most D
sites from the optimum, and the three other faces have a macroscopic total
symmetric difference from that parity face. -/
theorem recovery {k M D : ℕ} {A : Finset ℕ} (fit : A ⊆ range (2*M))
    (free : APFree k A) (size : 2*r k M ≤ A.card+D) :
    r k M ≤ D+(k-1)*(faceMismatch A M+1) := by
  have total : A.card ≤ (face A M 0 2).card+(face A M 1 2).card := by
    conv_lhs => rw [← double_faces fit]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have odd := le_r (k:=k) (N:=M) (S:=face A M 1 2) (fun _ h => (mem_filter.mp h).1)
    (face_free free M 1 2 (by decide))
  have bound := separated_faces fit free
  omega

private abbrev BoundedFree (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ range N, ∀ d ∈ range N, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∉ S

private theorem bounded_iff {N : ℕ} {S : Finset ℕ} (fit : S ⊆ range N) :
    BoundedFree N S ↔ APFree 3 S := by
  constructor
  · intro cap a d h
    have l : a∈S := by simpa using h 0 (by decide)
    have m : a+d∈S := by simpa using h 1 (by decide)
    have r := h 2 (by decide)
    have small := mem_range.mp (fit m)
    by_contra! pos
    exact cap a (fit l) d (mem_range.mpr (by omega)) (by omega) l m r
  · intro cap a _ d _ pos l m r
    have no := cap a d (by
      intro j hj
      interval_cases j <;> simp_all)
    omega

def exampleCap : Finset ℕ := {0,1,3,4,9,10,12,13}

set_option maxRecDepth 4096 in
private theorem eight_bound :
    ∀ S ∈ (range 8).powerset, BoundedFree 8 S → S.card ≤ 4 := by decide +kernel

/-- Concrete recovery after a loss of one third on the preceding doubling. -/
theorem finite_recovery : r 3 4=3 ∧ r 3 8=4 ∧ r 3 16=8 ∧
    (face exampleCap 8 0 1).card=4 ∧ (face exampleCap 8 8 1).card=4 ∧
    (face exampleCap 8 0 2).card=4 ∧ (face exampleCap 8 1 2).card=4 := by
  have fit : exampleCap ⊆ range 16 := by decide
  have cap : APFree 3 exampleCap := (bounded_iff fit).mp (by decide +kernel)
  have lower := le_r fit cap
  have card : exampleCap.card=8 := by decide
  rw [card] at lower
  have pair := Erdos142JumpDoubling.blocks (k:=3) (by decide) 8 2
  have eight : r 3 8 ≤ 4 := by
    obtain ⟨S,fit,cap,eq⟩ := r_spec (k:=3) (by decide) 8
    exact eq ▸ eight_bound S (mem_powerset.mpr fit) ((bounded_iff fit).mpr cap)
  have f4 : ({0,1,3} : Finset ℕ) ⊆ range 4 := by decide
  have three := le_r f4 ((bounded_iff f4).mp (by decide))
  have card4 : ({0,1,3} : Finset ℕ).card = 3 := by decide
  rw [card4] at three
  have top := r_add_le 3 3 1 (by decide)
  have three_top := Erdos142JumpDoubling.pivot (k:=3) (n:=1) (m:=2)
    (by decide) (by decide) (by decide)
  have one := Erdos142JumpDoubling.r_le_length (k:=3) (by decide) 1
  norm_num at top pair three_top
  exact ⟨by omega,by omega,by omega,by decide,by decide,by decide,by decide⟩

/-- Each of the four simultaneous interval/parity quadrants has two sites. -/
theorem finite_quadrants : ∀ half < 2, ∀ parity < 2,
    (face (face exampleCap 8 (8*half) 1) 4 parity 2).card = 2 := by
  intro half hhalf parity hpar
  interval_cases half <;> interval_cases parity <;> decide

end Erdos142FourFaces
