import Erdos142ParityLift
import Erdos142ExteriorPeriod

/-! Folding a genuine interval cap to a smaller modulus with many possible tags. -/
namespace Erdos142General.FoldPalette

open Finset ParityLift Folds

variable {k t d : ℕ}

/-- A projected progression whose color sequence is itself a progression. -/
def Row (k : ℕ) (B : Finset (ZMod d)) (c : ZMod d → ZMod t) (W : Finset (ZMod d)) : Prop :=
  ∃ a s : ZMod d, s≠0 ∧ ∃ u v : ZMod t,
    (∀ i<k, a+(i:ZMod d)*s∈B ∧ c (a+(i:ZMod d)*s)=u+(i:ZMod t)*v) ∧
    W=(range k).image (fun i : ℕ => a+(i:ZMod d)*s)

private theorem row_sub {B W : Finset (ZMod d)} {c : ZMod d → ZMod t} (h : Row k B c W) : W⊆B := by
  obtain ⟨a,s,_,u,v,sites,rfl⟩ := h
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (sites i (mem_range.mp hi)).1

private theorem row_mono {B C W : Finset (ZMod d)} {c : ZMod d → ZMod t} (sub : B⊆C)
    (h : Row k B c W) : Row k C c W := by
  obtain ⟨a,s,ne,u,v,sites,rfl⟩ := h
  exact ⟨a,s,ne,u,v,fun i hi => ⟨sub (sites i hi).1,(sites i hi).2⟩,rfl⟩

private theorem no_rows {B : Finset (ZMod d)} {c : ZMod d → ZMod t} (hk : 2≤k)
    (e : ZMod (t*d) ≃+* ZMod t × ZMod d) (no : ∀ W, ¬Row k B c W) :
    Free k (lift e B c) := by
  intro a s term
  have sites (i : ℕ) (hi : i<k) :
      (e a).2+(i:ZMod d)*(e s).2∈B ∧
      (e a).1+(i:ZMod t)*(e s).1=c ((e a).2+(i:ZMod d)*(e s).2) := by
    simpa using (mem_lift e).mp (term i hi)
  have dh : (e s).2=0 := by
    by_contra ne
    exact no _ ⟨(e a).2,(e s).2,ne,(e a).1,(e s).1,
      fun i hi => ⟨(sites i hi).1,(sites i hi).2.symm⟩,rfl⟩
  have f := (sites 0 (by omega)).2
  have g := (sites 1 (by omega)).2
  simp [dh] at f g
  apply e.injective
  exact Prod.ext (by simpa [f] using g) (by simpa using dh)

/-- A family of disjoint rows is forced for every assignment of tags. -/
theorem matching [NeZero t] [NeZero d] (hk : 3≤k) (cop : t.Coprime d)
    (B : Finset (ZMod d)) (c : ZMod d → ZMod t) :
    ∃ F : Finset (Finset (ZMod d)), (∀ W∈F, Row k B c W) ∧
      (∀ W∈F, ∀ V∈F, W≠V → Disjoint W V) ∧
      2*B.card≤r k (2*(t*d))+2*k*F.card := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases existsRow : ∃ W, Row k B c W
    · obtain ⟨W,hw⟩ := existsRow
      have sub := row_sub hw
      obtain ⟨a,s,ne,u,v,sites,shape⟩ := hw
      have member : a∈W := by rw [shape]; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
      have sz : W.card≤k := by rw [shape]; exact card_image_le.trans_eq (card_range k)
      let T := B\W
      have proper : T⊂B := (ssubset_iff_of_subset (sdiff_subset : T⊆B)).mpr
        ⟨a,sub member,fun h => (mem_sdiff.mp h).2 member⟩
      obtain ⟨F,rows,dis,bound⟩ := ih T proper
      have sep {V} (hv : V∈F) : Disjoint W V := disjoint_left.mpr
        (fun _ iw iv => (mem_sdiff.mp (row_sub (rows V hv) iv)).2 iw)
      have fresh : W∉F := fun h => disjoint_left.mp (sep h) member member
      refine ⟨insert W F,?_,?_,?_⟩
      · intro V hv
        rcases mem_insert.mp hv with rfl|old
        · exact ⟨a,s,ne,u,v,sites,shape⟩
        · exact row_mono proper.subset (rows _ old)
      · intro V hv J hj distinct
        rcases mem_insert.mp hv with eq|oldV
        · subst V
          rcases mem_insert.mp hj with eq|oldJ
          · exact (distinct eq.symm).elim
          · exact sep oldJ
        · rcases mem_insert.mp hj with eq|oldJ
          · subst J
            exact (sep oldV).symm
          · exact dis _ oldV _ oldJ distinct
      · rw [card_insert_of_notMem fresh]
        have count : B.card=T.card+W.card := (card_sdiff_add_card_eq_card sub).symm
        nlinarith
    · push Not at existsRow
      let e := ZMod.chineseRemainder cop
      have positive : 0<t*d := Nat.mul_pos (NeZero.pos t) (NeZero.pos d)
      have f := no_rows (by omega) e existsRow
      have per := boundedFree f (by omega : t*d-1<t*d)
      have width := Nat.mul_le_mul_right (t*d) (show 2≤k-1 by omega)
      have count := Erdos142ExteriorPeriod.crop (by omega : 2≤k) positive _ per width
      rw [card_lift] at count
      have paid : t*d*(2*B.card)≤t*d*r k (2*(t*d)) := by convert count using 1; ring
      have upper := Nat.le_of_mul_le_mul_left paid positive
      exact ⟨∅,by simp,by simp,by simpa using upper⟩

/-- If the tags belong to a cyclic cap, every row counted by the matching
uses exactly one tag. -/
theorem monochrome_of_palette {B W : Finset (ZMod d)} {c : ZMod d → ZMod t}
    (T : Finset (ZMod t)) (free : Free k T) (tags : ∀ x∈B, c x∈T)
    (hw : Row k B c W) : ∃ u, ∀ x∈W, c x=u := by
  obtain ⟨a,s,_,u,v,sites,rfl⟩ := hw
  have zv := free u v (fun i hi => (sites i hi).2 ▸ tags _ (sites i hi).1)
  refine ⟨u,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  simpa [zv] using (sites i (mem_range.mp hi)).2

/-- Sites with a later representative in the same residue class, within a
source interval of length at most td. -/
def repeated (A : Finset ℕ) (t d : ℕ) : Finset ℕ :=
  A.filter (fun x => ∃ h∈Ico 1 t, x+h*d∈A)

private theorem project_bound (A : Finset ℕ) {n : ℕ} (fit : A⊆range n)
    (width : n≤t*d) : A.card≤(A.image (fun x : ℕ => (x:ZMod d))).card+(repeated A t d).card := by
  classical
  let U := A\repeated A t d
  have sub : U⊆A := sdiff_subset
  have lower {x y : ℕ} (xu : x∈U) (yu : y∈U) (lt : x<y) (eq : x ≡ y [MOD d]) : False := by
    have hy := mem_range.mp (fit (sub yu))
    obtain ⟨l,el⟩ := (Nat.modEq_iff_dvd' lt.le).mp eq
    have ll : l<t := by
      by_contra! bad
      have := Nat.mul_le_mul_right d bad
      rw [Nat.mul_comm l d] at this
      omega
    have pos : 0<l := by
      by_contra! zero
      have lz : l=0 := by omega
      rw [lz,Nat.mul_zero] at el
      omega
    apply (mem_sdiff.mp xu).2
    have recover : x+l*d=y := by rw [Nat.mul_comm l d]; omega
    exact mem_filter.mpr ⟨sub xu,l,mem_Ico.mpr ⟨pos,ll⟩,recover ▸ sub yu⟩
  have inj : Set.InjOn (fun a : ℕ => (a:ZMod d)) (U : Set ℕ) := by
    intro x hx y hy eq
    have he := (ZMod.natCast_eq_natCast_iff ..).mp eq
    rcases lt_trichotomy x y with lt|same|gt
    · exact (lower hx hy lt he).elim
    · exact same
    · exact (lower hy hx gt he.symm).elim
  have le := card_le_card (image_subset_image (f:=fun x : ℕ => (x:ZMod d)) sub)
  rw [card_image_of_injOn inj] at le
  have cnt := card_sdiff_add_card_eq_card (filter_subset _ A : repeated A t d⊆A)
  change U.card+(repeated A t d).card=A.card at cnt
  omega

/-- The fold collisions stay small on average even with several possible
representatives over each base site. -/
theorem repeated_sum {L : ℕ} (pos : 0<L) (b H : ℕ) (A : Finset ℕ) (free : APFree k A) :
    (∑ j∈range H, (repeated A t (b+L*j)).card)≤(t-1)*A.card*r k H := by
  classical
  let hits (j h : ℕ) := A.filter (fun x => x+h*(b+L*j)∈A)
  have cover (j : ℕ) : repeated A t (b+L*j)⊆(Ico 1 t).biUnion (hits j) := by
    intro x hx
    obtain ⟨xa,h,ht,inside⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨xa,inside⟩⟩
  have one (h : ℕ) (hh : h∈Ico 1 t) (x : ℕ) :
      ((range H).filter (fun j => x+h*(b+L*j)∈A)).card≤r k H := by
    apply le_r (filter_subset ..)
    intro a s sites
    have z := free (x+h*(b+L*a)) (h*L*s) (by
      intro j hj
      convert (mem_filter.mp (sites j hj)).2 using 1; ring)
    have hp : h*L≠0 := Nat.ne_of_gt (Nat.mul_pos (mem_Ico.mp hh).1 pos)
    exact (Nat.mul_eq_zero.mp z).resolve_left hp
  have per (h : ℕ) (hh : h∈Ico 1 t) : (∑ j∈range H, (hits j h).card)≤A.card*r k H := by
    calc
      _ = ∑ x∈A, ((range H).filter (fun j => x+h*(b+L*j)∈A)).card := by
        simp only [hits,card_filter]; rw [sum_comm]
      _ ≤ ∑ _∈A, r k H := sum_le_sum (fun x _ => one h hh x)
      _ = _ := by simp
  calc
    _ ≤ ∑ j∈range H, ∑ h∈Ico 1 t, (hits j h).card :=
      sum_le_sum (fun j _ => (card_le_card (cover j)).trans card_biUnion_le)
    _ = ∑ h∈Ico 1 t, ∑ j∈range H, (hits j h).card := sum_comm
    _ ≤ ∑ _∈Ico 1 t, A.card*r k H := sum_le_sum per
    _ = _ := by simp [Nat.mul_assoc]

/-- At a putative ordinary doubling loss, many disjoint progressions survive
every assignment of tags in projections of the same source. -/
theorem across_tags {n b L : ℕ} [NeZero t] (hk : 3≤k) (bpos : 0<b) (Lpos : 0<L)
    (cop : ∀ j : ℕ, t.Coprime (b+L*j)) (H : ℕ) (A : Finset ℕ)
    (fit : A⊆range n) (free : APFree k A) (width : n≤t*b)
    (c : (j : ℕ) → ZMod (b+L*j) → ZMod t) :
    ∃ F : (j : ℕ) → Finset (Finset (ZMod (b+L*j))),
      (∀ j∈range H, (∀ W∈F j, Row k (A.image (fun x : ℕ => (x:ZMod (b+L*j)))) (c j) W) ∧
        (∀ W∈F j, ∀ V∈F j, W≠V → Disjoint W V)) ∧
      2*H*A.card≤2*(t-1)*A.card*r k H+H*r k (2*(t*(b+L*H)))+2*k*∑ j∈range H, (F j).card := by
  classical
  have pick (j : ℕ) := by
    let _ : NeZero (b+L*j) := ⟨by omega⟩
    exact matching hk (cop j) (A.image (fun x : ℕ => (x:ZMod (b+L*j)))) (c j)
  choose F rows dis cost using pick
  refine ⟨F,fun j _ => ⟨rows j,dis j⟩,?_⟩
  have per (j : ℕ) (hj : j∈range H) : 2*A.card≤2*(repeated A t (b+L*j)).card+
      r k (2*(t*(b+L*H)))+2*k*(F j).card := by
    have sub : b≤b+L*j := by omega
    have cp := cost j
    have ps := project_bound A fit (width.trans (Nat.mul_le_mul_left t sub))
    have inc := r_mono k (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t
      (Nat.add_le_add_left (Nat.mul_le_mul_left L (mem_range.mp hj).le) b)))
    omega
  have tot := sum_le_sum per
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at tot
  have dup := repeated_sum (t:=t) Lpos b H A free
  nlinarith only [tot,dup]

end Erdos142General.FoldPalette
