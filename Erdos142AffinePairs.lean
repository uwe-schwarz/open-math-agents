import Erdos142SumsetModel
import Erdos142Erasure
import Erdos142GeneralUpper
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Stability of interval progression-free sets under affine pair restrictions. -/
namespace Erdos142AffinePairs

open Finset Filter Erdos142General
open Erdos142Erasure (shift shift_free)
open scoped Topology Classical

/-- An integral affine equation that has nonzero slope in its second
argument and changes under translation along the diagonal. -/
structure Rule where
  a : ℤ
  b : ℤ
  c : ℤ
  right_ne : b ≠ 0
  sum_ne : a+b ≠ 0
deriving DecidableEq

def Rule.hits (R : Rule) (x y : ℕ) : Prop := R.a*x+R.b*y=R.c

def Avoids (rules : Finset Rule) (D : Finset ℕ) : Prop :=
  ∀ R ∈ rules, ∀ x ∈ D, ∀ y ∈ D, ¬ R.hits x y

private lemma shift_unique (R : Rule) (x y : ℕ) {t u : ℕ}
    (ht : R.hits (x+t) (y+t)) (hu : R.hits (x+u) (y+u)) : t=u := by
  unfold Rule.hits at ht hu
  push_cast at ht hu
  have e : (R.a+R.b)*((t:ℤ)-(u:ℤ))=0 := by linear_combination ht-hu
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left R.sum_ne)

/-- For fixed x, the forbidden translations for one affine equation form
a progression-free subset of the translation interval. -/
theorem offsets_free {k : ℕ} (hk : 3≤k) (B : Finset ℕ) (free : APFree k B)
    (R : Rule) (x h : ℕ) :
    APFree k ((range h).filter (fun t => ∃ y ∈ B, R.hits (x+t) (y+t))) := by
  classical
  let active (y : ℕ) := ∃ t ∈ range h, R.hits (x+t) (y+t)
  let Y := B.filter active
  let g (y : ℕ) := if p : active y then Classical.choose p else 0
  have spec {y : ℕ} (hy : y∈Y) : g y∈range h ∧ R.hits (x+g y) (y+g y) := by
    have e := (mem_filter.mp hy).2
    simpa only [g,dite_eq_left e] using Classical.choose_spec e
  have same : (range h).filter (fun t => ∃ y ∈ B, R.hits (x+t) (y+t)) = Y.image g := by
    ext t
    constructor
    · intro ht
      obtain ⟨fit,y,hy,eqn⟩ := mem_filter.mp ht
      have hy' : y∈Y := mem_filter.mpr ⟨hy,t,fit,eqn⟩
      exact mem_image.mpr ⟨y,hy',shift_unique R x y (spec hy').2 eqn⟩
    · intro ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(spec hy).1,y,(mem_filter.mp hy).1,(spec hy).2⟩
  rw [same]
  apply Erdos142SumsetModel.free_image hk
    (fun a d hit => free a d (fun j hj => (mem_filter.mp (hit j hj)).1))
  intro u hu v hv w hw mid
  have pu := (spec hu).2
  have pv := (spec hv).2
  have pw := (spec hw).2
  unfold Rule.hits at pu pv pw
  push_cast at pu pv pw
  have hm : (g u : ℤ)+(g w:ℤ)=2*(g v:ℤ) := by exact_mod_cast mid
  have e : R.b*((u:ℤ)+(w:ℤ)-2*(v:ℤ))=0 := by
    linear_combination pu+pw-2*pv-(R.a+R.b)*hm
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left R.right_ne)

/-- Translate and prune a cap subject to affine rules and an arbitrary set
of forbidden sites. Both costs enter the same translation average. -/
theorem select_erasing {k h : ℕ} (hk : 3≤k) (hh : 0<h) (B : Finset ℕ) (free : APFree k B)
    (rules : Finset Rule) (X : Finset ℕ) : ∃ t<h, ∃ D⊆shift B t \ X, APFree k D ∧ Avoids rules D ∧
      h*(B.card-D.card) ≤ (B.card*rules.card+X.card)*r k h := by
  classical
  let offsets (x : ℕ) (R : Rule) := (range h).filter (fun t => ∃ y ∈ B, R.hits (x+t) (y+t))
  let bad (x : ℕ) := rules.biUnion (offsets x)
  let loss (t : ℕ) := B.filter (fun x => t∈bad x)
  have count (x : ℕ) : (bad x).card≤rules.card*r k h := calc
    _ ≤ ∑R∈rules, (offsets x R).card := card_biUnion_le
    _ ≤ ∑_R∈rules, r k h := sum_le_sum (fun R _ =>
      le_r (filter_subset _ _) (offsets_free hk B free R x h))
    _ = _ := by simp
  have total : (∑t∈range h, (loss t).card)≤B.card*(rules.card*r k h) := calc
    _ = ∑t∈range h, ∑x∈B, (if t∈bad x then 1 else 0 : ℕ) := by simp [loss]
    _ = ∑x∈B, ∑t∈range h, (if t∈bad x then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑x∈B, (bad x).card := by
      apply sum_le_sum
      intro x _
      simp only [sum_boole,Nat.cast_id]
      apply card_le_card
      exact fun _ ht => (mem_filter.mp ht).2
    _ ≤ ∑_x∈B, rules.card*r k h := sum_le_sum (fun x _ => count x)
    _ = _ := by simp
  let damaged := fun t => loss t ∪ B.filter (fun x => x+t∈X)
  have equality (t : ℕ) : (B.filter (fun x => x+t∈X)).image (·+t) = shift B t∩X := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩,(mem_filter.mp hx).2⟩
    · intro hz
      obtain ⟨hb,hX⟩ := mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hX⟩,rfl⟩
  have both : (∑t∈range h,(damaged t).card) ≤ (B.card*rules.card+X.card)*r k h := calc
    _ ≤ ∑t∈range h, ((loss t).card+((shift B t)∩X).card) := by
      apply sum_le_sum
      intro t _
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      rw [←equality,card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
    _ ≤ B.card*(rules.card*r k h)+X.card*r k h := by
      rw [sum_add_distrib]
      exact Nat.add_le_add total (Erdos142Erasure.incidences (by omega) free X)
    _ = _ := by ring
  obtain ⟨t,ht,hmin⟩ := (range h).exists_min_image (fun u => (damaged u).card)
    (nonempty_range_iff.mpr hh.ne')
  have cheap : h*(damaged t).card≤(B.card*rules.card+X.card)*r k h := calc
    _ = ∑_u∈range h,(damaged t).card := by simp
    _ ≤ ∑u∈range h,(damaged u).card := sum_le_sum hmin
    _ ≤ _ := both
  let A := B \ damaged t
  have sub : shift A t⊆shift B t := image_subset_image sdiff_subset
  refine ⟨t,mem_range.mp ht,shift A t,?_,
    fun a d hit => shift_free (by omega) free t a d (fun j hj => sub (hit j hj)),?_,?_⟩
  · intro z hz
    refine mem_sdiff.mpr ⟨sub hz,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact fun e => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩))
  · intro R hR x hx y hy eqn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_sdiff.mp hu).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
      mem_biUnion.mpr ⟨R,hR,mem_filter.mpr ⟨ht,v,(mem_sdiff.mp hv).1,eqn⟩⟩⟩))
  · have hc : (shift A t).card=A.card := card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
    have incl : damaged t⊆B := union_subset (filter_subset _ _) (filter_subset _ _)
    have part : A.card=B.card-(damaged t).card := card_sdiff_of_subset incl
    have le := card_le_card incl
    rwa [hc,show B.card-A.card=(damaged t).card by omega]

/-- For affine equations alone, one short translation deletes at most
the number of rules times the local extremal density of the input cap. -/
theorem select {k h : ℕ} (hk : 3≤k) (hh : 0<h) (B : Finset ℕ) (free : APFree k B)
    (rules : Finset Rule) : ∃ t<h, ∃ D⊆shift B t, APFree k D ∧ Avoids rules D ∧
      h*(B.card-D.card) ≤ B.card*(rules.card*r k h) := by
  simpa [Nat.mul_assoc] using select_erasing hk hh B free rules ∅

/-- Uniform finite stability. Arbitrarily chosen coefficients in m rules
cost at most twice the local extremal number at width m times r(k,N). -/
theorem avoid_erasing {k : ℕ} (hk : 3≤k) (N : ℕ) (rules : Finset Rule) (X : Finset ℕ) :
    ∃ D⊆range N \ X, APFree k D ∧ Avoids rules D ∧
      r k N ≤ D.card+2*r k (rules.card*r k N+X.card) := by
  classical
  let h := rules.card*r k N+X.card
  obtain ⟨A,sub,free,cardA⟩ := r_spec (by omega : 0<k) N
  by_cases trivial : h=0
  · have Xe : X=∅ := card_eq_zero.mp (by dsimp [h] at trivial; omega)
    have prod : rules.card*r k N=0 := by dsimp [h] at trivial; omega
    rcases Nat.mul_eq_zero.mp prod with he|hr
    · have re : rules=∅ := card_eq_zero.mp he
      exact ⟨A,by simpa [Xe] using sub,free,by simp [Avoids,re],by omega⟩
    · exact ⟨∅,empty_subset _,(fun a d hit => (notMem_empty _ (hit 0 (by omega))).elim),
        by simp [Avoids],by simp [hr]⟩
  have pos := Nat.pos_of_ne_zero trivial
  by_cases big : N<h
  · have hi := r_mono k big.le
    exact ⟨∅,empty_subset _,(fun a d hit => (notMem_empty _ (hit 0 (by omega))).elim),
      by simp [Avoids],by change r k N ≤ 0+2*r k h; omega⟩
  obtain ⟨B,hB,hf,hc⟩ := r_spec (by omega : 0<k) (N-h)
  obtain ⟨t,ht,D,hD,hfree,clean,cost⟩ := select_erasing hk pos B hf rules X
  have hb : B.card≤r k N := hc.trans_le (r_mono k (Nat.sub_le ..))
  have budget : B.card*rules.card+X.card ≤ h := by
    rw [Nat.mul_comm]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _
  have drop : B.card-D.card≤r k h := Nat.le_of_mul_le_mul_left
    (cost.trans (Nat.mul_le_mul_right _ budget)) pos
  have bound := r_add_le k (N-h) h (by omega)
  rw [Nat.sub_add_cancel (by omega : h≤N)] at bound
  refine ⟨D,?_,hfree,clean,?_⟩
  · intro z hz
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (hD hz)).2⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_sdiff.mp (hD hz)).1
    have := mem_range.mp (hB hb)
    exact mem_range.mpr (by omega)
  · change r k N≤D.card+2*r k h
    omega

/-- Uniform finite stability for affine rules alone. -/
theorem avoid {k : ℕ} (hk : 3≤k) (N : ℕ) (rules : Finset Rule) :
    ∃ D⊆range N, APFree k D ∧ Avoids rules D ∧
      r k N ≤ D.card+2*r k (rules.card*r k N) := by
  simpa using avoid_erasing hk N rules ∅

/-- A finite modulus of relative stability at every scale. -/
theorem scale {k N j : ℕ} (hk : 3≤k) (rules : Finset Rule)
    (small : 3^j*(rules.card*r k N)≤N) :
    ∃ D⊆range N, APFree k D ∧ Avoids rules D ∧ 2^j*(r k N-D.card)≤2*r k N := by
  obtain ⟨D,sub,free,clean,loss⟩ := avoid hk N rules
  have growth (i m : ℕ) : 2^i*r k m ≤ r k (3^i*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*m))
  refine ⟨D,sub,free,clean,?_⟩
  calc
    _ ≤ 2^j*(2*r k (rules.card*r k N)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(2^j*r k (rules.card*r k N)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 ((growth _ _).trans (r_mono k small))

/-- The equation 2x-y=c that forbids the first three terms of a
progression starting at a prescribed site c and continuing into the tail. -/
def anchor (c : ℕ) : Rule := ⟨2,-1,c,by decide,by decide⟩

/-- A distant tail avoiding the anchored pairs can be adjoined to the
whole prescribed prefix. -/
theorem adjoin {k w : ℕ} (hk : 3≤k) {P D : Finset ℕ} (low : P⊆range w)
    (freeP : APFree k P) (freeD : APFree k D)
    (high : ∀ z∈D, k*w≤z) (clean : Avoids (P.image anchor) D) : APFree k (P∪D) := by
  intro a d hit
  have casesAt (j : ℕ) (hj : j<k) := mem_union.mp (hit j hj)
  by_cases large : w≤a
  · apply freeD a d
    intro j hj
    rcases casesAt j hj with hb|hd
    · have := mem_range.mp (low hb); omega
    · exact hd
  have small : a<w := by omega
  by_cases little : d<w
  · apply freeP a d
    intro j hj
    rcases casesAt j hj with hp|hd
    · exact hp
    · have guard := high _ hd
      have q := Nat.mul_le_mul_left j little.le
      have v := Nat.mul_le_mul_right w (show j+1≤k by omega)
      rw [Nat.add_one_mul] at v
      omega
  have ak : a∈P := by
    rcases casesAt 0 (by omega) with hp|hd
    · simpa using hp
    · simp only [zero_mul,add_zero] at hd
      have := high _ hd
      have := Nat.le_mul_of_pos_left w (by omega : 0<k)
      omega
  have tail (j : ℕ) (hj : j<k) (pos : 0<j) : a+j*d∈D := by
    rcases casesAt j hj with hp|hd
    · have := mem_range.mp (low hp)
      have := Nat.le_mul_of_pos_left d pos
      omega
    · exact hd
  exfalso
  apply clean _ (mem_image_of_mem anchor ak) _ (tail 1 (by omega) (by omega))
    _ (tail 2 (by omega) (by omega))
  simp [Rule.hits,anchor]
  ring

/-- Prescribing an entire initial segment of the indicator costs an
explicit affine-rule error plus the extremum of a fixed initial gap. -/
theorem prefix_bound {k w N : ℕ} (hk : 3≤k) {P : Finset ℕ} (low : P⊆range w)
    (freeP : APFree k P) (fit : w≤N) :
    ∃ A⊆range N, APFree k A ∧ A∩range w=P ∧
      r k N≤A.card+2*r k (P.card*r k N)+r k (k*w) := by
  classical
  let rules := P.image anchor
  obtain ⟨D,sub,freeD,clean,loss⟩ := avoid hk N rules
  let T := D \ range (k*w)
  have high (z : ℕ) (hz : z∈T) : k*w≤z := by
    have e := (mem_sdiff.mp hz).2
    simpa only [mem_range,not_lt] using e
  have cap := adjoin hk low freeP (D:=T)
    (fun a d hit => freeD a d (fun j hj => (mem_sdiff.mp (hit j hj)).1)) high
    (fun R hR x hx y hy => clean R hR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
  have inside : P∪T ⊆ range N := union_subset (low.trans (range_mono fit)) (sdiff_subset.trans sub)
  have pattern : (P∪T)∩range w=P := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hw⟩ := mem_inter.mp hx
      rcases mem_union.mp hu with hp | ht
      · exact hp
      · have := high _ ht
        have := mem_range.mp hw
        have := Nat.le_mul_of_pos_left w (by omega : 0<k)
        omega
    · intro hx
      exact mem_inter.mpr ⟨mem_union_left _ hx,low hx⟩
  have deleted : (D∩range (k*w)).card ≤ r k (k*w) := le_r inter_subset_right
    (fun a d hit => freeD a d (fun j hj => (mem_inter.mp (hit j hj)).1))
  have part := card_sdiff_add_card_inter D (range (k*w))
  have size := card_le_card (subset_union_right (s₁:=P) (s₂:=T))
  have count : rules.card≤P.card := card_image_le
  have mon := r_mono k (Nat.mul_le_mul_right (r k N) count)
  change T.card+_=D.card at part
  exact ⟨P∪T,inside,cap,pattern,by omega⟩

/-- At all sufficiently large interval lengths the indicator of a cap
on any fixed initial segment can be prescribed, with vanishing relative loss. -/
theorem prefix_eventually {k w : ℕ} (hk : 3≤k) {P : Finset ℕ} (low : P⊆range w)
    (freeP : APFree k P) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ A⊆range N, APFree k A ∧ A∩range w=P ∧
      2^j*(r k N-A.card)≤3*r k N := by
  have growth (i m : ℕ) : 2^i*r k m ≤ r k (3^i*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*m))
  filter_upwards [(inverseDensityLevel_tendsto k).eventually
      (eventually_ge_atTop (3^j*P.card)),eventually_ge_atTop (ack (4*k+1) (k+1)),
      eventually_ge_atTop (3^j*(k*w)),eventually_ge_atTop w] with N hd hN hgap fit
  obtain ⟨A,sub,free,pat,loss⟩ := prefix_bound hk low freeP fit
  have budget : 3^j*(P.card*r k N)≤N := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right (r k N) hd).trans (inverseDensityLevel_mul_lt hk hN).le
  have small := (growth j (P.card*r k N)).trans (r_mono k budget)
  have gap := (growth j (k*w)).trans (r_mono k hgap)
  refine ⟨A,sub,free,pat,?_⟩
  calc
    _ ≤ 2^j*(2*r k (P.card*r k N)+r k (k*w)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(2^j*r k (P.card*r k N))+2^j*r k (k*w) := by ring
    _ ≤ _ := by omega

private structure Stage (k : ℕ) where
  width : ℕ
  sites : Finset ℕ
  fits : sites⊆range width
  free : APFree k sites

private lemma next_stage {k : ℕ} (hk : 3≤k) (i : ℕ) (X : Stage k) :
    ∃ Y : Stage k, X.width<Y.width ∧ Y.sites∩range X.width=X.sites ∧
      2^i*(r k Y.width-Y.sites.card)≤3*r k Y.width := by
  have event := (prefix_eventually hk X.fits X.free i).and (eventually_gt_atTop X.width)
  obtain ⟨n,⟨S,sub,free,agree,cost⟩,big⟩ := event.exists
  exact ⟨⟨n,S,sub,free⟩,big,agree,cost⟩

/-- A single infinite cap has a sequence of prefixes asymptotically attaining
the unrestricted interval extremum. The initial indicator may be prescribed. -/
theorem infinite_limsup {k w : ℕ} (hk : 3≤k) (P : Finset ℕ) (low : P⊆range w)
    (freeP : APFree k P) :
    ∃ S : Set ℕ, (∀ a d : ℕ, (∀ j<k, a+j*d∈S) → d=0) ∧
      (range w).filter (·∈S)=P ∧ ∀ j n : ℕ, ∃ N≥n,
      2^j*(r k N-((range N).filter (·∈S)).card)≤3*r k N := by
  classical
  let stages : ℕ→Stage k := Nat.rec ⟨w,P,low,freeP⟩
    (fun i X => Classical.choose (next_stage hk i X))
  have step (i : ℕ) := Classical.choose_spec (next_stage hk i (stages i))
  have st (i : ℕ) : (stages i).width<(stages (i+1)).width ∧
      (stages (i+1)).sites∩range (stages i).width=(stages i).sites ∧
      2^i*(r k (stages (i+1)).width-(stages (i+1)).sites.card)≤3*r k (stages (i+1)).width := step i
  have widthMono : StrictMono (fun i => (stages i).width) := strictMono_nat_of_lt_succ (fun i => (st i).1)
  have grow (i : ℕ) : i≤(stages i).width := by
    induction i with
    | zero => omega
    | succ i ih => have hh := (st i).1; omega
  have mono : Monotone (fun i => (stages i).sites) := monotone_nat_of_le_succ (fun i => by
    rw [←(st i).2.1]
    exact inter_subset_left)
  have back (i j : ℕ) (le : i≤j) {x : ℕ} (hx : x<(stages i).width)
      (hs : x∈(stages j).sites) : x∈(stages i).sites := by
    induction j,le using Nat.le_induction with
    | base => exact hs
    | succ j le ih =>
      apply ih
      rw [←(st j).2.1]
      exact mem_inter.mpr ⟨hs,mem_range.mpr (hx.trans_le (widthMono.monotone le))⟩
  let S : Set ℕ := {x | ∃ i, x∈(stages i).sites}
  have agree (i : ℕ) : (range (stages i).width).filter (·∈S)=(stages i).sites := by
    ext x
    constructor
    · intro hx
      obtain ⟨fit,j,hj⟩ := mem_filter.mp hx
      rcases le_total j i with e|e
      · exact mono e hj
      · exact back i j e (mem_range.mp fit) hj
    · intro hx
      exact mem_filter.mpr ⟨(stages i).fits hx,i,hx⟩
  refine ⟨S,?_,agree 0,?_⟩
  · intro a d hit
    let i := a+k*d+1
    apply (stages i).free a d
    intro j hj
    rw [←agree i]
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le
      (by dsimp [i]; have := Nat.mul_le_mul_right d hj.le; omega) (grow i)),hit j hj⟩
  · intro j n
    let i := max j n
    refine ⟨(stages (i+1)).width, (le_max_right j n).trans ((Nat.le_succ i).trans (grow (i+1))),?_⟩
    rw [agree (i+1)]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<2) (le_max_left j n))).trans (st i).2.2

/-- The space of progression-free binary sequences with the product subspace topology. -/
abbrev CapSpace (k : ℕ) := {u : ℕ→Bool // ∀ a d : ℕ, (∀ j<k, u (a+j*d)=true) → d=0}

def prefixSites {k : ℕ} (u : CapSpace k) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun i => u.val i=true)

private lemma prefix_free {k : ℕ} (u : CapSpace k) (N : ℕ) : APFree k (prefixSites u N) :=
  fun a d hit => u.property a d (fun j hj => (mem_filter.mp (hit j hj)).2)

private def finiteCap {k : ℕ} (D : Finset ℕ) (free : APFree k D) : CapSpace k :=
  ⟨fun z => decide (z∈D),fun a d hit => free a d (fun j hj => of_decide_eq_true (hit j hj))⟩

private lemma prefix_finite {k N : ℕ} {D : Finset ℕ} (free : APFree k D)
    (fit : D⊆range N) : prefixSites (finiteCap D free) N=D := by
  ext x
  constructor
  · intro h
    exact of_decide_eq_true (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨fit h,decide_eq_true h⟩

private lemma open_prefix_event {k : ℕ} (W : ℕ→Finset ℕ→Prop) :
    IsOpen {u : CapSpace k | ∃ N, W N (prefixSites u N)} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨N,hN⟩
  let U := ⋂ i : Fin N, {v : CapSpace k | v.val i=u.val i}
  have opened : IsOpen U := isOpen_iInter_of_finite (fun i => by
    change IsOpen ((fun v : CapSpace k => v.val i) ⁻¹' ({u.val i} : Set Bool))
    have cont : Continuous (fun v : CapSpace k => v.val i) :=
      (continuous_apply i.val).comp (continuous_subtype_val : Continuous (Subtype.val : CapSpace k→(ℕ→Bool)))
    exact (isOpen_discrete _).preimage cont)
  have hu : u∈U := Set.mem_iInter.mpr (fun _ => rfl)
  apply mem_of_superset (opened.mem_nhds hu)
  intro v hv
  have same : prefixSites v N=prefixSites u N := by
    apply filter_congr
    intro i hi
    have e : v.val i=u.val i := Set.mem_iInter.mp hv ⟨i,mem_range.mp hi⟩
    simp only [e]
  exact ⟨N,same ▸ hN⟩

private lemma dense_of_prefix {k : ℕ} {V : Set (CapSpace k)}
    (extn : ∀ (u : CapSpace k) (w : ℕ), ∃ v∈V, ∀ i<w, v.val i=u.val i) : Dense V := by
  intro u
  choose v hv agree using extn u
  apply mem_closure_of_tendsto (f:=v) (b:=atTop) _ (Eventually.of_forall hv)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with w hw
  exact (agree w i hw).symm

private lemma bits_agree {k w : ℕ} {u : CapSpace k} {D : Finset ℕ} (free : APFree k D)
    (pattern : D∩range w=prefixSites u w) : ∀i<w, (finiteCap D free).val i=u.val i := by
  intro i hi
  have iff' : i∈D ↔ u.val i=true := by
    have z := Finset.ext_iff.mp pattern i
    simpa [prefixSites,hi] using z
  change decide (i∈D)=u.val i
  cases e : u.val i <;> simp_all

/-- In the space of infinite k-free sets a comeagre set has relative
upper envelope one and relative lower envelope zero. -/
theorem generic_oscillation {k : ℕ} (hk : 3≤k) :
    ∀ᶠ u : CapSpace k in residual (CapSpace k), ∀ j n : ℕ,
      (∃ N≥n, 2^j*(r k N-(prefixSites u N).card)≤3*r k N) ∧
      (∃ N≥n, 2^j*(prefixSites u N).card≤r k N) := by
  apply eventually_countable_forall.mpr
  intro j
  apply eventually_countable_forall.mpr
  intro n
  apply Filter.Eventually.and
  · let W N (S : Finset ℕ) := n≤N ∧ 2^j*(r k N-S.card)≤3*r k N
    apply residual_of_dense_open (open_prefix_event W)
    apply dense_of_prefix
    intro u w
    have e := (prefix_eventually hk (filter_subset _ _ : prefixSites u w⊆range w)
      (prefix_free u w) j).and (eventually_ge_atTop n)
    obtain ⟨N,⟨D,fit,free,agree,large⟩,hn⟩ := e.exists
    exact ⟨finiteCap D free,⟨N,hn,by simpa only [prefix_finite free fit] using large⟩,
      bits_agree free agree⟩
  · let W N (S : Finset ℕ) := n≤N ∧ 2^j*S.card≤r k N
    apply residual_of_dense_open (open_prefix_event W)
    apply dense_of_prefix
    intro u w
    let D := prefixSites u w
    have df := prefix_free u w
    have bound : D⊆range w := filter_subset _ _
    have e := ((r_tendsto k hk).eventually (eventually_ge_atTop (2^j*D.card))).and
      ((eventually_ge_atTop n).and (eventually_ge_atTop w))
    obtain ⟨N,large,hn,hw⟩ := e.exists
    refine ⟨finiteCap D df,⟨N,hn,?_⟩,bits_agree df (inter_eq_left.mpr bound)⟩
    rw [prefix_finite (D:=D) df (bound.trans (range_mono hw))]
    exact large

private lemma r_le_width {k : ℕ} (hk : 0<k) (n : ℕ) : r k n≤n := by
  obtain ⟨A,fit,_,hc⟩ := r_spec hk n
  simpa [hc] using card_le_card fit

lemma behrend_le {k : ℕ} (hk : 3≤k) (n : ℕ) :
    (n:ℝ)*Real.exp (-4*Real.sqrt (Real.log n))≤r k n := by
  obtain ⟨A,fit,hc,free⟩ := rothNumberNat_spec n
  have cap : APFree k A := by
    intro a d hit
    have h := free (a:=a) (b:=a+d) (c:=a+2*d)
      (by simpa using hit 0 (by omega)) (by simpa using hit 1 (by omega))
      (by simpa using hit 2 (by omega)) (by omega)
    omega
  have sz : rothNumberNat n≤r k n := hc ▸ le_r fit cap
  exact (Behrend.roth_lower_bound (N:=n)).trans (by exact_mod_cast sz)

/-- Arbitrarily large L-block intervals fall less than one full block
short of the subadditive upper bound. -/
theorem near_linear_blocks {k L : ℕ} (hk : 3≤k) (hL : 2≤L) (n₀ : ℕ) :
    ∃ n≥n₀, (L-1)*r k n≤r k (L*n) := by
  by_contra! bad
  have positive : 0<L-1 := by omega
  have upper (t : ℕ) : r k (L^(t+n₀))≤(L-1)^t*L^n₀ := by
    induction t with
    | zero => simpa using r_le_width (k:=k) (by omega) (L^n₀)
    | succ t ih =>
      have haveBase : n₀≤L^(t+n₀) := (Nat.lt_pow_self (n:=t+n₀) (by omega : 1<L)).le.trans'
        (Nat.le_add_left ..)
      rw [show t+1+n₀=(t+n₀)+1 by omega,pow_succ' L,pow_succ' (L-1),Nat.mul_assoc]
      exact (bad _ haveBase).le.trans (Nat.mul_le_mul_left _ ih)
  let z := Real.log (L:ℝ)-Real.log ((L-1:ℕ):ℝ)
  have lpos : 0<(L:ℝ) := by positivity
  have smallpos : 0<((L-1:ℕ):ℝ) := by exact_mod_cast positive
  have zpos : 0<z := sub_pos.mpr ((Real.log_lt_log_iff smallpos lpos).mpr (by exact_mod_cast (show L-1<L by omega)))
  obtain ⟨q,hq⟩ := exists_nat_gt (32*Real.log (L:ℝ)/z^2)
  let t := max q (n₀+1)
  have tpos : 0<(t:ℝ) := by exact_mod_cast (show 0<t by dsimp [t]; omega)
  have lt : 32*Real.log (L:ℝ)<(t:ℝ)*z^2 :=
    (div_lt_iff₀ (sq_pos_of_pos zpos)).mp (hq.trans_le (by exact_mod_cast le_max_left q (n₀+1)))
  have lo := behrend_le hk (L^(t+n₀))
  have up : ((r k (L^(t+n₀))):ℝ) ≤ ((L-1:ℕ):ℝ)^t*(L:ℝ)^n₀ := by exact_mod_cast upper t
  have h := lo.trans up
  push_cast at h
  rw [Real.log_pow] at h
  have logbd := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp] at logbd
  let R := Real.sqrt (((t:ℝ)+(n₀:ℝ))*Real.log (L:ℝ))
  have rpos : 0≤R := Real.sqrt_nonneg _
  have logpos : 0≤Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤L by omega))
  have lin : (t:ℝ)*z≤4*R := by
    dsimp [z,R]
    push_cast at logbd
    linarith
  have sqle := mul_self_le_mul_self (mul_nonneg tpos.le zpos.le) lin
  have square : R^2=((t:ℝ)+(n₀:ℝ))*Real.log (L:ℝ) := Real.sq_sqrt (by positivity)
  have before : (n₀:ℝ)≤t := by exact_mod_cast (show n₀≤t by dsimp [t]; omega)
  nlinarith [mul_lt_mul_of_pos_left lt tpos,mul_le_mul_of_nonneg_right before logpos]

/-- Relative sites in the ordinary interval [a,a+n). -/
def segmentSites {k : ℕ} (u : CapSpace k) (a n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => u.val (a+i)=true)

private lemma segment_le {k : ℕ} (u : CapSpace k) (a n : ℕ) :
    (segmentSites u a n).card≤r k n := by
  apply le_r (filter_subset _ _)
  intro s d hit
  apply u.property (a+s) d
  intro j hj
  simpa only [Nat.add_assoc] using (mem_filter.mp (hit j hj)).2

private lemma count_add {k : ℕ} (u : CapSpace k) (a n : ℕ) :
    (prefixSites u (a+n)).card=(prefixSites u a).card+(segmentSites u a n).card := by
  simpa [prefixSites,segmentSites] using
    (sum_range_add (fun i => if u.val i=true then (1:ℕ) else 0) a n)

private lemma block_upper {k : ℕ} (hk : 0<k) (L n : ℕ) : r k (L*n)≤L*r k n := by
  induction L with
  | zero => simpa using r_le_width (k:=k) hk 0
  | succ L ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (r_add_le k _ _ hk).trans (Nat.add_le_add_right ih _)

/-- Near saturation of a partition controls every translated subinterval.
Only the two edge cells and the global partition deficit contribute. -/
theorem window_loss {k n L : ℕ} (hk : 0<k) (hn : 0<n) (u : CapSpace k)
    (dense : L*r k n≤(prefixSites u (L*n)).card+2*r k n)
    {a M : ℕ} (fit : a+M≤L*n) :
    r k M ≤ (segmentSites u a M).card+5*r k n := by
  let b := L*n-(a+M)
  have len : a+M+b=L*n := by dsimp [b]; omega
  have decomp : (prefixSites u (L*n)).card=(prefixSites u a).card+
      (segmentSites u a M).card+(segmentSites u (a+M) b).card := by
    conv_lhs => rw [←len,count_add u (a+M) b,count_add]
  have first : (prefixSites u a).card≤r k a := le_r (filter_subset _ _) (prefix_free u a)
  have last := segment_le u (a+M) b
  have cover (m : ℕ) : r k m≤(m/n+1)*r k n := by
    apply (r_mono k ?_).trans (block_upper hk _ n)
    have hm := Nat.div_add_mod m n
    have hrem := Nat.mod_lt m hn
    rw [Nat.add_one_mul,Nat.mul_comm (m/n) n]
    omega
  have beats : a/n+M/n+b/n≤L := by
    calc
      _ ≤ (a+M)/n+b/n := Nat.add_le_add_right (Nat.div_add_div_le_add_div ..) _
      _ ≤ (a+M+b)/n := Nat.div_add_div_le_add_div ..
      _ = L := by rw [len,Nat.mul_div_cancel _ hn]
  have total : r k a+r k M+r k b≤(L+3)*r k n := calc
    _ ≤ (a/n+1)*r k n+(M/n+1)*r k n+(b/n+1)*r k n :=
      Nat.add_le_add (Nat.add_le_add (cover a) (cover M)) (cover b)
    _ = (a/n+M/n+b/n+3)*r k n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right beats 3)
  rw [Nat.add_mul] at total
  omega

/-- Any prescribed cap prefix extends to arbitrarily far multiplicative
windows [X,KX]. Every interval of length at least X within [0,KX)
has an extremal count up to relative error 2⁻ʲ, simultaneously. -/
theorem prefix_windows {k w : ℕ} (hk : 3≤k) (P : Finset ℕ) (low : P⊆range w)
    (cap : APFree k P) (K j start : ℕ) (hK : 0<K) :
    ∃ X≥start, ∃ u : CapSpace k, prefixSites u w=P ∧
      ∀ a M : ℕ, X≤M → a+M≤K*X →
        2^j*(r k M-(segmentSites u a M).card)≤r k M := by
  let g := 5*2^j+1
  let L := K*g
  have hg : 2≤g := by dsimp [g]; have := (pow_pos (by omega : 0<2) j); omega
  have hgl : g≤L := Nat.le_mul_of_pos_left _ hK
  have hL : 2≤L := hg.trans hgl
  obtain ⟨threshold,good⟩ := eventually_atTop.mp (prefix_eventually hk low cap (3*L))
  obtain ⟨n,hs,linear⟩ := near_linear_blocks hk hL (max (max threshold start) 1)
  have hn : 0<n := by omega
  have nstart : start≤n := by omega
  have hN : threshold≤L*n := (show threshold≤n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨A,sub,free,pattern,loss⟩ := good _ hN
  let u := finiteCap A free
  have count : prefixSites u (L*n)=A := prefix_finite free sub
  have edge : r k (L*n)≤A.card+r k n := by
    have e : (3*L)*(r k (L*n)-A.card)≤(3*L)*r k n := calc
      _ ≤ 2^(3*L)*(r k (L*n)-A.card) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=3*L)).le
      _ ≤ 3*r k (L*n) := loss
      _ ≤ _ := by rw [Nat.mul_assoc 3 L (r k n)]; exact Nat.mul_le_mul_left 3 (block_upper (k:=k) (by omega) L n)
    have := Nat.le_of_mul_le_mul_left e (by omega : 0<3*L)
    omega
  have full : L*r k n=(L-1)*r k n+r k n := by
    conv_lhs => rw [show L=(L-1)+1 by omega,Nat.add_one_mul]
  have large : L*r k n≤(prefixSites u (L*n)).card+2*r k n := by rw [count]; omega
  refine ⟨g*n,nstart.trans (Nat.le_mul_of_pos_left n (by omega)),u,?_,?_⟩
  · ext x
    have e := Finset.ext_iff.mp pattern x
    simp [prefixSites,u,finiteCap,mem_inter] at e ⊢
    tauto
  · intro a M hm hnM
    have len : K*(g*n)=L*n := (Nat.mul_assoc ..).symm
    have gap := window_loss (by omega) hn u large (hnM.trans_eq len)
    have top : r k (L*n)≤r k (g*n)+(L-g)*r k n := by
      have h := r_add_le k (g*n) ((L-g)*n) (by omega)
      rw [←Nat.add_mul,Nat.add_sub_of_le hgl] at h
      exact h.trans (Nat.add_le_add_left (block_upper (by omega) (L-g) n) _)
    have pieces : L*r k n=g*r k n+(L-g)*r k n := by
      rw [←Nat.add_mul,Nat.add_sub_of_le hgl]
    have factor : g*r k n=5*2^j*r k n+r k n := Nat.add_one_mul ..
    have endpoint := r_mono k hm
    calc
      _ ≤ 2^j*(5*r k n) := Nat.mul_le_mul_left _ (by omega)
      _ = 5*2^j*r k n := by ring
      _ ≤ r k M := by omega

private def finSegment (S : Finset ℕ) (a M : ℕ) := (range M).filter (fun x => a+x∈S)

private lemma finSegment_prefix {k N a M : ℕ} (u : CapSpace k) (fit : a+M≤N) :
    finSegment (prefixSites u N) a M=segmentSites u a M := by
  ext i
  simp only [finSegment,prefixSites,segmentSites,mem_filter,mem_range]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,by omega,e.2⟩⟩

/-- Comeagre caps attain the extremal count across every translated
subinterval spanning a fixed fraction of arbitrarily large parent intervals. -/
theorem generic_windows {k : ℕ} (hk : 3≤k) :
    ∀ᶠ u : CapSpace k in residual (CapSpace k), ∀ K j start : ℕ, 0<K →
      ∃ X≥start, ∀ a M : ℕ, X≤M → a+M≤K*X →
        2^j*(r k M-(segmentSites u a M).card)≤r k M := by
  apply eventually_countable_forall.mpr
  intro K
  apply eventually_countable_forall.mpr
  intro j
  apply eventually_countable_forall.mpr
  intro start
  by_cases hK : 0<K
  · apply Filter.Eventually.mono _ (fun u h _ => h)
    let W (N : ℕ) (S : Finset ℕ) := ∃ X≥start, N=K*X ∧
      ∀ a M : ℕ, X≤M → a+M≤N → 2^j*(r k M-(finSegment S a M).card)≤r k M
    have event (u : CapSpace k) : (∃ N, W N (prefixSites u N)) ↔
        ∃ X≥start, ∀ a M : ℕ, X≤M → a+M≤K*X → 2^j*(r k M-(segmentSites u a M).card)≤r k M := by
      constructor
      · rintro ⟨_,X,hX,rfl,all⟩
        exact ⟨X,hX,fun a M hm fit => (finSegment_prefix u fit) ▸ all a M hm fit⟩
      · rintro ⟨X,hX,all⟩
        refine ⟨K*X,X,hX,rfl,?_⟩
        intro a M hm fit
        rw [finSegment_prefix u fit]
        exact all a M hm fit
    have freq : ∀ᶠ u : CapSpace k in residual _, ∃ N, W N (prefixSites u N) := by
      apply residual_of_dense_open (open_prefix_event W)
      apply dense_of_prefix
      intro u w
      obtain ⟨X,hX,v,agree,all⟩ := prefix_windows hk (prefixSites u w) (filter_subset _ _)
        (prefix_free u w) K j start hK
      refine ⟨v,(event v).mpr ⟨X,hX,all⟩,?_⟩
      intro i hi
      have eq := Finset.ext_iff.mp agree i
      have equivalence : v.val i=true ↔ u.val i=true := by simpa [prefixSites,hi] using eq
      exact Bool.eq_iff_iff.mpr equivalence
    exact freq.mono (fun u => (event u).mp)
  · exact Eventually.of_forall (fun _ yes => (hK yes).elim)

/-- Progression-free binary sequences form a compact subspace of Cantor space. -/
theorem compact_caps (k : ℕ) : CompactSpace (CapSpace k) := by
  let C := {u : ℕ→Bool | ∀ a d : ℕ, (∀ j<k, u (a+j*d)=true) → d=0}
  apply (isCompact_iff_compactSpace (s:=C)).mp
  apply IsClosed.isCompact
  dsimp only [C]
  have one (a d : ℕ) : IsClosed {u : ℕ→Bool | (∀ j<k, u (a+j*d)=true) → d=0} := by
    by_cases z : d=0
    · simp [z]
    have eq : {u : ℕ→Bool | (∀ j<k, u (a+j*d)=true) → d=0} =
        ⋃ j : Fin k, {u | u (a+j.val*d)=false} := by
      ext u
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · intro h
        by_contra! missing
        apply z
        apply h
        intro j hl
        exact Bool.eq_true_of_not_eq_false (missing ⟨j,hl⟩)
      · rintro ⟨j,hj⟩ all
        have := all j.val j.isLt
        simp_all
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro j
    change IsClosed ((fun u : ℕ→Bool => u (a+j.val*d)) ⁻¹' {false})
    exact isClosed_singleton.preimage (continuous_apply _)
  have eq : {u : ℕ→Bool | ∀ a d : ℕ, (∀ j<k, u (a+j*d)=true) → d=0} =
      ⋂ a : ℕ, ⋂ d : ℕ, {u | (∀ j<k, u (a+j*d)=true) → d=0} := by ext; simp
  rw [eq]
  exact isClosed_iInter (fun a => isClosed_iInter (one a))

/-- The simultaneous large-window and low-count conclusions hold on a
dense set of genuinely existing infinite sequences. -/
theorem dense_oscillating_windows {k : ℕ} (hk : 3≤k) :
    Dense {u : CapSpace k |
      (∀ K j start : ℕ, 0<K → ∃ X≥start, ∀ a M : ℕ, X≤M → a+M≤K*X →
        2^j*(r k M-(segmentSites u a M).card)≤r k M) ∧
      ∀ j n : ℕ, ∃ N≥n, 2^j*(prefixSites u N).card≤r k N} := by
  let _ := compact_caps k
  apply dense_of_mem_residual
  exact (generic_windows hk).and ((generic_oscillation hk).mono (fun _ h j n => (h j n).2))

/-- One infinite cap captures at least a sixth of the interval extremum at
every length up to a constant additive error, using disjoint ternary blocks. -/
theorem constant_factor_all_scales {k : ℕ} (hk : 3≤k) :
    ∃ u : CapSpace k, ∀ N : ℕ, r k N≤6*(prefixSites u N).card+3 := by
  classical
  choose A fit cap size using fun i : ℕ => r_spec (k:=k) (by omega) (3^i)
  let B (i : ℕ) := shift (A i) (2*3^i)
  have bounds {i z : ℕ} (h : z∈B i) : 2*3^i≤z ∧ z<3^(i+1) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := mem_range.mp (fit i hx)
    rw [pow_succ' 3]
    omega
  have capB (i : ℕ) : APFree k (B i) := shift_free (by omega) (cap i) _
  have all : ∀ a d : ℕ, (∀ j<k, ∃ i, a+j*d∈B i) → d=0 := by
    intro a d hit
    obtain ⟨s,top⟩ := hit (k-1) (by omega)
    let p := 3^s
    have hi : a+(k-1)*d < 3*p := by simpa [p,pow_succ'] using (bounds top).2
    have topLow : 2*p≤a+(k-1)*d := (bounds top).1
    have loc (j : ℕ) (hj : j<k) : a+j*d∈B s ∨ a+j*d<p := by
      obtain ⟨i,atI⟩ := hit j hj
      have b := bounds atI
      rcases lt_trichotomy i s with before | rfl | after
      · exact Or.inr (b.2.trans_le (Nat.pow_le_pow_right (by decide) before))
      · exact Or.inl atI
      · have pbig : 3*p≤3^i := by
          simpa only [p,pow_succ'] using Nat.pow_le_pow_right (n:=3) (by decide) after
        have hle := Nat.mul_le_mul_right d (show j≤k-1 by omega)
        omega
    by_cases starts : p≤a
    · exact capB s a d (fun j hj => (loc j hj).resolve_right (by omega))
    by_cases jump : p<d
    · have second := (loc 1 (by omega)).resolve_right (by simp; omega)
      have bound : 2*p≤a+d := by simpa using (bounds second).1
      have stay := Nat.mul_le_mul_right d (show 2≤k-1 by omega)
      omega
    · have below (j : ℕ) (hj : j<k) : a+j*d<p := by
        induction j with
        | zero => simpa using Nat.lt_of_not_ge starts
        | succ j ih =>
          rcases loc (j+1) hj with bad|good
          · have high : 2*p≤a+(j+1)*d := (bounds bad).1
            have lo := ih (by omega)
            rw [Nat.add_one_mul j d] at high
            omega
          · exact good
      have := below (k-1) (by omega)
      omega
  let u : CapSpace k := ⟨fun x => decide (∃ i, x∈B i),
    fun a d hit => all a d (fun j hj => of_decide_eq_true (hit j hj))⟩
  let T (j : ℕ) := (range j).biUnion B
  have tbound {j x : ℕ} (hx : x∈T j) : x<3^j := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (bounds hx).2.trans_le (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
  have add (j : ℕ) : (T (j+1)).card=(T j).card+r k (3^j) := by
    have dis : Disjoint (B j) (T j) := disjoint_left.mpr (fun x hx ht => by
      have := (bounds hx).1
      have := tbound ht
      omega)
    have cnt : (B j).card=(A j).card := card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
    simp only [T,range_add_one,biUnion_insert,card_union_of_disjoint dis,cnt,size,Nat.add_comm]
  have sums (j : ℕ) : 3*r k (3^j)≤2*(T (j+1)).card+1 := by
    induction j with
    | zero =>
      have h := add 0
      have sz := r_le_width (k:=k) (by omega) 1
      simp [T] at h ⊢
      omega
    | succ j ih =>
      rw [add (j+1)]
      have low : r k (3^(j+1))≤3*r k (3^j) := by
        simpa only [pow_succ'] using block_upper (k:=k) (by omega) 3 (3^j)
      omega
  refine ⟨u,?_⟩
  intro N
  by_cases small : N<3
  · have := r_le_width (k:=k) (by omega) N
    omega
  let j := Nat.log 3 N-1
  have eq : Nat.log 3 N=j+1 := by
    have := Nat.le_log_of_pow_le (b:=3) (x:=1) (by decide) (by simpa using Nat.le_of_not_gt small : 3^1≤N)
    dsimp [j]
    omega
  have fits : 3^(j+1)≤N := eq ▸ Nat.pow_log_le_self 3 (by omega : N≠0)
  have next : N≤9*3^j := by
    have t := (Nat.lt_pow_succ_log_self (by decide : 1<3) N).le
    rw [eq] at t
    simpa only [pow_succ',←Nat.mul_assoc] using t
  have contained : T (j+1)⊆prefixSites u N := by
    intro x hx
    obtain ⟨i,_,hxB⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((tbound hx).trans_le fits),decide_eq_true ⟨i,hxB⟩⟩
  have le := (r_mono k next).trans (block_upper (by omega) 9 (3^j))
  have count := card_le_card contained
  have num := sums j
  omega

end Erdos142AffinePairs
