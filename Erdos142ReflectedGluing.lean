import Erdos142Deformation
import Erdos142AffinePairs

/-! Reflected adjacent intervals. A doubling deficit forces a single
probability distribution of test caps that detects every near-maximal source. -/
noncomputable section
namespace Erdos142ReflectedGluing
open Finset Erdos142General
open scoped Classical

private def flip (N x : ℕ) := 2*N-1-x

/-- Sites of the reflected right interval that complete a pair on the left. -/
def shadow (N : ℕ) (A : Finset ℕ) :=
  (range N).filter (fun b=>∃x∈A,∃y∈A, x+2*N=2*y+b+1)

/-- Deleting the singleton site of each mixed triple in either orientation
makes the two caps compatible for every progression length at least three. -/
theorem glue {k N : ℕ} (hk : 3≤k) {A B : Finset ℕ} (af : A⊆range N) (bf : B⊆range N)
    (ac : APFree k A) (bc : APFree k B) :
    A.card+B.card ≤ r k (2*N)+(B∩shadow N A).card+(A∩shadow N B).card := by
  classical
  let L := A\shadow N B
  let D := B\shadow N A
  let R := D.image (flip N)
  have lf {x : ℕ} (h : x∈L) : x<N := mem_range.mp (af (mem_sdiff.mp h).1)
  have df {x : ℕ} (h : x∈D) : x<N := mem_range.mp (bf (mem_sdiff.mp h).1)
  have rp {x : ℕ} (h : x∈R) : ∃b∈D,x+b+1=2*N ∧ N≤x ∧ x<2*N := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := df hb
    exact ⟨b,hb,by dsimp [flip]; omega⟩
  have rc : APFree k R := by
    apply Erdos142SumsetModel.free_image hk (fun a d terms=>bc a d (fun j hj=>(mem_sdiff.mp (terms j hj)).1))
    intro x hx y hy z hz eq
    have := df hx; have := df hy; have := df hz
    dsimp [flip] at eq; omega
  have llr {x y z : ℕ} (hx : x∈L) (hy : y∈L) (hz : z∈R) (e : x+z=2*y) : False := by
    obtain ⟨b,hb,eq,_,_⟩ := rp hz
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨bf (mem_sdiff.mp hb).1,
      x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,by omega⟩)
  have lrr {x y z : ℕ} (hx : x∈L) (hy : y∈R) (hz : z∈R) (e : x+z=2*y) : False := by
    obtain ⟨b,hb,eq,_,_⟩ := rp hy
    obtain ⟨c,hc,eq',_,_⟩ := rp hz
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨af (mem_sdiff.mp hx).1,
      c,(mem_sdiff.mp hc).1,b,(mem_sdiff.mp hb).1,by omega⟩)
  have cap : APFree k (L∪R) := by
    intro a d terms
    have low (j : ℕ) (hj : j<k) (h : a+j*d<N) : a+j*d∈L := by
      rcases mem_union.mp (terms j hj) with l|r
      · exact l
      · obtain ⟨_,_,_,hi,_⟩ := rp r; omega
    have high (j : ℕ) (hj : j<k) (h : N≤a+j*d) : a+j*d∈R := by
      rcases mem_union.mp (terms j hj) with l|r
      · have := lf l; omega
      · exact r
    by_cases ha : N≤a
    · exact rc a d (fun j hj=>high j hj (by omega))
    have l₀ : a∈L := by simpa using low 0 (by omega) (by simpa using Nat.lt_of_not_ge ha)
    by_cases hm : N≤a+d
    · have h₁ : a+d∈R := by simpa using high 1 (by omega) (by simpa using hm)
      have h₂ := high 2 (by omega) (by omega)
      exact (lrr l₀ h₁ h₂ (by omega)).elim
    have left (j : ℕ) (hj : j<k) : a+j*d∈L := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _|j
        · simpa using l₀
        rcases j with _|j
        · exact low 1 (by omega) (by simpa using Nat.lt_of_not_ge hm)
        rcases mem_union.mp (terms (j+2) hj) with l|r
        · exact l
        · exact (llr (ih j (by omega) (by omega)) (ih (j+1) (by omega) (by omega)) r (by ring)).elim
    exact ac a d (fun j hj=>(mem_sdiff.mp (left j hj)).1)
  have fit : L∪R⊆range (2*N) := by
    intro x hx
    rcases mem_union.mp hx with l|r
    · exact mem_range.mpr (by have := lf l; omega)
    · obtain ⟨_,_,_,_,lt⟩ := rp r; exact mem_range.mpr lt
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x l r
    obtain ⟨_,_,_,hi,_⟩ := rp r
    have := lf l; omega
  have size : R.card=D.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := df hx; have := df hy; dsimp [flip] at eq; omega
  have result := le_r fit cap
  rw [card_union_of_disjoint dis,size] at result
  have leftSize := card_sdiff_add_card_inter A (shadow N B)
  have rightSize := card_sdiff_add_card_inter B (shadow N A)
  dsimp only [L,D] at result
  omega

/-- The diagonal expectation of a finite real matrix is nonnegative for
every distribution when its symmetric part is entrywise nonnegative. -/
private theorem diagonal {ι : Type*} [Fintype ι] (M : ι→ι→ℝ)
    (symm : ∀i j,0≤M i j+M j i) {p : ι→ℝ} (pos : ∀i,0≤p i) :
    0≤∑i,p i*(∑j,p j*M i j) := by
  have eq : (∑i,p i*(∑j,p j*M i j))+(∑i,p i*(∑j,p j*M i j))
      = ∑i,∑j,p i*p j*(M i j+M j i) := by
    simp_rw [mul_sum]
    nth_rw 2 [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have nn : 0≤∑i,∑j,p i*p j*(M i j+M j i) :=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (pos i) (pos j)) (symm i j)))
  linarith

/-- A single column distribution pays every row a nonnegative mean. -/
theorem distribution {ι : Type*} [Fintype ι] [Nonempty ι] (M : ι→ι→ℝ)
    (symm : ∀i j,0≤M i j+M j i) :
    ∃p : ι→ℝ,(∀i,0≤p i) ∧ ∑i,p i=1 ∧ ∀i,0≤∑j,p j*M i j := by
  classical
  let f (p : ι→ℝ) (i : ι) := ∑j,p j*M i j
  let S := stdSimplex ℝ ι
  have dn : S.Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  have cont : Continuous f := by dsimp [f]; fun_prop
  have cv : Convex ℝ (f '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb sum
    refine ⟨a•x+b•y,convex_stdSimplex ℝ ι hx hy ha hb sum,?_⟩
    funext i
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  by_contra! fail
  have miss (v) (hv : v∈f '' S) : ∃i,v i<0 := by
    obtain ⟨p,hp,rfl⟩ := hv
    exact fail p hp.1 hp.2
  obtain ⟨w,pos,one,neg⟩ := Erdos142Deformation.separate (f '' S) (dn.image f)
    ((isCompact_stdSimplex ℝ ι).image cont) cv miss
  have self := neg (f w) ⟨w,⟨pos,one⟩,rfl⟩
  exact (diagonal M symm pos).not_gt self

/-- For every finite nonempty family of caps, one law supported on that
same family witnesses the reflected obstruction at every member. -/
theorem uniform_shadow {ι : Type*} [Fintype ι] [Nonempty ι] {k N : ℕ} (hk : 3≤k)
    (A : ι→Finset ℕ) (fit : ∀i,A i⊆range N) (cap : ∀i,APFree k (A i)) :
    ∃p : ι→ℝ,(∀i,0≤p i) ∧ ∑i,p i=1 ∧ ∀i,
      (A i).card-(r k (2*N):ℝ)/2 ≤ ∑j,p j*((A j∩shadow N (A i)).card:ℝ) := by
  let M (i j : ι) : ℝ := ((A j∩shadow N (A i)).card:ℝ)-(A i).card+(r k (2*N):ℝ)/2
  have symm (i j : ι) : 0≤M i j+M j i := by
    have e := glue hk (fit i) (fit j) (cap i) (cap j)
    have er : ((A i).card:ℝ)+(A j).card ≤ (r k (2*N):ℝ)+(A j∩shadow N (A i)).card+
        (A i∩shadow N (A j)).card := by exact_mod_cast e
    dsimp [M]; linarith
  obtain ⟨p,pos,one,works⟩ := distribution M symm
  refine ⟨p,pos,one,fun i=>?_⟩
  have b := works i
  simp only [M,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,one,one_mul] at b
  linarith


open Erdos142Erasure (shift shift_free incidences)

/-- A translation may be placed on either member of an oriented incidence,
since translating the pair translates its completed endpoint by the same amount. -/
private theorem move_shift {N t : ℕ} (A B : Finset ℕ) (fit : shift B t⊆range N) :
    (B∩shadow N (shift A t)).card = (shift B t∩shadow N A).card := by
  classical
  have eq : shift (B∩shadow N (shift A t)) t = shift B t∩shadow N A := by
    ext u
    constructor
    · intro hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      obtain ⟨bb,s⟩ := mem_inter.mp hb
      have hit := mem_image_of_mem (·+t) bb
      obtain ⟨_,x,hx,y,hy,e⟩ := mem_filter.mp s
      obtain ⟨x₀,h₀,rfl⟩ := mem_image.mp hx
      obtain ⟨y₀,h₁,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨hit,mem_filter.mpr ⟨fit hit,x₀,h₀,y₀,h₁,by omega⟩⟩
    · intro hu
      obtain ⟨ub,us⟩ := mem_inter.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ub
      obtain ⟨bound,x,hx,y,hy,e⟩ := mem_filter.mp us
      have lt := mem_range.mp bound
      apply mem_image.mpr
      refine ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_range.mpr (by omega),x+t,
        mem_image_of_mem (·+t) hx,y+t,mem_image_of_mem (·+t) hy,by omega⟩⟩,rfl⟩
  rw [←eq]
  exact (card_image_of_injective _ (add_left_injective t)).symm

private theorem shift_fits {N M t : ℕ} {A : Finset ℕ} (fit : A⊆range N) (room : N+t≤M) :
    shift A t⊆range M := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (by have := mem_range.mp (fit hb); omega)

/-- Translating just one cap gives a symmetric inequality for translated
tests against *unshifted* sources. -/
theorem translated {k N M t : ℕ} (hk : 3≤k) (room : N+t≤M) {A B : Finset ℕ}
    (af : A⊆range N) (bf : B⊆range N) (ac : APFree k A) (bc : APFree k B) :
    A.card+B.card≤r k (2*M)+(shift B t∩shadow M A).card+(shift A t∩shadow M B).card := by
  have e := glue hk (shift_fits af room) (bf.trans (range_mono (show N≤M by omega))) (shift_free (by omega) ac t) bc
  rw [move_shift A B (shift_fits bf room)] at e
  simpa only [shift,card_image_of_injective _ (add_left_injective t)] using e

/-- Incidence with a test cap averaged over a window of offsets, before normalization. -/
def load (B : Finset ℕ) (h : ℕ) (S : Finset ℕ) : ℝ :=
  ∑t∈range h, ((shift B t∩S).card:ℝ)

/-- Any family of unshifted source caps has one common distribution of
window-averaged test caps. Its mass on every set S is bounded by
|S| times the maximum number of cap sites in a window of the given width. -/
theorem smooth {ι : Type*} [Fintype ι] [Nonempty ι] {k N M h : ℕ} (hk : 3≤k)
    (room : N+h≤M+1) (A : ι→Finset ℕ) (fit : ∀i,A i⊆range N) (cap : ∀i,APFree k (A i)) :
    ∃p : ι→ℝ,(∀i,0≤p i) ∧ ∑i,p i=1 ∧
      (∀i,(h:ℝ)*((A i).card-(r k (2*M):ℝ)/2) ≤ ∑j,p j*load (A j) h (shadow M (A i))) ∧
      ∀S : Finset ℕ,(∑j,p j*load (A j) h S) ≤ (S.card:ℝ)*r k h := by
  let Mx (i j : ι) : ℝ := load (A j) h (shadow M (A i))-(h:ℝ)*((A i).card-(r k (2*M):ℝ)/2)
  have symm (i j : ι) : 0≤Mx i j+Mx j i := by
    have each (t : ℕ) (ht : t∈range h) :
        ((A i).card:ℝ)+(A j).card-(r k (2*M):ℝ)≤
          ((shift (A j) t∩shadow M (A i)).card:ℝ)+(shift (A i) t∩shadow M (A j)).card := by
      have room' : N+t≤M := by have := mem_range.mp ht; omega
      have cmp := translated hk room' (fit i) (fit j) (cap i) (cap j)
      have er : ((A i).card:ℝ)+(A j).card≤(r k (2*M):ℝ)+
          (shift (A j) t∩shadow M (A i)).card+(shift (A i) t∩shadow M (A j)).card := by exact_mod_cast cmp
      linarith
    have cmp := sum_le_sum each
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at cmp
    dsimp only [Mx,load]
    linarith
  obtain ⟨p,pos,one,works⟩ := distribution Mx symm
  refine ⟨p,pos,one,?_,?_⟩
  · intro i
    have cmp := works i
    simp only [Mx,mul_sub,sum_sub_distrib,←sum_mul,one,one_mul] at cmp
    linarith
  · intro S
    have each (j : ι) : load (A j) h S≤(S.card:ℝ)*r k h := by
      unfold load
      exact_mod_cast (incidences (by omega : 0<k) (cap j) S (h:=h))
    calc
      _ ≤ ∑j,p j*((S.card:ℝ)*r k h) := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (each j) (pos j))
      _ = _ := by rw [←sum_mul,one,one_mul]


/-- Ordered source pair and the source site used by the translated test. -/
structure Witness where
  first : ℕ
  middle : ℕ
  test : ℕ
deriving DecidableEq

def Witness.sites (w : Witness) : Finset ℕ := {w.first,w.middle,w.test}

def Witness.hits (w : Witness) (M t : ℕ) : Prop :=
  w.first+2*M=2*w.middle+w.test+t+1

private theorem members (w : Witness) {A : Finset ℕ} :
    w.sites⊆A ↔ w.first∈A ∧ w.middle∈A ∧ w.test∈A := by
  simp [Witness.sites,Finset.insert_subset_iff,Finset.singleton_subset_iff]

/-- At each admissible offset, the obstruction has a matching in the
original sites. No site of the source cap is used by two different witnesses. -/
theorem matching {k N M t : ℕ} (hk : 3≤k) (room : N+t≤M) (A : Finset ℕ)
    (af : A⊆range N) (ac : APFree k A) :
    ∃W : Finset Witness,(∀w∈W,w.sites⊆A ∧ w.hits M t) ∧
      (∀u∈W,∀v∈W,u≠v → Disjoint u.sites v.sites) ∧ 2*A.card≤r k (2*M)+6*W.card := by
  classical
  by_cases found : ∃u : Witness,u.sites⊆A ∧ u.hits M t
  · obtain ⟨u,us,uh⟩ := found
    let B := A\u.sites
    have uf : u.first∈u.sites := by simp [Witness.sites]
    have less : B.card<A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,by
      intro eq
      have h : u.first∈B := eq.symm ▸ us uf
      exact (mem_sdiff.mp h).2 uf⟩)
    obtain ⟨W,ok,dis,large⟩ := matching hk room B (sdiff_subset.trans af)
      (fun a d h=>ac a d (fun j hj=>(mem_sdiff.mp (h j hj)).1))
    have sep {v : Witness} (hv : v∈W) : Disjoint u.sites v.sites := by
      apply Finset.disjoint_left.mpr
      exact fun x hx h=> (mem_sdiff.mp ((ok v hv).1 h)).2 hx
    have fresh : u∉W := fun h=>Finset.disjoint_left.mp (sep h) uf uf
    refine ⟨insert u W,?_,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact ⟨us,uh⟩
      · exact ⟨(ok v h).1.trans sdiff_subset,(ok v h).2⟩
    · intro v hv w hw ne
      rcases mem_insert.mp hv with rfl|vh <;> rcases mem_insert.mp hw with rfl|wh
      · exact (ne rfl).elim
      · exact sep wh
      · exact (sep vh).symm
      · exact dis v vh w wh ne
    · have sz : u.sites.card≤3 := by
        exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
          (by simp : ({u.test}:Finset ℕ).card+1≤2)))
      have eq := card_sdiff_add_card_eq_card us
      rw [card_insert_of_notMem fresh]
      change 2*(A\u.sites).card≤_ at large
      omega
  · refine ⟨∅,by simp,by simp,?_⟩
    have empty : shift A t∩shadow M A=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨bb,s⟩ := mem_inter.mp hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp bb
      obtain ⟨_,x,hx,y,hy,e⟩ := mem_filter.mp s
      exact found ⟨⟨x,y,c⟩,(members _).mpr ⟨hx,hy,hc⟩,by dsimp [Witness.hits]; omega⟩
    simpa [empty,two_mul] using translated hk room af af ac ac
termination_by A.card

/-- As the offset varies, the reflected exterior endpoint is a translate
of the matched test site. Its total multiplicity is at most the local
extremum, even though the individual matchings may be chosen independently. -/
theorem matched_window {k N M h : ℕ} (hk : 3≤k) (room : N+h≤M+1) (A : Finset ℕ)
    (af : A⊆range N) (ac : APFree k A) :
    ∃W : ℕ→Finset Witness,
      (∀t<h,(∀w∈W t,w.sites⊆A ∧ w.hits M t) ∧
        (∀u∈W t,∀v∈W t,u≠v → Disjoint u.sites v.sites) ∧
         2*A.card≤r k (2*M)+6*(W t).card) ∧
      ∀b : ℕ,(∑t∈range h,((W t).filter (fun w=>w.test+t=b)).card)≤r k h := by
  classical
  have get (t : ℕ) : ∃W : Finset Witness,t<h →
      (∀w∈W,w.sites⊆A ∧ w.hits M t) ∧
      (∀u∈W,∀v∈W,u≠v → Disjoint u.sites v.sites) ∧ 2*A.card≤r k (2*M)+6*W.card := by
    by_cases ht : t<h
    · obtain ⟨W,works⟩ := matching hk (by omega : N+t≤M) A af ac
      exact ⟨W,fun _=>works⟩
    · exact ⟨∅,fun lt=>(ht lt).elim⟩
  choose W spec using get
  refine ⟨W,spec,?_⟩
  intro b
  have each (t : ℕ) (ht : t∈range h) :
      ((W t).filter (fun w=>w.test+t=b)).card≤(shift A t∩{b}).card := by
    let S := (W t).filter (fun w=>w.test+t=b)
    have data := spec t (mem_range.mp ht)
    have inj : Set.InjOn (fun w : Witness=>w.test+t) (↑S) := by
      intro u hu v hv eq
      by_contra ne
      have dis := data.2.1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 ne
      have equal : u.test=v.test := Nat.add_right_cancel eq
      have a : u.test∈u.sites := by simp [Witness.sites]
      have z : u.test∈v.sites := by simp [Witness.sites,equal]
      exact Finset.disjoint_left.mp dis a z
    have fit : S.image (fun w=>w.test+t)⊆shift A t∩{b} := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      obtain ⟨inW,eq⟩ := mem_filter.mp hw
      have test := ((members _).mp (data.1 w inW).1).2.2
      exact mem_inter.mpr ⟨mem_image_of_mem (·+t) test,mem_singleton.mpr eq⟩
    exact (card_image_of_injOn inj).symm.le.trans (card_le_card fit)
  exact (sum_le_sum each).trans (by simpa using (incidences (by omega : 0<k) ac {b} (h:=h)))


/-- When the relative shift ranges over h consecutive values, a fixed
positive difference also receives at most r_k(ceil(h/2)) matched witnesses.
The allowable middle sites themselves lie in a half-width interval. -/
theorem difference_window {k N h : ℕ} (hk : 3≤k) (A : Finset ℕ)
    (af : A⊆range N) (ac : APFree k A) :
    let M := N+h
    ∃W : ℕ→Finset Witness,
      (∀t<h,(∀w∈W t,w.sites⊆A ∧ w.hits M t ∧ h<w.test-w.first) ∧
        (∀u∈W t,∀v∈W t,u≠v → Disjoint u.sites v.sites) ∧
         2*A.card≤r k (2*M)+6*(W t).card) ∧
      (∀b : ℕ,(∑t∈range h,((W t).filter (fun w=>w.test+t=b)).card)≤r k h) ∧
      ∀d : ℕ,(∑t∈range h,((W t).filter (fun w=>w.test-w.first=d)).card)≤r k ((h+1)/2) := by
  classical
  let M := N+h
  obtain ⟨W,spec,test⟩ := matched_window hk (M:=M) (h:=h) (by dsimp [M]; omega) A af ac
  have info {t : ℕ} (ht : t<h) {w : Witness} (hw : w∈W t) :
      w.middle∈A ∧ h<w.test-w.first ∧ 2*w.middle+(w.test-w.first)+t+1=2*M := by
    obtain ⟨mem,eq⟩ := (spec t ht).1 w hw
    have mid := ((members _).mp mem).2.1
    have := mem_range.mp (af mid)
    dsimp [Witness.hits,M] at eq ⊢
    exact ⟨mid,by omega,by omega⟩
  refine ⟨W,fun t ht=>⟨fun w hw=>⟨((spec t ht).1 w hw).1,((spec t ht).1 w hw).2,
    (info ht hw).2.1⟩,(spec t ht).2⟩,test,?_⟩
  intro d
  let start := (2*M-d-h+1)/2
  let J := (h+1)/2
  let X := (range J).filter (fun z=>start+z∈A)
  have free : APFree k X := by
    intro a e all
    apply ac (start+a) e
    exact fun j hj=>by simpa only [Nat.add_assoc] using (mem_filter.mp (all j hj)).2
  let V (t : ℕ) := (W t).filter (fun w=>w.test-w.first=d)
  have bounds {t : ℕ} (ht : t<h) {w : Witness} (hw : w∈V t) :
      w.middle∈A ∧ start≤w.middle ∧ w.middle<start+J ∧ 2*w.middle+d+t+1=2*M := by
    obtain ⟨old,delta⟩ := mem_filter.mp hw
    obtain ⟨am,_,eq⟩ := info ht old
    rw [delta] at eq
    refine ⟨am,?_,?_,eq⟩ <;> dsimp [start,J] <;> omega
  have inj : Set.InjOn (fun v : (Σ _ : ℕ,Witness)=>v.2.middle-start) (↑((range h).sigma V) : Set (Σ _ : ℕ,Witness)) := by
    intro u hu v hv eq
    obtain ⟨ht,uw⟩ := mem_sigma.mp hu
    obtain ⟨hs,vw⟩ := mem_sigma.mp hv
    obtain ⟨_,ulo,_,ue⟩ := bounds (mem_range.mp ht) uw
    obtain ⟨_,vlo,_,ve⟩ := bounds (mem_range.mp hs) vw
    have mid : u.2.middle=v.2.middle := by dsimp at eq; omega
    have ts : u.1=v.1 := by omega
    rcases u with ⟨t,u⟩; rcases v with ⟨s,v⟩
    dsimp at ts mid
    subst s
    have same : u=v := by
      by_contra ne
      have dis := (spec t (mem_range.mp ht)).2.1 u (mem_filter.mp uw).1 v (mem_filter.mp vw).1 ne
      exact Finset.disjoint_left.mp dis (show u.middle∈u.sites by simp [Witness.sites])
        (show u.middle∈v.sites by simp [Witness.sites,mid])
    exact same ▸ rfl
  have fit : ((range h).sigma V).image (fun v=>v.2.middle-start)⊆X := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hw⟩ := mem_sigma.mp hv
    obtain ⟨am,lo,lt,_⟩ := bounds (mem_range.mp hi) hw
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le lo]⟩
  have size := (card_le_card fit).trans (le_r (filter_subset _ _) free)
  rwa [card_image_of_injOn inj,card_sigma] at size

end Erdos142ReflectedGluing
