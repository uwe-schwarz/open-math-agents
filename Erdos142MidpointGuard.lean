import Erdos142WindowCopies

/-! When unit defects are absent, two translates can interact only through
a midpoint of one color and two endpoints of the other color. -/
noncomputable section
namespace Erdos142MidpointGuard
open Finset Erdos142General Erdos142WindowCopies
open scoped Classical

def Signed (positive : Bool) (q x y z : ℕ) : Prop :=
  if positive then x+z=2*y+2*q else x+z+2*q=2*y

/-- The two sets may use an arbitrary subset of the allowed sites on each
side. The only obstructions are the two directed double-defect tests. -/
theorem join {k N q : ℕ} (hk : 3≤k) (A B C : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (unit : Excludes q A) (bs : B⊆A) (cs : C⊆A)
    (pos : ∀x∈B,∀y∈C,∀z∈B,¬Signed true q x y z)
    (neg : ∀x∈C,∀y∈B,∀z∈C,¬Signed false q x y z) :
    B.card+C.card≤r k (N+q) := by
  let Y := B∪C.image (·+q)
  have dis : Disjoint B (C.image (·+q)) := by
    apply disjoint_left.mpr
    intro y hy hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    have no := (unit x (cs hx) x (cs hx) (x+q) (bs hy)).1
    omega
  have fits : Y⊆range (N+q) := by
    intro y hy
    rcases mem_union.mp hy with l|h
    · exact mem_range.mpr ((mem_range.mp (fit (bs l))).trans_le (by omega))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp (fit (cs hx))) q)
  let src (t : ℕ) := if t∈B then t else t-q
  have color (t) (ht : t∈Y) : (src t∈B ∧ t=src t) ∨ (src t∈C ∧ t=src t+q) := by
    by_cases l : t∈B
    · exact Or.inl (by simp [src,l])
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left l)
      exact Or.inr (by simpa [src,l] using hx)
  have free : APFree k Y := by
    intro a d hits
    let u (i : ℕ) := src (a+i*d)
    have col (i) (hi:i<k) : (u i∈B ∧ a+i*d=u i) ∨ (u i∈C ∧ a+i*d=u i+q) :=
      color _ (hits i hi)
    have sites (i) (hi:i<k) : u i∈A := (col i hi).elim (fun h=>bs h.1) (fun h=>cs h.1)
    have mid (i) (hi:i+2<k) : u i+u (i+2)=2*u (i+1) := by
      have no := unit _ (sites i (by omega)) _ (sites (i+1) (by omega)) _ (sites (i+2) hi)
      have line : (a+i*d)+(a+(i+2)*d)=2*(a+(i+1)*d) := by ring
      rcases col i (by omega) with ⟨x,e⟩|⟨x,e⟩ <;>
        rcases col (i+1) (by omega) with ⟨y,f⟩|⟨y,f⟩ <;>
        rcases col (i+2) hi with ⟨z,g⟩|⟨z,g⟩ <;>
        rw [e,f,g] at line
      all_goals first
        | omega
        | have ban := pos _ x _ y _ z; simp [Signed] at ban; omega
        | have ban := neg _ x _ y _ z; simp [Signed] at ban; omega
    have first := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap u sites mid
    have next := mid 0 (by omega)
    change u 0+u 2=2*u 1 at next
    rcases col 0 (by omega) with ⟨_,a₀⟩|⟨_,a₀⟩ <;>
      rcases col 1 (by omega) with ⟨_,a₁⟩|⟨_,a₁⟩ <;>
      rcases col 2 (by omega) with ⟨_,a₂⟩|⟨_,a₂⟩ <;> omega
  have size := le_r fits free
  simpa only [Y,card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ e=>Nat.add_right_cancel e)] using size

/-- Sites with no midpoint representation of the prescribed sign. -/
def missing (A : Finset ℕ) (p : Bool) (q : ℕ) :=
  A.filter (fun y=>∀x∈A,∀z∈A,¬Signed p q x y z)

/-- Graph of pairs in S that have a midpoint of the indicated sign in A. -/
def neighbors (A S : Finset ℕ) (p : Bool) (q x : ℕ) :=
  S.filter (fun z=>∃y∈A,Signed p q x y z)

/-- An independent subset of the graph on missing centers can be added to
the entire opposite color. -/
theorem augment {k N q : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (unit : Excludes q A) (p : Bool) (U : Finset ℕ)
    (sub : U⊆missing A p q)
    (ind : ∀x∈U,∀z∈U,∀y∈A,¬Signed (!p) q x y z) :
    A.card+U.card≤r k (N+q) := by
  have us : U⊆A := sub.trans (filter_subset _ _)
  cases p
  · rw [Nat.add_comm]
    exact join hk A U A fit cap unit us Subset.rfl
      (fun x hx y hy z hz=>ind x hx z hz y hy)
      (fun x hx y hy z hz=>(mem_filter.mp (sub hy)).2 x hx z hz)
  · exact join hk A A U fit cap unit Subset.rfl us
      (fun x hx y hy z hz=>(mem_filter.mp (sub hy)).2 x hx z hz)
      (fun x hx y hy z hz=>ind x hx z hz y hy)

/-- Bound the number of vertices of a finite graph from its independence
number and the sum of its degrees. -/
theorem degree_bound_of_independent (S : Finset ℕ) (G : ℕ→Finset ℕ) (m d : ℕ)
    (loops : ∀x∈S,x∉G x) (symm : ∀{x z},x∈S→z∈G x→x∈G z)
    (quota : ∀U⊆S,(∀x∈U,∀z∈U,z∉G x)→U.card≤m) :
    (d+1)*S.card≤(d+1)^2*m+∑x∈S,(G x).card := by
  let Low := S.filter (fun x=>(G x).card≤d)
  let independent (U : Finset ℕ) := ∀x∈U,∀z∈U,z∉G x
  let family := Low.powerset.filter independent
  obtain ⟨U,hu,best⟩ := family.exists_max_image Finset.card
    (show family.Nonempty from ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [independent]⟩⟩)
  have ul := mem_powerset.mp (mem_filter.mp hu).1
  have clean := (mem_filter.mp hu).2
  have us : U⊆S := ul.trans (filter_subset _ _)
  have cover : Low⊆U.biUnion (fun u=>insert u (G u)) := by
    intro x hx
    by_contra out
    have clear (u) (h:u∈U) : x∉insert u (G u) := fun hit=>out (mem_biUnion.mpr ⟨u,h,hit⟩)
    have xs := (mem_filter.mp hx).1
    have notU : x∉U := fun h=>clear x h (mem_insert_self ..)
    have add : insert x U∈family := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx ul),?_⟩
      intro y hy z hz
      rcases mem_insert.mp hy with rfl|yy <;> rcases mem_insert.mp hz with rfl|zz
      · exact loops _ xs
      · exact fun e=>clear _ zz (mem_insert_of_mem (symm xs e))
      · exact fun e=>clear _ yy (mem_insert_of_mem e)
      · exact clean _ yy _ zz
    have large := best _ add
    rw [card_insert_of_notMem notU] at large
    omega
  have lowSize : Low.card≤(d+1)*U.card := by
    apply (card_le_card cover).trans (card_biUnion_le.trans ?_)
    have b := sum_le_sum (s:=U) (fun x hx=>
      show (insert x (G x)).card≤d+1 from
        (card_insert_le ..).trans (Nat.add_le_add_right (mem_filter.mp (ul hx)).2 1))
    rw [sum_const,nsmul_eq_mul] at b
    exact b.trans_eq (Nat.mul_comm _ _)
  have upper : (d+1)*(S\Low).card≤∑x∈S,(G x).card := by
    have bound := sum_le_sum (s:=S\Low) (fun x hx=>
      show d+1≤(G x).card by
        obtain ⟨h,no⟩ := mem_sdiff.mp hx
        by_contra! lt
        exact no (mem_filter.mpr ⟨h,by omega⟩))
    rw [sum_const,nsmul_eq_mul,Nat.mul_comm] at bound
    exact bound.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega))
  have split := card_sdiff_add_card_eq_card (show Low⊆S from filter_subset _ _)
  have total := Nat.add_le_add upper (Nat.mul_le_mul_left (d+1) lowSize)
  have after := Nat.mul_le_mul_left ((d+1)^2) (quota U us clean)
  rw [←Nat.mul_add,split] at total
  calc
    _ ≤ _ := total
    _ = (d+1)^2*U.card+(∑x∈S,(G x).card) := by ring
    _ ≤ _ := Nat.add_le_add_right after _

/-- The number of missing midpoint representations is controlled by the
additive deficit and the number of opposite-sign endpoint pairs. -/
theorem degree_bound {k N q : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (unit : Excludes q A) (p : Bool) (d : ℕ) :
    let S := missing A p q
    (d+1)*S.card≤(d+1)^2*(r k (N+q)-A.card)+∑x∈S,(neighbors A S (!p) q x).card := by
  let S := missing A p q
  let G (x : ℕ) := neighbors A S (!p) q x
  have sa : S⊆A := filter_subset _ _
  have loops (x) (hx:x∈S) : x∉G x := by
    intro e
    obtain ⟨y,hy,h⟩ := (mem_filter.mp e).2
    have ban := unit _ (sa hx) _ (sa hx) _ hy
    cases p <;> simp [Signed] at h <;> omega
  have symm {x z} (hx:x∈S) (e:z∈G x) : x∈G z := by
    obtain ⟨y,hy,h⟩ := (mem_filter.mp e).2
    exact mem_filter.mpr ⟨hx,y,hy,by simpa only [Signed,Nat.add_comm z x] using h⟩
  apply degree_bound_of_independent S G _ d loops symm
  intro U us clean
  have grant := augment hk A fit cap unit p U us (by
    intro x hx z hz y hy e
    exact clean x hx z hz (mem_filter.mpr ⟨us hz,y,hy,e⟩))
  omega

/-- All centers in the source of signed representations by two sites of U. -/
def centers (A U : Finset ℕ) (p : Bool) (q : ℕ) :=
  A.filter (fun y=>∃x∈U,∃z∈U,Signed p q x y z)

/-- Every subset of the sites missing one sign expands into its
opposite-sign midpoint images, up to the full additive deficit. -/
theorem expansion {k N q : ℕ} (hk : 3≤k) (A U : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (unit : Excludes q A) (p : Bool) (sub : U⊆missing A p q) :
    A.card+U.card≤r k (N+q)+(centers A U (!p) q).card := by
  let C := centers A U (!p) q
  let V := A\C
  have us : U⊆A := sub.trans (filter_subset _ _)
  have vs : V⊆A := sdiff_subset
  have none (x) (hx:x∈U) (z) (hz:z∈U) (y) (hy:y∈V) :
      ¬Signed (!p) q x y z := fun e=>(mem_sdiff.mp hy).2
        (mem_filter.mpr ⟨vs hy,x,hx,z,hz,e⟩)
  have old (x) (hx:x∈V) (z) (hz:z∈V) (y) (hy:y∈U) :
      ¬Signed p q x y z := (mem_filter.mp (sub hy)).2 x (vs hx) z (vs hz)
  have together : U.card+V.card≤r k (N+q) := by
    cases p
    · exact join hk A U V fit cap unit us vs
        (fun x hx y hy z hz=>none x hx z hz y hy)
        (fun x hx y hy z hz=>old x hx z hz y hy)
    · rw [Nat.add_comm]
      exact join hk A V U fit cap unit vs us
        (fun x hx y hy z hz=>old x hx z hz y hy)
        (fun x hx y hy z hz=>none x hx z hz y hy)
  have size := card_sdiff_add_card_eq_card (show C⊆A from filter_subset _ _)
  change V.card+C.card=A.card at size
  change A.card+U.card≤r k (N+q)+C.card
  omega

/-- Three-site supports of opposite-sign triples with both endpoints in the
same specified color class of missing centers. -/
def coloredTriples {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (p : Bool) (q : ℕ) (color : ℕ→ι) :=
  A.powerset.filter (fun T=>∃x∈missing A p q,∃z∈missing A p q,∃y∈A,
    color x=color z ∧ Signed (!p) q x y z ∧ T={x,y,z})

/-- A positive supply of missing centers forces disjoint opposite-sign
triples after every finite coloring of the endpoints. All three sites
are removed when a support is charged. -/
theorem colored {ι : Type*} [Fintype ι] [DecidableEq ι] {k N q : ℕ} (hk : 3≤k)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (unit : Excludes q A)
    (p : Bool) (color : ℕ→ι) :
    ∃M⊆coloredTriples A p q color, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      (missing A p q).card≤Fintype.card ι*(r k (N+q)-A.card)+3*(Fintype.card ι+1)*M.card := by
  let S := missing A p q
  let F := coloredTriples A p q color
  have sa : S⊆A := filter_subset _ _
  have sizes (T) (h:T∈F) : T.Nonempty ∧ T.card≤3 := by
    obtain ⟨x,_,z,_,y,_,_,_,rfl⟩ := (mem_filter.mp h).2
    have b := card_insert_le x ({y,z}:Finset ℕ)
    have c := card_insert_le y ({z}:Finset ℕ)
    rw [card_singleton] at c
    exact ⟨⟨x,mem_insert_self ..⟩,by omega⟩
  obtain ⟨M,sub,dis,meet,cost⟩ := Erdos142DefectPatterns.maximal F 3 sizes
  let D := M.biUnion id
  let B := A\D
  let V := S\D
  have bs : B⊆A := sdiff_subset
  have bb : APFree k B := fun a d h=>cap a d (fun i hi=>bs (h i hi))
  have bu : Excludes q B := fun x hx y hy z hz=>unit x (bs hx) y (bs hy) z (bs hz)
  have miss (x) (hx:x∈V) : x∈missing B p q := by
    obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨sa xs,xd⟩,?_⟩
    exact fun u hu v hv=>(mem_filter.mp xs).2 u (bs hu) v (bs hv)
  have fiber (j : ι) : (V.filter (fun x=>color x=j)).card≤r k (N+q)-B.card := by
    have ok := augment hk B (bs.trans fit) bb bu p (V.filter (fun x=>color x=j))
      (fun x h=>miss x (mem_filter.mp h).1) (by
        intro x hx z hz y hy e
        obtain ⟨xv,xc⟩ := mem_filter.mp hx
        obtain ⟨zv,zc⟩ := mem_filter.mp hz
        have members : ({x,y,z}:Finset ℕ)⊆B := insert_subset (mem_filter.mp (miss x xv)).1
          (insert_subset hy (singleton_subset_iff.mpr (mem_filter.mp (miss z zv)).1))
        have tt : ({x,y,z}:Finset ℕ)∈F := mem_filter.mpr ⟨mem_powerset.mpr (members.trans bs),
          x,(mem_sdiff.mp xv).1,z,(mem_sdiff.mp zv).1,y,bs hy,xc.trans zc.symm,e,rfl⟩
        obtain ⟨t,ht,hd⟩ := meet _ tt
        exact (mem_sdiff.mp (members ht)).2 hd)
    omega
  have split := card_eq_sum_card_fiberwise (s:=V) (t:=univ) (f:=color) (fun x _=>mem_univ _)
  have remain := sum_le_sum (s:=univ) (fun j _ => fiber j)
  rw [sum_const,card_univ,nsmul_eq_mul,←split] at remain
  have lost (X : Finset ℕ) : X.card≤(X\D).card+D.card := by
    have e := card_sdiff_add_card_inter X D
    have f := card_le_card (inter_subset_right (s₁:=X) (s₂:=D))
    omega
  have bcost := lost A
  have scost := lost S
  change A.card≤B.card+D.card at bcost
  change S.card≤V.card+D.card at scost
  change D.card≤3*M.card at cost
  have base := (le_r fit cap).trans (r_mono k (show N≤N+q by omega))
  have bd : r k (N+q)-B.card≤r k (N+q)-A.card+D.card := by omega
  have pay := Nat.mul_le_mul_left (Fintype.card ι) bd
  have mulCost := Nat.mul_le_mul_left (Fintype.card ι) cost
  refine ⟨M,sub,dis,?_⟩
  change S.card≤_
  calc
    S.card ≤ Fintype.card ι*(r k (N+q)-A.card+D.card)+D.card :=
      scost.trans (Nat.add_le_add_right (remain.trans pay) D.card)
    _ ≤ Fintype.card ι*(r k (N+q)-A.card)+Fintype.card ι*(3*M.card)+3*M.card := by
      rw [Nat.mul_add]; omega
    _ = _ := by ring

end Erdos142MidpointGuard
