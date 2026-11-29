import Erdos142DifferenceProfile
import Erdos142BohrUpper

/-! # Retaining source sites across a seam in a longer interval -/

namespace Erdos142SeamDuplicates
open Finset Erdos142General Erdos142Erasure
open scoped Pointwise Classical

/-- Compatible extra copies taken from the source to the right of the cut. -/
def extra (A : Finset ℕ) (N a t : ℕ) : Finset ℕ :=
  A.filter (fun y => a≤y ∧ y+N<2*a+t ∧ 2*y∉
    shift ((A.filter (· < a))+(A.filter (a ≤ ·))) t)

/-- The far cap can be chosen independently of the near cap. Retained
duplicate midpoints require only the specified cross-endpoint exclusions. -/
theorem insert {k N a t : ℕ} (hk : 3≤k) {L M R : Finset ℕ}
    (lf : L⊆range a) (mf : ∀y∈M,a≤y ∧ y<N ∧ y+N<2*a+t)
    (rf : R⊆Ico a N) (near : APFree k (L∪M)) (far : APFree k R)
    (at_ : a≤t) (na : a≤N) (room : N≤a+t)
    (clear : ∀y∈M,2*y∉shift (L+R) t) :
    L.card+R.card+M.card≤r k (N+t) := by
  classical
  let P := L∪M
  let Q := shift R t
  have left {x : ℕ} (hx : x∈P) : x<N ∧ x+N<2*a+t := by
    rcases mem_union.mp hx with l|m
    · have h := mem_range.mp (lf l)
      omega
    · exact (mf _ m).2
  have right {x : ℕ} (hx : x∈Q) : ∃y∈R,x=y+t ∧ a≤y ∧ y<N := by
    obtain ⟨y,yy,eq⟩ := mem_image.mp hx
    exact ⟨y,yy,eq.symm,mem_Ico.mp (rf yy)⟩
  have small {x : ℕ} (hx : x∈P) : x<a+t := by have h := left hx; omega
  have rangeQ : Q⊆Ico (a+t) (N+t) := by
    intro x hx
    obtain ⟨y,yr,rfl,lo,hi⟩ := right hx
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have mixed : ∀x∈P,∀z∈Q,∀y∈P∪Q,x+z=2*y → False := by
    intro x xp z zq y ys eq
    obtain ⟨w,wr,rfl,wa,wn⟩ := right zq
    rcases mem_union.mp ys with yp|yq
    · have yh := left yp
      rcases mem_union.mp yp with yl|ym
      · have lt := mem_range.mp (lf yl)
        omega
      · apply clear _ ym
        have xlow : x<a := by omega
        have xl : x∈L := (mem_union.mp xp).resolve_right
          (fun h=>xlow.not_ge (mf _ h).1)
        exact mem_image.mpr ⟨x+w,add_mem_add xl wr,by omega⟩
    · obtain ⟨v,_,rfl,va,vn⟩ := right yq
      have := (left xp).2
      omega
  have free := Erdos142DifferenceProfile.signed_window hk near (shift_free (by omega) far t) rangeQ
    (fun _ hx=>Or.inl (small hx)) (Or.inr (Or.inl (fun _ hx=>small hx))) mixed
  have inc : P∪Q⊆range (N+t) := by
    intro x hx
    rcases mem_union.mp hx with p|q
    · exact mem_range.mpr ((left p).1.trans_le (Nat.le_add_right ..))
    · exact mem_range.mpr (mem_Ico.mp (rangeQ q)).2
  have b := le_r inc free
  have dis : Disjoint P Q := disjoint_left.mpr
    (fun _ hp hq => (small hp).not_ge (mem_Ico.mp (rangeQ hq)).1)
  have ldis : Disjoint L M := disjoint_left.mpr (fun _ hl hm =>
    (mem_range.mp (lf hl)).not_ge (mf _ hm).1)
  have qc : Q.card=R.card := card_image_of_injective _ (add_left_injective t)
  rw [card_union_of_disjoint dis,qc] at b
  change (L∪M).card+R.card≤r k (N+t) at b
  rw [card_union_of_disjoint ldis] at b
  omega

/-- Move the entire right part of the input by the chosen displacement while
leaving a second copy of every site satisfying the midpoint exclusion. -/
theorem pack {k N a t : ℕ} (hk : 3≤k) {A : Finset ℕ}
    (fit : A⊆range N) (af : APFree k A) (at_ : a≤t) (na : a≤N) (room : N≤a+t) :
    A.card+(extra A N a t).card ≤ r k (N+t) := by
  let L := A.filter (· < a)
  let R := A.filter (a ≤ ·)
  let M := extra A N a t
  have split : L.card+R.card=A.card := by
    simpa only [L,R,not_lt] using (card_filter_add_card_filter_not (s:=A) (p:=(·<a)))
  rw [←split]
  refine insert (M:=M) hk ?_ ?_ ?_ ?_ ?_ at_ na room ?_
  · exact fun _ h=>mem_range.mpr (mem_filter.mp h).2
  · intro y hy
    have m := mem_filter.mp hy
    exact ⟨m.2.1,mem_range.mp (fit m.1),m.2.2.1⟩
  · exact fun _ h=>mem_Ico.mpr ⟨(mem_filter.mp h).2,mem_range.mp (fit (mem_filter.mp h).1)⟩
  · exact fun x d line=>af x d (fun j hj=>(mem_union.mp (line j hj)).elim
      (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1))
  · exact fun x d line=>af x d (fun j hj=>(mem_filter.mp (line j hj)).1)
  · exact fun _ h=>(mem_filter.mp h).2.2.2

/-- The cap property of the original source protects each repeated base label
as well as the entire first quarter of its right half. -/
theorem half {H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*H)) (af : APFree 3 A) :
    A.card + (A.filter (fun y => H≤y ∧ (2*y<3*H ∨ y-H∈A))).card ≤ r 3 (4*H) := by
  have protect : A.filter (fun y => H≤y ∧ (2*y<3*H ∨ y-H∈A)) ⊆ extra A (2*H) H (2*H) := by
    intro y hy
    obtain ⟨ya,yh,how⟩ := mem_filter.mp hy
    have yn := mem_range.mp (fit ya)
    refine mem_filter.mpr ⟨ya,yh,by omega,?_⟩
    intro bad
    obtain ⟨s,hs,he⟩ := mem_image.mp bad
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hs
    obtain ⟨xa,xh⟩ := mem_filter.mp hx
    obtain ⟨za,zh⟩ := mem_filter.mp hz
    rcases how with low|rep
    · omega
    · have eq := ((Erdos142BohrUpper.apFree_three_iff A).mp af) xa rep za (by omega)
      omega
  have res := (Nat.add_le_add_left (card_le_card protect) A.card).trans
    (pack (a:=H) (t:=2*H) (by decide : 3≤3) fit af (by omega) (by omega) (by omega))
  simpa only [show 2*H+2*H=4*H by ring] using res

/-- A single direction puts the possible far endpoint and the candidate
midpoint into the same old cap as the near endpoint. Distinct translated
source sites rule out the degenerate progression. -/
def Returns (A : Finset ℕ) (H y w : ℕ) (q : ℤ) : Prop :=
  ∃ b∈A, ∃ c∈A, b≠c ∧ (b:ℤ)+q+H=y ∧ (c:ℤ)+2*q=w

/-- Without a restriction on the direction, return tests depend only on
the extrapolated near endpoint. -/
theorem exists_return_iff (A : Finset ℕ) (H y w : ℕ) :
    (∃ q : ℤ, Returns A H y w q) ↔
    ∃ b∈A, ∃ c∈A, b≠c ∧ 2*(b:ℤ)-c=2*((y:ℤ)-H)-w := by
  constructor
  · rintro ⟨q,b,ba,c,ca,bc,be,ce⟩
    exact ⟨b,ba,c,ca,bc,by omega⟩
  · rintro ⟨b,ba,c,ca,bc,eq⟩
    exact ⟨(y:ℤ)-H-b,b,ba,c,ca,bc,by omega,by omega⟩

/-- The direction may be selected separately for each candidate midpoint and
each far endpoint. The union of all covered portions is retained at once. -/
theorem directions {H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*H)) (af : APFree 3 A)
    (T : ℕ→Finset ℤ) :
    A.card + (A.filter (fun y => H≤y ∧ (2*y<3*H ∨
      ∀ w∈A,H≤w → ∃ q∈T y, Returns A H y w q))).card ≤ r 3 (4*H) := by
  classical
  let M := A.filter (fun y => H≤y ∧ (2*y<3*H ∨
      ∀ w∈A,H≤w → ∃ q∈T y, Returns A H y w q))
  have sub : M ⊆ extra A (2*H) H (2*H) := by
    intro y hy
    obtain ⟨ya,yh,how⟩ := mem_filter.mp hy
    have yn := mem_range.mp (fit ya)
    refine mem_filter.mpr ⟨ya,yh,by omega,?_⟩
    intro bad
    obtain ⟨s,hs,he⟩ := mem_image.mp bad
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_add.mp hs
    obtain ⟨xa,xh⟩ := mem_filter.mp hx
    obtain ⟨wa,wh⟩ := mem_filter.mp hw
    rcases how with easy|cover
    · omega
    · obtain ⟨q,_,b,ba,c,ca,bc,be,ce⟩ := cover w wa wh
      have eq := ((Erdos142BohrUpper.apFree_three_iff A).mp af) xa ba ca (by omega)
      omega
  have bound := (Nat.add_le_add_left (card_le_card sub) A.card).trans
    (pack (a:=H) (t:=2*H) (by decide : 3≤3) fit af (by omega) (by omega) (by omega))
  simpa only [show 2*H+2*H=4*H by ring] using bound

/-- A deficit forces a large vertex cover even when the candidates for
duplication are any chosen subfamily. The two endpoint deletions are
charged only once, including a deleted right endpoint that is retained at
the middle position. -/
theorem endpoint_cover {H : ℕ} {A W X Z : Finset ℕ} (fit : A⊆range (2*H))
    (af : APFree 3 A) (sites : W⊆A.filter (H≤·))
    (cover : ∀ y∈W, ∀ x∈A, x<H → ∀ w∈A, H≤w → x+w+2*H=2*y → x∈X ∨ w∈Z) :
    A.card+W.card ≤ r 3 (4*H) + X.card+Z.card := by
  classical
  let S := A.filter (·<H)
  let V := A.filter (H≤·)
  let L := S\X
  let R := V\Z
  have bound := insert (N:=2*H) (a:=H) (t:=2*H) (L:=L) (M:=W) (R:=R) (by decide : 3≤3)
    (fun _ h=>mem_range.mpr (mem_filter.mp (mem_sdiff.mp h).1).2)
    (by
      intro y hy
      obtain ⟨ya,yh⟩ := mem_filter.mp (sites hy)
      have yn := mem_range.mp (fit ya)
      exact ⟨yh,yn,by omega⟩)
    (by
      intro w hw
      obtain ⟨wa,wh⟩ := mem_filter.mp (mem_sdiff.mp hw).1
      exact mem_Ico.mpr ⟨wh,mem_range.mp (fit wa)⟩)
    (fun a d line=>af a d (fun j hj=>(mem_union.mp (line j hj)).elim
      (fun h=>(mem_filter.mp (mem_sdiff.mp h).1).1) (fun h=>(mem_filter.mp (sites h)).1)))
    (fun a d line=>af a d (fun j hj=>(mem_filter.mp (mem_sdiff.mp (line j hj)).1).1))
    (by omega) (by omega) (by omega)
    (by
      intro y hy hh
      obtain ⟨s,ss,eq⟩ := mem_image.mp hh
      obtain ⟨x,xl,w,wr,rfl⟩ := mem_add.mp ss
      obtain ⟨xb,nx⟩ := mem_sdiff.mp xl
      obtain ⟨wb,nw⟩ := mem_sdiff.mp wr
      exact (cover y hy x (mem_filter.mp xb).1 (mem_filter.mp xb).2
        w (mem_filter.mp wb).1 (mem_filter.mp wb).2 eq).elim nx nw)
  rw [show 2*H+2*H=4*H by ring] at bound
  have split : S.card+V.card=A.card := by
    simpa only [S,V,not_lt] using (card_filter_add_card_filter_not (s:=A) (p:=(·<H)))
  have left := card_sdiff_add_card_inter S X
  have right := card_sdiff_add_card_inter V Z
  have l := card_le_card (inter_subset_right (s₁:=S) (s₂:=X))
  have removedRight := card_le_card (inter_subset_right (s₁:=V) (s₂:=Z))
  change (S\X).card+(V\Z).card+W.card≤r 3 (4*H) at bound
  omega

/-- The duplicated distance labels, with every other source site retained. -/
theorem paired {H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*H)) (af : APFree 3 A) :
    A.card + (A.filter (fun y => H≤y ∧ y-H∈A)).card ≤ r 3 (4*H) := by
  apply (Nat.add_le_add_left (card_le_card ?_) _).trans (half fit af)
  exact fun _ h=>mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1,Or.inr (mem_filter.mp h).2.2⟩

/-- For an input in four equal quarters, the two choices of orientation
together charge the central half and one extra site per repeated base label. -/
theorem central_paired {n : ℕ} {A : Finset ℕ} (fit : A⊆range (4*n)) (af : APFree 3 A) :
    2*A.card + (A.filter (fun y=>n≤y ∧ y<3*n)).card +
      (A.filter (fun x=>x<2*n ∧ x+2*n∈A)).card ≤ 2*r 3 (8*n) := by
  classical
  let rev (x : ℕ) := 4*n-1-x
  let B := A.image rev
  have low {x} (hx : x∈A) := mem_range.mp (fit hx)
  have bf : B⊆range (2*(2*n)) := by
    intro y hy
    obtain ⟨x,xa,rfl⟩ := mem_image.mp hy
    have := low xa
    dsimp [rev]
    exact mem_range.mpr (by omega)
  have bc : B.card=A.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have := low hx; have := low hy
    dsimp [rev] at e
    omega
  have freeB : APFree 3 B := by
    apply Erdos142SumsetModel.free_image (by decide) af
    intro x hx y hy z hz eq
    have := low hx; have := low hy; have := low hz
    dsimp [rev] at eq
    omega
  let L := A.filter (fun x=>n≤x ∧ x<2*n)
  let U := A.filter (fun x=>2*n≤x ∧ x<3*n)
  let D := A.filter (fun x=>x<2*n ∧ x+2*n∈A)
  let C := A.filter (fun x=>n≤x ∧ x<3*n)
  let X := D.filter (·<n)
  let Y := D.filter (n≤·)
  let S := A.filter (fun y=>2*n≤y ∧ (2*y<3*(2*n) ∨ y-2*n∈A))
  let T := B.filter (fun y=>2*n≤y ∧ (2*y<3*(2*n) ∨ y-2*n∈B))
  have cntU : U.card+Y.card≤S.card := by
    let P := shift Y (2*n)
    have dis : Disjoint U P := by
      apply disjoint_left.mpr
      intro y yu yp
      obtain ⟨x,xy,rfl⟩ := mem_image.mp yp
      have := (mem_filter.mp xy).2
      have := (mem_filter.mp yu).2.2
      omega
    have inc : U∪P⊆S := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨ya,yl,yr⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨ya,yl,Or.inl (by omega)⟩
      · obtain ⟨x,xh,rfl⟩ := mem_image.mp h
        obtain ⟨xa,_,ya⟩ := mem_filter.mp (mem_filter.mp xh).1
        exact mem_filter.mpr ⟨ya,by omega,Or.inr (by simpa using xa)⟩
    have c := card_le_card inc
    have pc : P.card=Y.card := card_image_of_injective _ (add_left_injective _)
    rwa [card_union_of_disjoint dis,pc] at c
  have cntL : L.card+X.card≤T.card := by
    have dis : Disjoint L X := disjoint_left.mpr (fun y hl hx=>
      (mem_filter.mp hx).2.not_ge (mem_filter.mp hl).2.1)
    have inc : (L∪X).image rev ⊆ T := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp hx with hl|hx
      · obtain ⟨xa,xl,xu⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨mem_image_of_mem _ xa,by dsimp [rev];omega,
          Or.inl (by dsimp [rev];omega)⟩
      · obtain ⟨xa,xlo,xb⟩ := mem_filter.mp (mem_filter.mp hx).1
        exact mem_filter.mpr ⟨mem_image_of_mem _ xa,by dsimp [rev];omega,
          Or.inr (mem_image.mpr ⟨x+2*n,xb,by dsimp [rev];omega⟩)⟩
    have inj : Set.InjOn rev (↑(L∪X)) := by
      have sub : L∪X⊆A := union_subset (filter_subset ..) ((filter_subset ..).trans (filter_subset ..))
      intro x hx y hy e
      have := low (sub hx); have := low (sub hy)
      dsimp [rev] at e
      omega
    have c := card_le_card inc
    rwa [card_image_of_injOn inj,card_union_of_disjoint dis] at c
  have splitD : X.card+Y.card=D.card := by
    simpa only [X,Y,not_lt] using (card_filter_add_card_filter_not (s:=D) (p:=(·<n)))
  have splitC : L.card+U.card=C.card := by
    have e : L∪U=C := by
      ext x
      by_cases xa : x∈A
      · simp only [L,U,C,mem_union,mem_filter,xa,true_and]
        omega
      · simp [L,U,C,xa]
    have d : Disjoint L U := disjoint_left.mpr (fun _ l u=>
      (mem_filter.mp l).2.2.not_ge (mem_filter.mp u).2.1)
    rw [←e,card_union_of_disjoint d]
  have fit' : A⊆range (2*(2*n)) := by simpa only [show 2*(2*n)=4*n by ring] using fit
  have b₁ := half fit' af
  have b₂ := half bf freeB
  change A.card+S.card≤r 3 (4*(2*n)) at b₁
  change B.card+T.card≤r 3 (4*(2*n)) at b₂
  rw [bc] at b₂
  rw [show 4*(2*n)=8*n by ring] at b₁ b₂
  change 2*A.card+C.card+D.card≤2*r 3 (8*n)
  omega

/-- The two interior rows share a single cut. Every coordinate in both
source rows receives a third copy. Two disjoint classes of singleton
coordinates also receive an extra copy, at the same time. -/
theorem four_rows {H C : ℕ} (hC : C≤H) {S T : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (af : APFree 3 (S∪shift T H)) :
    S.card + T.card + (S∩T).card +
      ((T\S).filter (fun y=>2*y<C)).card +
      ((S\T).filter (fun z=>H+C≤2*z)).card ≤ r 3 (4*H) := by
  classical
  let P := T.filter (fun y => y<C ∧ (y∈S ∨ 2*y<C))
  let Q := S.filter (fun z => C≤z ∧ (z∈T ∨ H+C≤2*z))
  let L := S∪shift P H
  let R := shift Q (2*H) ∪ shift T (3*H)
  have sb {x} (hx : x∈S) := mem_range.mp (sfit hx)
  have tb {x} (hx : x∈T) := mem_range.mp (tfit hx)
  have srcS {x} (hx : x∈S) : x∈S∪shift T H := mem_union_left _ hx
  have srcT {x} (hx : x∈T) : x+H∈S∪shift T H :=
    mem_union_right _ (mem_image_of_mem _ hx)
  have cap := (Erdos142BohrUpper.apFree_three_iff _).mp af
  have lp {x} (hx : x∈L) : x<H+C := by
    rcases mem_union.mp hx with h|h
    · have := sb h; omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hy).2.1
      omega
  have rb {z} (hz : z∈R) : 2*H+C≤z ∧ z<4*H := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := sb (mem_filter.mp hy).1
      have := (mem_filter.mp hy).2.1
      omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := tb hy
      omega
  have lsub : L⊆S∪shift T H := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact srcS h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact srcT (mem_filter.mp hy).1
  have rsub : R⊆shift (S∪shift T H) (2*H) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (srcS (mem_filter.mp hy).1)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨y+H,srcT hy,by omega⟩
  have mix : ∀x∈L,∀z∈R,∀y∈L∪R,x+z=2*y → False := by
    intro x xl z zr y yu eq
    have xl' := lp xl
    have zr' := rb zr
    rcases mem_union.mp yu with yl|yr
    · have yl' := lp yl
      have x0 : x∈S := (mem_union.mp xl).resolve_right (by
        rintro h
        obtain ⟨_,_,rfl⟩ := mem_image.mp h
        omega)
      have y1 : y∈shift P H := (mem_union.mp yl).resolve_left (by
        intro h
        have := sb h
        omega)
      obtain ⟨b,bp,rfl⟩ := mem_image.mp y1
      obtain ⟨bt,bl,bc⟩ := mem_filter.mp bp
      have xb := sb x0
      rcases mem_union.mp zr with z2|z3
      · obtain ⟨u,uq,rfl⟩ := mem_image.mp z2
        obtain ⟨us,ul,_⟩ := mem_filter.mp uq
        rcases bc with bs|short
        · have e := cap (srcS x0) (srcS bs) (srcS us) (by omega)
          omega
        · omega
      · obtain ⟨u,ut,rfl⟩ := mem_image.mp z3
        rcases bc with bs|short
        · have e := cap (srcS x0) (srcS bs) (srcT ut) (by omega)
          omega
        · omega
    · have yr' := rb yr
      have z3 : z∈shift T (3*H) := (mem_union.mp zr).resolve_left (by
        intro h
        obtain ⟨u,uq,rfl⟩ := mem_image.mp h
        have := sb (mem_filter.mp uq).1
        omega)
      have y2 : y∈shift Q (2*H) := (mem_union.mp yr).resolve_right (by
        rintro h
        obtain ⟨_,_,rfl⟩ := mem_image.mp h
        omega)
      obtain ⟨b,bq,rfl⟩ := mem_image.mp y2
      obtain ⟨bs,bl,bc⟩ := mem_filter.mp bq
      obtain ⟨u,ut,rfl⟩ := mem_image.mp z3
      have ub := tb ut
      rcases mem_union.mp xl with x0|x1
      · have xb := sb x0
        rcases bc with bt|long
        · have e := cap (srcS x0) (srcT bt) (srcT ut) (by omega)
          omega
        · omega
      · obtain ⟨v,vp,rfl⟩ := mem_image.mp x1
        obtain ⟨vt,vl,_⟩ := mem_filter.mp vp
        rcases bc with bt|long
        · have e := cap (srcT vt) (srcT bt) (srcT ut) (by omega)
          omega
        · omega
  have lc : APFree 3 L := fun a d seq=>af a d (fun j hj=>lsub (seq j hj))
  have rc : APFree 3 R := fun a d seq=>shift_free (by decide) af (2*H) a d
    (fun j hj=>rsub (seq j hj))
  have free := Erdos142DifferenceProfile.signed_window (M:=R) (P:=L) (b:=4*H)
    (a:=2*H+C) (by decide : 3≤3) lc rc (fun _ h=>mem_Ico.mpr (rb h))
    (fun _ h=>Or.inl (by have := lp h; omega))
    (Or.inr (Or.inl (fun _ h=>by have := lp h; omega))) mix
  have out := le_r (N:=4*H) (S:=L∪R) (by
    intro x hx
    rcases mem_union.mp hx with l|r
    · have := lp l; exact mem_range.mpr (by omega)
    · exact mem_range.mpr (rb r).2) free
  have dlr : Disjoint L R := disjoint_left.mpr (fun _ l r=>by
    have := lp l; have := (rb r).1; omega)
  have dlp : Disjoint S (shift P H) := disjoint_left.mpr (by
    intro x h hs
    obtain ⟨_,_,rfl⟩ := mem_image.mp hs
    have := sb h; omega)
  have drq : Disjoint (shift Q (2*H)) (shift T (3*H)) := disjoint_left.mpr (by
    intro x h hs
    obtain ⟨u,uq,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,eq⟩ := mem_image.mp hs
    have := sb (mem_filter.mp uq).1; omega)
  have cardshift (F : Finset ℕ) (t : ℕ) : (shift F t).card=F.card :=
    card_image_of_injective _ (add_left_injective _)
  rw [card_union_of_disjoint dlr,show L=S∪shift P H from rfl,
    show R=shift Q (2*H)∪shift T (3*H) from rfl,card_union_of_disjoint dlp,
    card_union_of_disjoint drq,cardshift,cardshift,cardshift] at out
  let D := S∩T
  let DL := D.filter (·<C)
  let DR := D.filter (C≤·)
  let U := (T\S).filter (fun y=>2*y<C)
  let V := (S\T).filter (fun z=>H+C≤2*z)
  have ep : P=DL∪U := by
    ext x
    simp only [P,DL,D,U,mem_filter,mem_inter,mem_sdiff,mem_union]
    by_cases hs : x∈S <;> by_cases ht : x∈T <;> grind
  have eq : Q=DR∪V := by
    ext x
    simp only [Q,DR,D,V,mem_filter,mem_inter,mem_sdiff,mem_union]
    by_cases hs : x∈S <;> by_cases ht : x∈T <;> grind
  have du : Disjoint DL U := disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_inter.mp (mem_filter.mp a).1).1)
  have dv : Disjoint DR V := disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_inter.mp (mem_filter.mp a).1).2)
  have dsplit : DL.card+DR.card=D.card := by
    simpa only [DL,DR,not_lt] using (card_filter_add_card_filter_not (s:=D) (p:=(·<C)))
  rw [ep,eq,card_union_of_disjoint du,card_union_of_disjoint dv] at out
  change S.card+T.card+D.card+U.card+V.card≤_
  omega

/-- Average the shared cut over all H levels. The two sums are the exact
triangular weights of singleton sites on the two sides. -/
theorem four_rows_average {H : ℕ} {S T : Finset ℕ}
    (sfit : S⊆range H) (tfit : T⊆range H) (af : APFree 3 (S∪shift T H)) :
    H*(S.card+T.card+(S∩T).card) +
      (∑ y∈T\S, (H-2*y)) + (∑ z∈S\T, (2*z-H)) ≤ H*r 3 (4*H) := by
  classical
  have a (y : ℕ) : ((range H).filter (fun i=>2*y < i+1)).card=H-2*y := by
    have e : (range H).filter (fun i=>2*y < i+1)=Ico (2*y) H := by
      ext i
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [e,Nat.card_Ico]
  have b (z : ℕ) (zl : z<H) : ((range H).filter (fun i=>H+(i+1)≤2*z)).card=2*z-H := by
    have e : (range H).filter (fun i=>H+(i+1)≤2*z)=range (2*z-H) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [e,card_range]
  have lower : (∑ i∈range H,((T\S).filter (fun y=>2*y < i+1)).card)=∑ y∈T\S,(H-2*y) := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun y _=> by simpa only [card_filter] using a y)
  have upper : (∑ i∈range H,((S\T).filter (fun z=>H+(i+1)≤2*z)).card)=∑ z∈S\T,(2*z-H) := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun z hz=> by
      simpa only [card_filter] using b z (mem_range.mp (sfit (mem_sdiff.mp hz).1)))
  have total := sum_le_sum (s:=range H) (fun i hi=>
    four_rows (H:=H) (C:=i+1) (by have := mem_range.mp hi; omega) sfit tfit af)
  rw [sum_add_distrib,sum_add_distrib,lower,upper] at total
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using total

/-- The two half-interval input rows, in common coordinates. -/
def lowRow (A : Finset ℕ) (H : ℕ) := A.filter (·<H)
def highRow (A : Finset ℕ) (H : ℕ) := (range H).filter (fun x=>x+H∈A)

private theorem source_rows {H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*H)) :
    lowRow A H ∪ shift (highRow A H) H = A ∧
    (lowRow A H).card+(highRow A H).card=A.card := by
  have eq : lowRow A H ∪ shift (highRow A H) H = A := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with l|r
      · exact (mem_filter.mp l).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp r
        exact (mem_filter.mp hy).2
    · intro xa
      by_cases small : x<H
      · exact mem_union_left _ (mem_filter.mpr ⟨xa,small⟩)
      · have := mem_range.mp (fit xa)
        have e : x-H+H=x := by omega
        exact mem_union_right _ (mem_image.mpr
          ⟨x-H,mem_filter.mpr ⟨mem_range.mpr (by omega),e.symm ▸ xa⟩,e⟩)
  have dis : Disjoint (lowRow A H) (shift (highRow A H) H) := disjoint_left.mpr (by
    intro x hx hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    have := (mem_filter.mp hx).2
    omega)
  have c := congrArg Finset.card eq
  have translated : (shift (highRow A H) H).card=(highRow A H).card :=
    card_image_of_injective _ (add_left_injective _)
  rw [card_union_of_disjoint dis,translated] at c
  exact ⟨eq,c⟩

/-- An unconditional growth inequality for each individual cap, including
a true maximizer at the source length. -/
theorem source_average {H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*H)) (af : APFree 3 A) :
    H*(A.card+(lowRow A H ∩ highRow A H).card) +
      (∑ y∈highRow A H \ lowRow A H, (H-2*y)) +
      (∑ z∈lowRow A H \ highRow A H, (2*z-H)) ≤ H*r 3 (4*H) := by
  obtain ⟨eq,count⟩ := source_rows fit
  have lower : lowRow A H⊆range H := fun _ h=>mem_range.mpr (mem_filter.mp h).2
  have upper : highRow A H⊆range H := filter_subset ..
  have result := four_rows_average lower upper (eq.symm ▸ af)
  rwa [count] at result

end Erdos142SeamDuplicates
