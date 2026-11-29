import Erdos142ParityDefects
import Erdos142BipartiteTransport

/-! # Independent choices on the two copies of a parity face

When the opposite-parity labels are prescribed, their witness pairs form
a bipartite graph. Every small vertex cover permits an ordinary packing
in an interval of length 3H+q. -/
noncomputable section
namespace Erdos142ParityMatch
open Finset Erdos142General Erdos142ParityDefects
open scoped Classical

/-- The two orientations of a distinguished endpoint in a residue-three layout.
The low copy supplies u, the high copy supplies v, and z is the tested site. -/
def Edge (q u v z : ℕ) : Prop := 2*u=z+v+q ∨ 2*v+q=u+z

private def piece (L U R : Finset ℕ) : ℕ → Finset ℕ
  | 0 => L
  | 1 => U
  | _ => R

private def slot (p q i x : ℕ) := (3*x+p+i*q)/2

private theorem classify {q i j l x y z : ℕ} (h3 : q%3≠0)
    (hi : i<3) (hj : j<3) (hl : l<3)
    (e : 3*x+i*q+(3*z+l*q)=2*(3*y+j*q)) :
    (i=j ∧ x+z=y+y) ∨ (j=1 ∧ i≠1 ∧ x+z=y+y) ∨
    (i=0 ∧ j=2 ∧ l=1 ∧ 2*y+q=x+z) ∨ (i=1 ∧ j=2 ∧ l=0 ∧ 2*y+q=x+z) ∨
    (i=2 ∧ j=0 ∧ l=1 ∧ 2*y=x+z+q) ∨ (i=1 ∧ j=0 ∧ l=2 ∧ 2*y=x+z+q) := by
  interval_cases i <;> interval_cases j <;> interval_cases l <;> simp at e ⊢ <;> omega

/-- Independent retained subsets of the two copies can be packed with
every tested site having no witness between the retained subsets. -/
theorem layout {A L U R : Finset ℕ} {H p q : ℕ} (fit : A⊆range (2*H))
    (free : APFree 3 A) (hp : p≤1) (hq : q%2=1) (h3 : q%3≠0)
    (left : L⊆face A p) (right : R⊆face A p) (other : U⊆face A (1-p))
    (clear : ∀u∈L,∀v∈R,∀z∈U, ¬Edge q u v z) :
    L.card+U.card+R.card≤r 3 (3*H+q) := by
  let S := (range 3).sigma (piece L U R)
  let f (w : (_ : ℕ) × ℕ) := slot p q w.1 w.2
  let out := S.image f
  have info {i x : ℕ} (hi : i<3) (hx : x∈piece L U R i) :
      x∈A ∧ ((i=1 ∧ x%2=1-p) ∨ (i≠1 ∧ x%2=p)) := by
    interval_cases i
    · exact ⟨(mem_filter.mp (left hx)).1,Or.inr ⟨by decide,(mem_filter.mp (left hx)).2⟩⟩
    · exact ⟨(mem_filter.mp (other hx)).1,Or.inl ⟨rfl,(mem_filter.mp (other hx)).2⟩⟩
    · exact ⟨(mem_filter.mp (right hx)).1,Or.inr ⟨by decide,(mem_filter.mp (right hx)).2⟩⟩
  have twice {i x : ℕ} (hi : i<3) (hx : x∈piece L U R i) :
      2*slot p q i x=3*x+p+i*q := by
    obtain h|h := (info hi hx).2 <;> interval_cases i <;> simp_all [slot] <;> omega
  have idx {w : (_ : ℕ) × ℕ} (hw : w∈S) : w.1<3 := mem_range.mp (mem_sigma.mp hw).1
  have site {w : (_ : ℕ) × ℕ} (hw : w∈S) : w.2∈piece L U R w.1 := (mem_sigma.mp hw).2
  have bounded : out⊆range (3*H+q) := by
    intro x hx
    obtain ⟨⟨i,z⟩,hz,rfl⟩ := mem_image.mp hx
    have hi : i<3 := idx hz
    have lt := mem_range.mp (fit (info hi (site hz)).1)
    have eq := twice hi (site hz)
    apply mem_range.mpr
    change slot p q i z<_
    change z<2*H at lt
    change 2*slot p q i z=3*z+p+i*q at eq
    interval_cases i <;> (try simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eq) <;> omega
  have inj : Set.InjOn f (↑S) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy same
    have hi : i<3 := idx hx
    have hj : j<3 := idx hy
    change slot p q i x=slot p q j y at same
    have ex : 2*slot p q i x=3*x+p+i*q := twice hi (site hx)
    have ey : 2*slot p q j y=3*y+p+j*q := twice hj (site hy)
    have e : 3*x+i*q=3*y+j*q := by omega
    interval_cases i <;> interval_cases j <;> simp at e ⊢ <;> omega
  have af := (Erdos142BohrUpper.apFree_three_iff A).mp free
  have tri {i j l x y z : ℕ} (hi : i<3) (hj : j<3) (hl : l<3)
      (hx : x∈piece L U R i) (hy : y∈piece L U R j) (hz : z∈piece L U R l)
      (eq : slot p q i x+slot p q l z=slot p q j y+slot p q j y) :
      slot p q i x=slot p q j y := by
    have ex := twice hi hx
    have ey := twice hj hy
    have ez := twice hl hz
    obtain ⟨ax,px⟩ := info hi hx
    obtain ⟨ay,py⟩ := info hj hy
    obtain ⟨az,pz⟩ := info hl hz
    have actual (h : x+z=y+y) : x=y := af ax ay az h
    have e : 3*x+i*q+(3*z+l*q)=2*(3*y+j*q) := by omega
    rcases classify h3 hi hj hl e with ⟨rfl,h⟩|⟨rfl,ni,h⟩|⟨rfl,rfl,rfl,h⟩|
        ⟨rfl,rfl,rfl,h⟩|⟨rfl,rfl,rfl,h⟩|⟨rfl,rfl,rfl,h⟩
    · rw [actual h]
    · have xy := actual h
      omega
    · exact False.elim (clear _ hx _ hy _ hz (Or.inr h))
    · exact False.elim (clear _ hz _ hy _ hx (Or.inr (by omega)))
    · exact False.elim (clear _ hy _ hx _ hz (Or.inl (by omega)))
    · exact False.elim (clear _ hy _ hz _ hx (Or.inl h))
  have ofree : ThreeAPFree (out : Set ℕ) := by
    intro u hu v hv w hw eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    exact tri (idx ha) (idx hb) (idx hc) (site ha) (site hb) (site hc) eq
  have bound := le_r bounded ((Erdos142BohrUpper.apFree_three_iff out).mpr ofree)
  have card : out.card=S.card := card_image_of_injOn inj
  simpa [card,S,piece,Finset.sum_range_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using bound

/-- The union of witness pairs over any prescribed opposite-parity target
set supports a matching between the two entire copies of the first face.
Extend the matched pairs to a permutation to record the exact deficit. -/
theorem permutation {A U : Finset ℕ} {H p q : ℕ} (fit : A⊆range (2*H))
    (free : APFree 3 A) (hp : p≤1) (hq : q%2=1) (h3 : q%3≠0)
    (other : U⊆face A (1-p)) :
    ∃σ : Equiv.Perm (face A p),
      (univ.filter (fun u : face A p=>¬∃z∈U,Edge q u (σ u) z)).card≤
        r 3 (3*H+q)-((face A p).card+U.card) := by
  classical
  let B := face A p
  let D := r 3 (3*H+q)-(B.card+U.card)
  let allowed (u : B) := univ.filter (fun v : B=>∃z∈U,Edge q u v z)
  have hall (S : Finset B) : S.card≤(S.biUnion allowed).card+D := by
    let V := S.biUnion allowed
    let L := S.image Subtype.val
    let R := (univ \ V).image Subtype.val
    have left : L⊆B := by
      rintro _ hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact x.property
    have right : R⊆B := by
      rintro _ hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact x.property
    have c := layout fit free hp hq h3 left right other (by
      intro u hu v hv z hz edge
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr
        ⟨a,ha,mem_filter.mpr ⟨mem_univ _,z,hz,edge⟩⟩))
    have lcard : L.card=S.card := card_image_of_injective _ Subtype.val_injective
    have rcard : R.card=(univ \ V).card := card_image_of_injective _ Subtype.val_injective
    have union : (univ \ V).card+V.card=B.card := by
      simpa using card_sdiff_add_card_eq_card (subset_univ V)
    change S.card≤V.card+D
    dsimp only [D]
    omega
  obtain ⟨C,f,size,hit⟩ := Erdos142BipartiteTransport.hall_deficit allowed D (fun S=>by
    convert hall S using 2
    congr 1
    ext v
    simp only [mem_biUnion])
  let w (u v : B) : ℝ := if ∃z∈U,Edge q u v z then 1 else 0
  obtain ⟨σ,hσ⟩ := Erdos142BipartiteTransport.permutation_of_matching w C f size
    (fun x=>by simp [w,(mem_filter.mp (hit x)).2])
  have pos (u v : B) : 0<w u v ↔ ∃z∈U, Edge q u v z := by
    by_cases h : ∃z∈U,Edge q u v z <;> simp [w,h]
  exact ⟨σ,by simpa only [pos] using hσ⟩

/-- For a fixed pair of partners, the admissible defects form the union of
two affine copies of the opposite face. This also bounds incidences along
any arithmetic progression of candidate defects. -/
theorem pair_offsets {A : Finset ℕ} (free : APFree 3 A) (u v a b Q : ℕ)
    (bp : 0<b) :
    ((range Q).filter (fun j=>∃z∈A,Edge (a+b*j) u v z)).card ≤ 2*r 3 Q := by
  let P := (range Q).filter (fun j=>∃z∈A,2*u=z+v+(a+b*j))
  let M := (range Q).filter (fun j=>∃z∈A,2*v+(a+b*j)=u+z)
  have af := (Erdos142BohrUpper.apFree_three_iff A).mp free
  have pf : ThreeAPFree (P : Set ℕ) := by
    intro i hi j hj l hl line
    obtain ⟨x,hx,e₁⟩ := (mem_filter.mp hi).2
    obtain ⟨y,hy,e₂⟩ := (mem_filter.mp hj).2
    obtain ⟨z,hz,e₃⟩ := (mem_filter.mp hl).2
    have eq := congrArg (b*·) line
    simp only [Nat.mul_add] at eq
    have xy := af hx hy hz (by omega)
    exact Nat.eq_of_mul_eq_mul_left bp (show b*i=b*j by omega)
  have mf : ThreeAPFree (M : Set ℕ) := by
    intro i hi j hj l hl line
    obtain ⟨x,hx,e₁⟩ := (mem_filter.mp hi).2
    obtain ⟨y,hy,e₂⟩ := (mem_filter.mp hj).2
    obtain ⟨z,hz,e₃⟩ := (mem_filter.mp hl).2
    have eq := congrArg (b*·) line
    simp only [Nat.mul_add] at eq
    have xy := af hx hy hz (by omega)
    exact Nat.eq_of_mul_eq_mul_left bp (show b*i=b*j by omega)
  have union : ((range Q).filter (fun j=>∃z∈A,Edge (a+b*j) u v z))⊆P∪M := by
    intro j hj
    obtain ⟨h,⟨z,hz,pos|neg⟩⟩ := mem_filter.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨h,z,hz,pos⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,z,hz,neg⟩)
  have upperP : P.card≤r 3 Q := le_r (filter_subset _ _) ((Erdos142BohrUpper.apFree_three_iff P).mpr pf)
  have upperM : M.card≤r 3 Q := le_r (filter_subset _ _) ((Erdos142BohrUpper.apFree_three_iff M).mpr mf)
  exact (card_le_card union).trans ((card_union_le ..).trans (by omega))

/-- A prescribed set of ordered pairs contributes few witnessed incidences
in total over a progression of defects, even when chosen from the cap. -/
theorem pair_budget {A : Finset ℕ} (free : APFree 3 A) (T : Finset (ℕ×ℕ))
    (a b Q : ℕ) (bp : 0<b) :
    (∑j∈range Q,(T.filter (fun uv=>∃z∈A,Edge (a+b*j) uv.1 uv.2 z)).card) ≤
      T.card*(2*r 3 Q) := by
  calc
    _ = ∑uv∈T, ((range Q).filter (fun j=>∃z∈A,Edge (a+b*j) uv.1 uv.2 z)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑_uv∈T, 2*r 3 Q := sum_le_sum (fun uv _=>pair_offsets free uv.1 uv.2 a b Q bp)
    _ = _ := by simp

/-- Simultaneously choose a permutation for each of Q different defects.
Few pairs can lie in a prescribed list while carrying their required witness. -/
theorem many {A : Finset ℕ} {H p : ℕ} (fit : A⊆range (2*H))
    (free : APFree 3 A) (hp : p≤1) (T : Finset (ℕ×ℕ)) (Q : ℕ) :
    ∃σ : ℕ→Equiv.Perm (face A p),
      (∑j∈range Q,(univ.filter (fun u : face A p=>
        ¬(∃z∈face A (1-p),Edge (1+6*j) u (σ j u) z) ∨ (u.val,(σ j u).val)∈T)).card)≤
        Q*(r 3 (3*H+1+6*Q)-((face A p).card+(face A (1-p)).card))+
          T.card*(2*r 3 Q) := by
  classical
  let B := face A p
  let C := face A (1-p)
  let hit (j u v : ℕ) := ∃z∈C,Edge (1+6*j) u v z
  let cost (j : ℕ) := (T.filter (fun uv=>∃z∈A,Edge (1+6*j) uv.1 uv.2 z)).card
  let d := r 3 (3*H+1+6*Q)-(B.card+C.card)
  have each (j : ℕ) := permutation (U:=C) (q:=1+6*j) fit free hp (by omega) (by omega) Subset.rfl
  choose σ err using each
  refine ⟨σ,?_⟩
  have one (j : ℕ) (hj : j∈range Q) :
      (univ.filter (fun u : B=>¬hit j u (σ j u) ∨ (u.val,(σ j u).val)∈T)).card≤d+cost j := by
    let absent := univ.filter (fun u : B=>¬hit j u (σ j u))
    let marked := univ.filter (fun u : B=>hit j u (σ j u) ∧ (u.val,(σ j u).val)∈T)
    have smaller := r_mono 3 (show 3*H+(1+6*j)≤3*H+1+6*Q by have := mem_range.mp hj; omega)
    have ab : absent.card≤d := (err j).trans (Nat.sub_le_sub_right smaller _)
    let pair (u : B) := (u.val,(σ j u).val)
    have inj : Function.Injective pair := by
      intro x y eq
      exact Subtype.ext (congrArg Prod.fst eq)
    have inc : marked.image pair⊆T.filter (fun uv=>∃z∈A,Edge (1+6*j) uv.1 uv.2 z) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      obtain ⟨⟨z,hz,witness⟩,mark⟩ := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mark,z,(mem_filter.mp hz).1,witness⟩
    have mc : marked.card≤cost j := by simpa [card_image_of_injective _ inj,cost] using card_le_card inc
    have sub : univ.filter (fun u : B=>¬hit j u (σ j u) ∨ (u.val,(σ j u).val)∈T) ⊆ absent∪marked := by
      intro x hx
      by_cases e : hit j x (σ j x)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,(mem_filter.mp hx).2.resolve_left (not_not.mpr e)⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ab mc))
  calc
    _ ≤ ∑j∈range Q,(d+cost j) := sum_le_sum one
    _ = Q*d+∑j∈range Q,cost j := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (pair_budget free T 1 6 Q (by decide)) _

end Erdos142ParityMatch
