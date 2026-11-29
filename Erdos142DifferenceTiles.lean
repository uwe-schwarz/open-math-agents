import Erdos142DifferenceProfile

/-! Extending a small-difference cap through alternating reflected copies. -/
namespace Erdos142DifferenceTiles

open Finset Erdos142General Erdos142Erasure Erdos142DifferenceProfile

private def atSite (L i z : ℕ) : ℕ := i*L+(if i%2=0 then z else L-1-z)
private def origin (L i : ℕ) : ℤ := (i:ℤ)*L + (if i%2=0 then 0 else (L:ℤ)-1)
private def sign (i : ℕ) : ℤ := if i%2=0 then 1 else -1

private theorem chart_int {L i z : ℕ} (fit : z<L) :
    (atSite L i z:ℤ)=origin L i + sign i*z := by
  by_cases e : i%2=0
  · simp [atSite,origin,sign,e]
  · simp [atSite,origin,sign,e]
    omega

private theorem chart_index {L i z : ℕ} (fit : z<L) : atSite L i z/L=i := by
  have pos : 0<L := by omega
  have lo : (if i%2=0 then z else L-1-z)<L := by split <;> omega
  rw [atSite,Nat.mul_comm i L,Nat.mul_add_div pos,Nat.div_eq_of_lt lo,Nat.add_zero]

/-- In at most as many blocks as progression terms, a two-periodic parity
sequence stays inside a single block or visits all blocks in order. -/
theorem blocks_or_cross {k m L : ℕ} (hk : 3≤k) (mk : m≤k) (lp : 0<L) {U : Finset ℕ}
    (fit : U⊆range (m*L)) (caps : ∀i<m,APFree k (U.filter (fun z => z/L=i)))
    (ends : ∀x∈U,∀y∈U,∀z∈U, x+z=2*y → (x/L)%2=(z/L)%2)
    (a d : ℕ) (hit : ∀j<k,a+j*d∈U) :
    d=0 ∨ (m=k ∧ ∀j<k,(a+j*d)/L=j) := by
  let x (j : ℕ) := a+j*d
  let i (j : ℕ) := x j/L
  have mem (j : ℕ) (hj : j<k) : x j∈U := hit j hj
  have small (j : ℕ) (hj : j<k) : i j<m :=
    (Nat.div_lt_iff_lt_mul lp).mpr (mem_range.mp (fit (mem j hj)))
  by_cases step : d<L
  swap
  · have ge : L≤d := by omega
    have index (j : ℕ) (hj : j<k) : i j=j := by
      have low := (Nat.le_div_iff_mul_le lp).mpr
        (show j*L≤x j by dsimp [x]; exact (Nat.mul_le_mul_left j ge).trans (by omega))
      have hi := mem_range.mp (fit (mem (k-1) (by omega)))
      have rem : j+(k-1-j)=k-1 := by omega
      have split : x (k-1)=x j+(k-1-j)*d := by
        calc
          _ = a+(j+(k-1-j))*d := by rw [rem]
          _ = _ := by dsimp [x]; ring
      have remain := Nat.mul_le_mul_left (k-1-j) ge
      by_contra different
      have bound := (Nat.le_div_iff_mul_le lp).mp (show j+1≤x j/L by change j+1 ≤ i j; change j ≤ i j at low; omega)
      have big : (j+1)*L+(k-1-j)*L=k*L := by rw [←Nat.add_mul,show j+1+(k-1-j)=k by omega]
      have hmk := Nat.mul_le_mul_right L mk
      omega
    have last := index (k-1) (by omega)
    have lt := small (k-1) (by omega)
    exact Or.inr ⟨by omega,index⟩
  have monotone (j : ℕ) : i j ≤ i (j+1) := by
    apply Nat.div_le_div_right
    dsimp [x]; rw [Nat.add_mul]; omega
  have slow (j : ℕ) : i (j+1) ≤ i j+1 := by
    have rem := Nat.mod_lt (x j) lp
    have eq := Nat.div_add_mod (x j) L
    have lim : x (j+1)<(i j+2)*L := by
      dsimp only [i,x] at *
      rw [Nat.add_mul j 1 d,one_mul,Nat.add_mul ((a+j*d)/L) 2 L]
      rw [Nat.mul_comm L] at eq
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul lp).mpr lim)
  have recu (j : ℕ) (hj : j+2<k) : i j+i (j+2)=2*i (j+1) := by
    have ep := ends _ (mem j (by omega)) _ (mem (j+1) (by omega)) _ (mem (j+2) hj)
      (by dsimp [x]; ring)
    change i j%2=i (j+2)%2 at ep
    have h₁ := slow j
    have h₂ : i (j+2) ≤ i (j+1)+1 := slow (j+1)
    have h₃ := monotone j
    have h₄ : i (j+1) ≤ i (j+2) := monotone (j+1)
    omega
  by_cases start : i 1=i 0
  · have constant (j : ℕ) (hj : j<k) : i j=i 0 := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _|j
        · rfl
        rcases j with _|j
        · exact start
        change i (j+2) = _
        have l := ih j (by omega) (by omega)
        have r := ih (j+1) (by omega) (by omega)
        have e := recu j hj
        omega
    left
    apply caps _ (small 0 (by omega)) a d
    intro j hj
    exact mem_filter.mpr ⟨hit j hj,constant j hj⟩
  · have slope (j : ℕ) (hj : j<k) : i j=i 0+j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _|j
        · simp
        rcases j with _|j
        · change i 1 = i 0+1
          have slow0 : i 1 ≤ i 0+1 := slow 0
          have mono0 : i 0 ≤ i 1 := monotone 0
          omega
        change i (j+2) = _
        have l := ih j (by omega) (by omega)
        have r := ih (j+1) (by omega) (by omega)
        have e := recu j hj
        omega
    have := slope (k-1) (by omega)
    have := small (k-1) (by omega)
    have first : i 0=0 := by omega
    exact Or.inr ⟨by omega, fun j hj => by change i j=j; rw [slope j hj,first,Nat.zero_add]⟩

/-- A progression visits fewer than its number of terms only when it
lies in a single block, under the two-periodic parity condition. -/
theorem blocks {k m L : ℕ} (hk : 3≤k) (mk : m<k) (lp : 0<L) {U : Finset ℕ}
    (fit : U⊆range (m*L)) (caps : ∀i<m,APFree k (U.filter (fun z => z/L=i)))
    (ends : ∀x∈U,∀y∈U,∀z∈U, x+z=2*y → (x/L)%2=(z/L)%2) : APFree k U := by
  intro a d hit
  rcases blocks_or_cross hk mk.le lp fit caps ends a d hit with eq|⟨eq,_⟩ <;> omega

private theorem pack_with {k m N : ℕ} (hk : 3≤k) (mk : m≤k) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) (F : ℕ) (extra : ℕ→Finset ℕ)
    (sizeExtra : ∀L,(extra L).card≤F)
    (cross : m=k → ∀L t C, C⊆shift A t → (∀x∈C,x<L ∧ x∉extra L) →
      ∀a d,(∀j<k,∃x∈C,atSite L j x=a+j*d) → d=0) :
    m*A.card ≤ r k (m*N)+r k (m*(m^3*(diffs A).card+F+1))+
      m*r k (m^3*(diffs A).card+F+1) := by
  classical
  let H := m^3*(diffs A).card+F+1
  let L := N+H
  have hp : 0<H := by dsimp [H]; omega
  have lp : 0<L := by dsimp [L]; omega
  let keys := (range m ×ˢ range m) ×ˢ (range m ×ˢ diffs A)
  let key : (ℕ×ℕ)×(ℕ×ℤ) → ℕ := fun p =>
    (sign p.2.1*(origin L p.1.1+origin L p.1.2-2*origin L p.2.1+p.2.2)).toNat/2
  let Z := keys.image key ∪ extra L
  have zs : Z.card≤H := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le (sizeExtra L)).trans ?_)
    simp only [keys,card_product,card_range,H]
    nlinarith
  obtain ⟨t,ht,cost⟩ := translate (by omega : 0<k) hp cap Z
  let C := shift A t \ Z
  have loss : ((shift A t)∩Z).card≤r k H :=
    Nat.le_of_mul_le_mul_left (cost.trans (Nat.mul_le_mul_right _ zs)) hp
  have fromC {z} (hz : z∈C) : ∃a∈A,a+t=z := mem_image.mp (mem_sdiff.mp hz).1
  have cf {z} (hz : z∈C) : z<L := by
    obtain ⟨v,va,rfl⟩ := fromC hz
    have := mem_range.mp (fit va)
    dsimp [L]; omega
  have cc : APFree k C := fun a d seq => shift_free (by omega : 0<k) cap t a d
    (fun j hj => (mem_sdiff.mp (seq j hj)).1)
  let map := fun v : ℕ×ℕ => atSite L v.1 v.2
  let U := (range m ×ˢ C).image map
  have inj : Set.InjOn map (↑(range m ×ˢ C)) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    have xi := cf (mem_product.mp hx).2
    have yi := cf (mem_product.mp hy).2
    have ie := congrArg (·/L) eq
    change atSite L i x/L=atSite L j y/L at ie
    rw [chart_index xi,chart_index yi] at ie
    subst j
    change atSite L i x=atSite L i y at eq
    have xy : x=y := by
      change x<L at xi
      change y<L at yi
      by_cases ev : i%2=0 <;> simp [atSite,ev] at eq <;> omega
    rw [xy]
  have us : U⊆range (m*L) := by
    intro z hz
    obtain ⟨⟨i,x⟩,ix,rfl⟩ := mem_image.mp hz
    have ind := chart_index (i:=i) (cf (mem_product.mp ix).2)
    apply mem_range.mpr
    change atSite L i x < m*L
    apply (Nat.div_lt_iff_lt_mul lp).mp
    rw [ind]
    exact mem_range.mp (mem_product.mp ix).1
  have tiles (i : ℕ) (_hi : i<m) : APFree k (U.filter (fun z => z/L=i)) := by
    have subset : U.filter (fun z => z/L=i) ⊆ C.image (atSite L i) := by
      intro z hz
      obtain ⟨uz,ind⟩ := mem_filter.mp hz
      obtain ⟨⟨j,x⟩,jx,rfl⟩ := mem_image.mp uz
      have xc := (mem_product.mp jx).2
      change atSite L j x/L=i at ind
      rw [chart_index (cf xc)] at ind
      subst j
      exact mem_image_of_mem _ xc
    have single : APFree k (C.image (atSite L i)) := by
      apply Erdos142SumsetModel.free_image hk cc
      intro x hx y hy z hz eq
      have xl := cf hx; have yl := cf hy; have zl := cf hz
      by_cases ev : i%2=0 <;> simp only [atSite,ev,ite_true,ite_false] at eq <;> omega
    exact fun a d hit => single a d (fun j hj => subset (hit j hj))
  have ends {x y z : ℕ} (xh : x∈U) (yh : y∈U) (zh : z∈U) (mid : x+z=2*y) :
      (x/L)%2=(z/L)%2 := by
    obtain ⟨⟨i,v⟩,iv,rfl⟩ := mem_image.mp xh
    obtain ⟨⟨l,u⟩,lu,rfl⟩ := mem_image.mp yh
    obtain ⟨⟨j,v'⟩,jv,rfl⟩ := mem_image.mp zh
    obtain ⟨ii,vc⟩ := mem_product.mp iv
    obtain ⟨ll,uc⟩ := mem_product.mp lu
    obtain ⟨jj,v'c⟩ := mem_product.mp jv
    change (atSite L i v/L)%2=(atSite L j v'/L)%2
    rw [chart_index (cf vc),chart_index (cf v'c)]
    by_contra neq
    obtain ⟨a,aa,ae⟩ := fromC vc
    obtain ⟨b,bb,be⟩ := fromC v'c
    let d : ℤ := if i%2=0 then (a:ℤ)-b else (b:ℤ)-a
    have dm : d∈diffs A := by
      by_cases e : i%2=0
      · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aa,bb⟩,by simp [d,e]⟩
      · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨bb,aa⟩,by simp [d,e]⟩
    change atSite L i v+atSite L j v'=2*atSite L l u at mid
    have eq : (atSite L i v:ℤ)+(atSite L j v':ℤ)=2*(atSite L l u:ℤ) := by exact_mod_cast mid
    rw [chart_int (cf vc),chart_int (cf v'c),chart_int (cf uc)] at eq
    have eval : sign l*(origin L i+origin L j-2*origin L l+d)=2*(u:ℤ) := by
      by_cases e : i%2=0
      · have f : j%2≠0 := by omega
        by_cases g : l%2=0 <;> simp [sign,e,f,g,d] at eq ⊢ <;> omega
      · have f : j%2=0 := by omega
        by_cases g : l%2=0 <;> simp [sign,e,f,g,d] at eq ⊢ <;> omega
    apply (mem_sdiff.mp uc).2
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨((i,j),(l,d)),mem_product.mpr ⟨mem_product.mpr ⟨ii,jj⟩,mem_product.mpr ⟨ll,dm⟩⟩,?_⟩
    change (sign l*(origin L i+origin L j-2*origin L l+d)).toNat/2=u
    rw [eval]; omega
  have freeU : APFree k U := by
    intro a d seq
    rcases blocks_or_cross hk mk lp us tiles (fun _ x _ y _ z eq => ends x y z eq) a d seq with zero|⟨full,indices⟩
    · exact zero
    apply cross full L t C (fun _ h => (mem_sdiff.mp h).1)
      (fun x xc => ⟨cf xc,fun ex => (mem_sdiff.mp xc).2 (mem_union_right _ ex)⟩) a d
    intro j hj
    obtain ⟨⟨i,x⟩,ix,eq⟩ := mem_image.mp (seq j hj)
    have xc := (mem_product.mp ix).2
    have ixeq : i=j := calc
      i = atSite L i x/L := (chart_index (cf xc)).symm
      _ = (a+j*d)/L := congrArg (·/L) eq
      _ = j := indices j hj
    subst i
    exact ⟨x,xc,eq⟩
  have ucount := le_r us freeU
  have cu : U.card=m*C.card := by
    rw [show U.card=(range m ×ˢ C).card from card_image_of_injOn inj,card_product,card_range]
  rw [cu] at ucount
  have gap := r_add_le k (m*N) (m*H) (by omega)
  rw [←Nat.mul_add] at gap
  have size := card_sdiff_add_card_inter (shift A t) Z
  have ac : (shift A t).card=A.card := card_image_of_injective _ (fun _ _ p => Nat.add_right_cancel p)
  rw [ac] at size
  change C.card+((shift A t)∩Z).card=A.card at size
  have bound := (Nat.mul_le_mul_left m (show A.card≤C.card+r k H by omega))
  rw [Nat.mul_add] at bound
  exact bound.trans (Nat.add_le_add_right (ucount.trans gap) _)

/-- Finite growth for every integer dilation strictly below the progression
length, with an explicit slack depending only on the ordinary difference set. -/
theorem pack {k m N : ℕ} (hk : 3≤k) (mk : m<k) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) :
    m*A.card ≤ r k (m*N)+r k (m*(m^3*(diffs A).card+1))+
      m*r k (m^3*(diffs A).card+1) := by
  simpa using pack_with hk mk.le A fit cap 0 (fun _ => ∅) (by simp) (by omega)

/-- Starting points half a step before an integer progression in the difference
set. The displacement between two consecutive difference values is also in it. -/
noncomputable def halfStarts (k : ℕ) (D : Finset ℤ) : Finset ℤ := by
  classical
  exact ((D ×ˢ D).image (fun p => p.1-p.2/2)).filter (fun z =>
    ∃e∈D.image (fun h => h/2), 2*e∈D ∧
      ∀j∈range (k-1), z+(2*(j:ℤ)+1)*e∈D)

private theorem halfStarts_mem {k : ℕ} (hk : 2≤k) {D : Finset ℤ} {z e : ℤ}
    (step : 2*e∈D) (seq : ∀ j : ℕ, j+1<k → z+(2*(j:ℤ)+1)*e∈D) : z∈halfStarts k D := by
  classical
  simp only [halfStarts,mem_filter]
  have ed : (2*e)/2=e := by omega
  have first : z+e∈D := by simpa using seq 0 (by omega)
  refine ⟨mem_image.mpr ⟨(z+e,2*e),mem_product.mpr ⟨first,step⟩,?_⟩,
    e,mem_image.mpr ⟨2*e,step,ed⟩,step,fun j hj => seq j (by have := mem_range.mp hj; omega)⟩
  change z+e-(2*e)/2=z
  omega

/-- Packing at the progression length itself, allowing the half-step
extensions of progressions in the ordinary difference set as an extra cost. -/
theorem pack_full {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) :
    let H := k^3*(diffs A).card+(halfStarts k (diffs A)).card+1
    k*A.card ≤ r k (k*N)+r k (k*H)+k*r k H := by
  classical
  let D := diffs A
  let F := halfStarts k D
  let extra (L : ℕ) := F.image (fun z => (z+(L:ℤ)-1).toNat/2)
  apply pack_with hk le_rfl A fit cap F.card extra (fun _ => card_image_le)
  intro _ L t C fromC inside a d seq
  let e : ℤ := (d:ℤ)-L
  let z : ℤ := 2*(a:ℤ)-(L-1:ℤ)
  have role (j : ℕ) (hj : j<k) : ∃x∈C,
      (if j%2=0 then (x:ℤ) else (L:ℤ)-1-x)=(a:ℤ)+j*e := by
    obtain ⟨x,xc,eq⟩ := seq j hj
    refine ⟨x,xc,?_⟩
    have chart : (atSite L j x:ℤ)=(a:ℤ)+j*d := by exact_mod_cast eq
    rw [chart_int (inside x xc).1] at chart
    dsimp [e]
    by_cases ev : j%2=0 <;> simp [origin,sign,ev] at chart ⊢ <;> linarith
  have delta {x y : ℕ} (xc : x∈C) (yc : y∈C) : (x:ℤ)-y∈D := by
    obtain ⟨u,ua,eq⟩ := mem_image.mp (fromC xc)
    obtain ⟨v,va,eq'⟩ := mem_image.mp (fromC yc)
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨ua,va⟩,by
      change (u:ℤ)-v=(x:ℤ)-y
      change u+t=x at eq
      change v+t=y at eq'
      omega⟩
  obtain ⟨x,xc,eq⟩ := role 0 (by omega)
  obtain ⟨y,yc,eq'⟩ := role 2 (by omega)
  simp at eq eq'
  have step : 2*e∈D := by convert delta yc xc using 1; omega
  have run (j : ℕ) (hj : j+1<k) : z+(2*(j:ℤ)+1)*e∈D := by
    obtain ⟨v,vc,one⟩ := role j (by omega)
    obtain ⟨w,wc,two⟩ := role (j+1) hj
    by_cases ev : j%2=0
    · have odd : (j+1)%2≠0 := by omega
      simp only [ev,ite_true] at one
      simp only [odd,ite_false,Nat.cast_add,Nat.cast_one] at two
      convert delta vc wc using 1; dsimp [z]; linarith
    · have even : (j+1)%2=0 := by omega
      simp only [ev,ite_false] at one
      simp only [even,ite_true,Nat.cast_add,Nat.cast_one] at two
      convert delta wc vc using 1; dsimp [z]; linarith
  have zm := halfStarts_mem (by omega : 2≤k) step run
  exfalso
  apply (inside x xc).2
  apply mem_image.mpr
  refine ⟨z,zm,?_⟩
  dsimp [z]
  omega

open scoped Pointwise

/-- A large descendant of two opposite charts cannot itself have few
ordinary differences. Their preimages overlap on a cap whose sumset
appears translated inside the descendant's difference set. -/
theorem descendant {k t u : ℕ} (hk : 3≤k) (A C P M : Finset ℕ) (cap : APFree k A)
    (ps : P⊆A) (ms : M⊆A) (plus : ∀x∈P,t+x∈C)
    (minus : ∀x∈M,x≤u ∧ u-x∈C) :
    P.card+M.card≤A.card+2*r k (32*(diffs C).card) := by
  let S := P∩M
  have image : (S+S).image (fun z : ℕ => (t:ℤ)+z-u)⊆diffs C := by
    intro v hv
    obtain ⟨z,zh,rfl⟩ := mem_image.mp hv
    obtain ⟨x,xs,y,ys,rfl⟩ := Finset.mem_add.mp zh
    have xc := plus x (mem_inter.mp xs).1
    obtain ⟨yu,yc⟩ := minus y (mem_inter.mp ys).2
    exact mem_image.mpr ⟨(t+x,u-y),mem_product.mpr ⟨xc,yc⟩,by
      change ((t+x:ℕ):ℤ)-((u-y:ℕ):ℤ)=(t:ℤ)+(x+y:ℕ)-u
      omega⟩
  have id : ((S+S).image (fun z : ℕ => (t:ℤ)+z-u)).card=(S+S).card :=
    card_image_of_injective _ (by intro x y eq; change (t:ℤ)+x-u=(t:ℤ)+y-u at eq; omega)
  have ss := card_le_card image
  rw [id] at ss
  have size := (Erdos142SumsetModel.sumset_bound hk S
    (fun a d line => cap a d (fun j hj => ps (mem_inter.mp (line j hj)).1))).trans
    (Nat.mul_le_mul_left 2 (r_mono k (Nat.mul_le_mul_left 32 ss)))
  have unions := card_union_add_card_inter P M
  have ua := card_le_card (union_subset ps ms)
  dsimp [S] at size
  omega

end Erdos142DifferenceTiles
