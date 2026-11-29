import Erdos142SumsetModel

/-! Occurrences of a prescribed pair of marked sites as the separation
between translated caps varies in an arithmetic progression. -/
noncomputable section
namespace Erdos142General.PairPeriods

open Finset
open scoped Classical

/-- The first coordinate is a site and the second selects its source cap. -/
abbrev Mark := ℕ × ℕ

def location (q : ℕ) (m : Mark) := m.1+m.2*q

/-- A progression meeting at least two of the translated source caps. -/
def Mixed (k : ℕ) (C : Finset ℕ) (A : ℕ → Finset ℕ) (q : ℕ) (m : ℕ → Mark) : Prop :=
  (∀ i<k, (m i).2∈C ∧ (m i).1∈A (m i).2) ∧
  (∃ i<k, (m i).2≠(m 0).2) ∧
  ∃ a d : ℕ, 0<d ∧ ∀ i<k, location q (m i)=a+i*d

def HasPair (k : ℕ) (m : ℕ → Mark) (e : Mark × Mark) : Prop :=
  ∃ i<k, ∃ j<k, i≠j ∧ m i=e.1 ∧ m j=e.2

def Active (k : ℕ) (C : Finset ℕ) (A : ℕ → Finset ℕ) (q : ℕ) (e : Mark × Mark) : Prop :=
  ∃ m, Mixed k C A q m ∧ HasPair k m e

private def hits (H b L : ℕ) (A : Finset ℕ) (w v u : ℤ) : Finset ℕ :=
  (range H).filter (fun t => ∃ x∈A, w*x=v+u*(b+(L:ℤ)*t))

/-- A nonconstant rational affine trajectory meets an interval cap at
a cap of parameter indices. This allows both signs of the slope. -/
private theorem hits_bound {k : ℕ} (hk : 2≤k) (H b L : ℕ) (lp : 0<L) (A : Finset ℕ)
    (cap : APFree k A) (w v u : ℤ) (wn : w≠0) (un : u≠0) :
    (hits H b L A w v u).card ≤ r k H := by
  apply le_r (filter_subset ..)
  intro a d row
  have pick (i : ℕ) : ∃ x : ℕ, i<k → x∈A ∧ w*x=v+u*(b+(L:ℤ)*(a+i*d:ℕ)) := by
    by_cases hi : i<k
    · obtain ⟨x,hx,he⟩ := (mem_filter.mp (row i hi)).2
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose x hx using pick
  have ae (i : ℕ) (hi : i<k) := (hx i hi).2
  have same := Erdos142SumsetModel.first_equal hk cap x (fun i hi => (hx i hi).1) (by
    intro i hi
    have e₀ := ae i (by omega)
    have e₁ := ae (i+1) (by omega)
    have e₂ := ae (i+2) hi
    push_cast at e₀ e₁ e₂
    have zero : w*((x i:ℤ)+x (i+2)-2*x (i+1))=0 := by
      linear_combination e₀+e₂-2*e₁
    have := (mul_eq_zero.mp zero).resolve_left wn
    omega)
  have e₀ := ae 0 (by omega)
  have e₁ := ae 1 (by omega)
  rw [same] at e₀
  push_cast at e₀ e₁
  have zero : u*(L:ℤ)*d=0 := by linear_combination e₀-e₁
  have nz : u*(L:ℤ)≠0 := mul_ne_zero un (by exact_mod_cast Nat.ne_of_gt lp)
  exact_mod_cast (mul_eq_zero.mp zero).resolve_left nz

private def interpolate (i j l : ℕ) (x y : ℕ) : ℤ :=
  ((j:ℤ)-l)*x+((l:ℤ)-i)*y

private def slope (i j l : ℕ) (x y z : ℕ) : ℤ :=
  interpolate i j l x y - ((j:ℤ)-i)*z

/-- Two slots in a nonconstant word over a cap always have a third slot
whose label lies off their affine line. -/
private theorem nonzero_slot {k : ℕ} (hk : 2≤k) (C : Finset ℕ) (cap : APFree k C)
    (c : ℕ → ℕ) (inside : ∀ l<k, c l∈C) (mixed : ∃ l<k, c l≠c 0)
    {i j : ℕ} (ne : i≠j) : ∃ l<k, slope i j l (c i) (c j) (c l)≠0 := by
  by_contra! flat
  have w : (j:ℤ)-i≠0 := by omega
  have eqn (l : ℕ) (hl : l<k) := flat l hl
  have same := Erdos142SumsetModel.first_equal hk cap c inside (by
    intro l hl
    have e₀ := eqn l (by omega)
    have e₁ := eqn (l+1) (by omega)
    have e₂ := eqn (l+2) hl
    unfold slope interpolate at e₀ e₁ e₂
    push_cast at e₀ e₁ e₂
    have zero : ((j:ℤ)-i)*((c l:ℤ)+c (l+2)-2*c (l+1))=0 := by
      linear_combination -e₀-e₂+2*e₁
    have := (mul_eq_zero.mp zero).resolve_left w
    omega)
  obtain ⟨l,hl,different⟩ := mixed
  have e₀ := eqn 0 (by omega)
  have e₁ := eqn 1 (by omega)
  have e := eqn l hl
  unfold slope interpolate at e₀ e₁ e
  rw [←same] at e₁
  have agree : (c i:ℤ)=c j := by push_cast at e₀ e₁; linear_combination e₀-e₁
  have zero : ((j:ℤ)-i)*((c l:ℤ)-c 0)=0 := by
    push_cast at e₀
    rw [agree] at e₀ e
    linear_combination e₀-e
  have := (mul_eq_zero.mp zero).resolve_left w
  omega

/-- Uniformly in the two sites and their source labels, a mixed progression
through them is possible for at most k³|C| r_k(H) of H periods. -/
theorem pair_periods {k : ℕ} (hk : 3≤k) (C : Finset ℕ) (capC : APFree k C)
    (A : ℕ → Finset ℕ) (caps : ∀ c∈C, APFree k (A c)) (b L H : ℕ) (lp : 0<L)
    (e : Mark × Mark) :
    ((range H).filter (fun t => Active k C A (b+L*t) e)).card≤k^3*C.card*r k H := by
  classical
  let configs := ((range k ×ˢ range k) ×ˢ range k) ×ˢ C
  let test (p : ((ℕ×ℕ)×ℕ)×ℕ) := by
    let i := p.1.1.1
    let j := p.1.1.2
    let l := p.1.2
    let u := slope i j l e.1.2 e.2.2 p.2
    exact if i≠j ∧ u≠0 then hits H b L (A p.2) ((j:ℤ)-i)
      (interpolate i j l e.1.1 e.2.1) u else ∅
  have size (p) (hp : p∈configs) : (test p).card≤r k H := by
    dsimp only [test]
    split_ifs with good
    · exact hits_bound (by omega) H b L lp _ (caps _ (mem_product.mp hp).2) _ _ _
        (by have := good.1; omega) good.2
    · simp
  have sub : (range H).filter (fun t => Active k C A (b+L*t) e) ⊆ configs.biUnion test := by
    intro t ht
    obtain ⟨inT,m,⟨sites,mix,a,d,_,row⟩,i,hi,j,hj,ne,ei,ej⟩ := mem_filter.mp ht
    obtain ⟨l,hl,nz⟩ := nonzero_slot (by omega) C capC (fun s => (m s).2)
      (fun s hs => (sites s hs).1) mix ne
    have hi' := row i hi
    have hj' := row j hj
    have hl' := row l hl
    let p := (((i,j),l),(m l).2)
    have hp : p∈configs := mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr hi,mem_range.mpr hj⟩,mem_range.mpr hl⟩,(sites _ hl).1⟩
    apply mem_biUnion.mpr ⟨p,hp,?_⟩
    dsimp [p,test]
    rw [←ei,←ej,ite_eq_left ⟨ne,nz⟩]
    refine mem_filter.mpr ⟨inT,(m l).1,(sites l hl).2,?_⟩
    unfold location at hi' hj' hl'
    zify at hi' hj' hl'
    unfold slope interpolate
    linear_combination ((j:ℤ)-i)*hl' - ((j:ℤ)-l)*hi' - ((l:ℤ)-i)*hj'
  calc
    _ ≤ (configs.biUnion test).card := card_le_card sub
    _ ≤ ∑ p∈configs, (test p).card := card_biUnion_le
    _ ≤ ∑ _∈configs, r k H := sum_le_sum size
    _ = _ := by simp [configs,pow_succ,Nat.mul_assoc]

/-- Erase one designated marked site of each pair witnessed at this period.
An erased mark is charged just once even when it lies in several pairs. -/
def eraseAt (k : ℕ) (C : Finset ℕ) (A : ℕ → Finset ℕ)
    (E : Finset (Mark × Mark)) (q : ℕ) : Finset Mark :=
  (E.filter (Active k C A q)).image Prod.fst

theorem erasure_budget {k : ℕ} (hk : 3≤k) (C : Finset ℕ) (capC : APFree k C)
    (A : ℕ → Finset ℕ) (caps : ∀ c∈C, APFree k (A c)) (E : Finset (Mark × Mark))
    (b L H : ℕ) (lp : 0<L) :
    (∑ t∈range H, (eraseAt k C A E (b+L*t)).card)≤E.card*(k^3*C.card*r k H) := by
  classical
  calc
    _ ≤ ∑ t∈range H, (E.filter (Active k C A (b+L*t))).card := sum_le_sum (fun _ _ => card_image_le)
    _ = ∑ e∈E, ((range H).filter (fun t => Active k C A (b+L*t) e)).card := by
      simp only [card_filter]; exact sum_comm
    _ ≤ ∑ _∈E, k^3*C.card*r k H := sum_le_sum (fun e _ => pair_periods hk C capC A caps b L H lp e)
    _ = _ := by simp

theorem misses_pairs {k q : ℕ} {C : Finset ℕ} {A : ℕ → Finset ℕ} {E : Finset (Mark × Mark)}
    {m : ℕ → Mark} (row : Mixed k C A q m) (kept : ∀ i<k, m i∉eraseAt k C A E q) :
    ∀ e∈E, ¬HasPair k m e := by
  intro e he pair
  have active : Active k C A q e := ⟨m,row,pair⟩
  obtain ⟨i,hi,_,_,_,atI,_⟩ := pair
  apply kept i hi
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,active⟩,atI.symm⟩

/-- A block of candidate marks may use different original caps on different
labels, and a different exceptional deletion set at each period. If every
other mixed progression uses a listed pair, their total cost is controlled
by the short-window extremum. -/
theorem packing {k : ℕ} (hk : 3≤k) (C : Finset ℕ) (capC : APFree k C)
    (A : ℕ → Finset ℕ) (caps : ∀ c∈C, APFree k (A c)) (S : Finset Mark)
    (sites : ∀ m∈S, m.2∈C ∧ m.1∈A m.2) (E : Finset (Mark × Mark))
    (b L H W : ℕ) (lp : 0<L) (Z : ℕ → Finset Mark)
    (fit : ∀ t<H, ∀ m∈S, location (b+L*t) m<W)
    (injective : ∀ t<H, Set.InjOn (location (b+L*t)) (S : Set Mark))
    (cover : ∀ t<H, ∀ m, Mixed k C A (b+L*t) m → (∀ i<k, m i∈S\Z t) → ∃ e∈E, HasPair k m e) :
    H*S.card≤H*r k W + (∑ t∈range H, (Z t).card) + E.card*(k^3*C.card*r k H) := by
  classical
  have per (t : ℕ) (ht : t∈range H) : S.card≤r k W+(Z t).card+(eraseAt k C A E (b+L*t)).card := by
    have lt := mem_range.mp ht
    let q := b+L*t
    let B := (S\Z t)\eraseAt k C A E q
    let U := B.image (location q)
    have sub : B⊆S := sdiff_subset.trans sdiff_subset
    have bounded : U⊆range W := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (fit t lt m (sub hm))
    have free : APFree k U := by
      intro a d line
      by_contra positive
      have pick (i : ℕ) : ∃ m : Mark, i<k → m∈B ∧ location q m=a+i*d := by
        by_cases hi : i<k
        · obtain ⟨m,hm,eq⟩ := mem_image.mp (line i hi)
          exact ⟨m,fun _ => ⟨hm,eq⟩⟩
        · exact ⟨(0,0),fun h => (hi h).elim⟩
      choose m hm using pick
      have origin (i : ℕ) (hi : i<k) := sites (m i) (sub (hm i hi).1)
      by_cases mix : ∃ i<k, (m i).2≠(m 0).2
      · have mixed : Mixed k C A q m := ⟨origin,mix,a,d,Nat.pos_of_ne_zero positive,
          fun i hi => (hm i hi).2⟩
        obtain ⟨e,he,hpair⟩ := cover t lt m mixed (fun i hi => (mem_sdiff.mp (hm i hi).1).1)
        exact misses_pairs mixed (fun i hi => (mem_sdiff.mp (hm i hi).1).2) e he hpair
      · push Not at mix
        apply positive
        have init := (hm 0 (by omega)).2
        simp only [location,zero_mul,add_zero] at init
        apply caps _ (origin 0 (by omega)).1 (m 0).1 d
        intro i hi
        have eq := (hm i hi).2
        simp only [location,mix i hi] at eq
        have x : (m 0).1+i*d=(m i).1 := by omega
        rw [x,←mix i hi]
        exact (origin i hi).2
    have count := le_r bounded free
    have sz : U.card=B.card := card_image_of_injOn ((injective t lt).mono sub)
    have paid := card_le_card_sdiff_add_card (s:=S) (t:=Z t)
    have other := card_le_card_sdiff_add_card (s:=S\Z t) (t:=eraseAt k C A E q)
    change (S\Z t).card≤B.card+(eraseAt k C A E q).card at other
    dsimp only [q] at other
    omega
  have total := sum_le_sum per
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at total
  exact total.trans (Nat.add_le_add_left (erasure_budget hk C capC A caps E b L H lp) _)

end Erdos142General.PairPeriods
