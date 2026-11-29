import Erdos142FoldTransfer
import Erdos142ResonantColumns
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Binary colorings that lift sets from an odd period to twice that period. -/
namespace Erdos142General.ParityLift

open Finset Erdos142General.Folds

variable {d k : ℕ}

/-- The colors on a nonconstant progression cannot be constant in each parity class. -/
def Breaks (k : ℕ) (B : Finset (ZMod d)) (c : ZMod d → ZMod 2) : Prop :=
  ∀ a s : ZMod d, (∀ i < k, a+(i:ZMod d)*s∈B) →
    (∀ i, i+2<k → c (a+(i:ZMod d)*s)=c (a+((i+2:ℕ):ZMod d)*s)) → s=0

section Tagged

variable {t : ℕ} (e : ZMod (t*d) ≃+* ZMod t × ZMod d)

/-- Choose one lift at each member of B using its tag in the first coordinate. -/
noncomputable def lift (B : Finset (ZMod d)) (c : ZMod d → ZMod t) :=
  B.image (fun x => e.symm (c x,x))

theorem mem_lift {B : Finset (ZMod d)} {c : ZMod d → ZMod t} {z : ZMod (t*d)} :
    z∈lift e B c ↔ (e z).2∈B ∧ (e z).1=c (e z).2 := by
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using hx
  · rintro ⟨hx,hc⟩
    apply mem_image.mpr
    exact ⟨_,hx,e.injective (by simp [← hc])⟩

@[simp] theorem card_lift (B : Finset (ZMod d)) (c : ZMod d → ZMod t) :
    (lift e B c).card=B.card := by
  apply card_image_of_injective
  intro x y h
  exact congrArg Prod.snd (e.symm.injective h)

end Tagged

variable (e : ZMod (2*d) ≃+* ZMod 2 × ZMod d)

private theorem binary_line {f : ℕ → ZMod 2}
    (rep : ∀ i, i+2<k → f i=f (i+2)) :
    ∀ i, i<k → f i=f 0+(i:ZMod 2)*(f 1-f 0) := by
  refine Nat.twoStepInduction (by simp) (by simp) ?_
  intro i hi _ hik
  rw [← rep i hik, hi (by omega)]
  simp [Nat.cast_add,show (2:ZMod 2)=0 by decide]

theorem free_lift_iff (hk : 2≤k) (B : Finset (ZMod d)) (c : ZMod d → ZMod 2) :
    Free k (lift e B c) ↔ Breaks k B c := by
  constructor
  · intro h a s sites rep
    let f (i : ℕ) := c (a+(i:ZMod d)*s)
    let x := e.symm (f 0,a)
    let t := e.symm (f 1-f 0,s)
    have ht : t=0 := by
      apply h x t
      intro i hi
      apply (mem_lift e).mpr
      simpa [x,t,f] using And.intro (sites i hi) (binary_line (f:=f) rep i hi).symm
    simpa [t] using congrArg (fun z => (e z).2) ht
  · intro h a t sites
    have terms (i : ℕ) (hi : i<k) :
        (e a).2+(i:ZMod d)*(e t).2∈B ∧
        (e a).1+(i:ZMod 2)*(e t).1=c ((e a).2+(i:ZMod d)*(e t).2) := by
      simpa using (mem_lift e).mp (sites i hi)
    have st : (e t).2=0 := by
      apply h (e a).2 _ (fun i hi => (terms i hi).1)
      intro i hi
      rw [← (terms i (by omega)).2,← (terms (i+2) hi).2]
      simp [Nat.cast_add,show (2:ZMod 2)=0 by decide]
    have h0 := (terms 0 (by omega)).2
    have h1 := (terms 1 (by omega)).2
    simp [st] at h0 h1
    apply e.injective
    apply Prod.ext
    · simpa [h0] using h1
    · simpa using st

theorem projection_inj {A : Finset (ZMod (2*d))} (h : Free k A) :
    Set.InjOn (fun z => (e z).2) (A : Set (ZMod (2*d))) := by
  intro x hx y hy he
  have zero := h x (y-x) (by
    intro i _
    have binary : ∀ u : ZMod 2, u=0 ∨ u=1 := by decide
    rcases binary (i:ZMod 2) with hz|ho
    · have eq : x+(i:ZMod (2*d))*(y-x)=x := by
        apply e.injective
        apply Prod.ext <;> simp [hz,he]
      exact eq.symm ▸ hx
    · have eq : x+(i:ZMod (2*d))*(y-x)=y := by
        apply e.injective
        apply Prod.ext <;> simp [ho,he]
      exact eq.symm ▸ hy)
  exact (sub_eq_zero.mp zero).symm

theorem exists_lift {A : Finset (ZMod (2*d))} (h : Free k A) :
    ∃ (B : Finset (ZMod d)) (c : ZMod d → ZMod 2), A=lift e B c ∧ B.card=A.card := by
  classical
  let proj (z : ZMod (2*d)) := (e z).2
  let B := A.image proj
  have witness (x : ZMod d) (hx : x∈B) : ∃ z∈A, proj z=x := mem_image.mp hx
  let c (x : ZMod d) := if hx : x∈B then (e (witness x hx).choose).1 else 0
  have choiceColor {z : ZMod (2*d)} (hz : z∈A) : c (proj z)=(e z).1 := by
    have hx : proj z∈B := mem_image_of_mem _ hz
    rw [show c (proj z)=(e (witness _ hx).choose).1 by simp [c,hx]]
    rw [projection_inj e h (witness _ hx).choose_spec.1 hz (witness _ hx).choose_spec.2]
  refine ⟨B,c,?_,card_image_of_injOn (projection_inj e h)⟩
  ext z
  constructor
  · exact fun hz => (mem_lift e).mpr ⟨mem_image_of_mem proj hz,(choiceColor hz).symm⟩
  · intro hz
    obtain ⟨hb,hc⟩ := (mem_lift e).mp hz
    obtain ⟨w,hw,he⟩ := witness _ hb
    have eql : w=z := e.injective (Prod.ext ((choiceColor hw).symm.trans ((congrArg c he).trans hc.symm)) he)
    simpa [← eql] using hw

/-- An edge joins the endpoints of a nonconstant triple whose midpoint belongs to B. -/
def midpointGraph (B : Finset (ZMod d)) : SimpleGraph (ZMod d) where
  Adj x z := x∈B ∧ z∈B ∧ x≠z ∧ ∃ y∈B, x+z=y+y
  symm := ⟨by
    rintro x z ⟨hx,hz,hne,y,hy,he⟩
    exact ⟨hz,hx,hne.symm,y,hy,(add_comm ..).trans he⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

theorem bipartite_iff (cop : Nat.Coprime 2 d) (B : Finset (ZMod d)) :
    (midpointGraph B).IsBipartite ↔ ∃ c : ZMod d → ZMod 2, Breaks 3 B c := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun x => c x,fun a s mem rep => ?_⟩
    by_contra hn
    have unit : IsUnit (2:ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr cop
    have ends : a≠a+2*s := by
      intro he
      apply hn
      apply unit.mul_right_inj.mp
      linear_combination -he
    have edge : (midpointGraph B).Adj a (a+2*s) :=
      ⟨by simpa using mem 0 (by decide),by simpa using mem 2 (by decide),ends,
        a+s,by simpa using mem 1 (by decide),by ring⟩
    apply c.valid edge
    have bad := rep 0 (by decide)
    simp at bad
    exact bad
  · rintro ⟨c,h⟩
    apply Nonempty.intro
    refine SimpleGraph.Coloring.mk c ?_
    rintro x z ⟨hx,hz,hne,y,hy,he⟩ eq
    have mid : x+(y-x)=y := by abel
    have last : x+2*(y-x)=z := by linear_combination -he
    have zero : y-x=0 := by
      apply h x (y-x)
      · intro i hi
        interval_cases i <;> simpa [mid,last] 
      · intro i hi
        have : i=0 := by omega
        change (c x : ZMod 2)=c z at eq
        simpa [this,last] using eq
    exact hne (by simpa [zero] using last)

theorem boundedFree {p D : ℕ} [NeZero p] {A : Finset (ZMod p)} (h : Free k A)
    (small : D<p) : Periodic.CyclicFree k D p A := by
  intro a t ht terms
  have hz := h a (t:ZMod p) (by simpa [Nat.cast_mul] using terms)
  have hv := congrArg ZMod.val hz
  simpa [ZMod.val_natCast_of_lt (lt_of_le_of_lt ht small)] using hv

/-- Every bipartite midpoint graph supplies an explicit admissible period 2d. -/
theorem density_of_bipartite [NeZero d] (cop : Nat.Coprime 2 d) (B : Finset (ZMod d))
    (h : (midpointGraph B).IsBipartite) : (B.card:ℝ)/(2*d)≤Periodic.rho 3 d := by
  let iso := ZMod.chineseRemainder cop
  obtain ⟨c,hc⟩ := (bipartite_iff cop B).mp h
  have p : 0<d := NeZero.pos d
  have H := Periodic.of_period (by omega : 0<2*d)
    (boundedFree ((free_lift_iff iso (by decide : 2≤3) B c).mpr hc) (by omega : d<2*d))
  simpa using H

private theorem fullFree {p : ℕ} [NeZero p] {A : Finset (ZMod p)} :
    Periodic.CyclicFree k (p-1) p A ↔ Free k A := by
  constructor
  · intro h a s sites
    have h0 := h a s.val (by have := ZMod.val_lt s; omega) (by
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using sites)
    calc
      s = (s.val:ZMod p) := (ZMod.natCast_zmod_val s).symm
      _ = 0 := by rw [h0,Nat.cast_zero]
  · intro h
    exact boundedFree h (by have := NeZero.pos p; omega)

/-- The full cyclic extremum at twice an odd modulus is the largest bipartite
midpoint graph supported at the original modulus. -/
theorem doubled_max_iff [NeZero d] (cop : Nat.Coprime 2 d) (m : ℕ) :
    m≤Erdos142ResonantColumns.cyclicMaximum 3 (2*d) ↔
      ∃ B : Finset (ZMod d), m≤B.card ∧ (midpointGraph B).IsBipartite := by
  classical
  let e := ZMod.chineseRemainder cop
  let fam := (univ : Finset (ZMod (2*d))).powerset.filter (Periodic.CyclicFree 3 (2*d-1) (2*d))
  have hn : fam.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun a t _ h =>
    (notMem_empty _ (h 0 (by decide))).elim⟩⟩
  constructor
  · intro bound
    obtain ⟨A,hA,top⟩ := fam.exists_max_image card hn
    have h := fullFree.mp (mem_filter.mp hA).2
    obtain ⟨B,c,eq,hsize⟩ := exists_lift e h
    refine ⟨B,?_,(bipartite_iff cop B).mpr ⟨c,(free_lift_iff e (by decide) B c).mp (eq ▸ h)⟩⟩
    rw [hsize]
    exact bound.trans (Finset.sup_le top)
  · rintro ⟨B,bound,hb⟩
    obtain ⟨c,hc⟩ := (bipartite_iff cop B).mp hb
    have member : lift e B c∈fam := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      fullFree.mpr ((free_lift_iff e (by decide) B c).mpr hc)⟩
    change m≤fam.sup card
    exact bound.trans (by simpa only [card_lift] using le_sup (f:=card) member)

/-- Above the density threshold, every surviving subset carries an odd closed
walk of midpoint edges, including its midpoint witnesses inside that subset. -/
theorem odd_walk_of_density [NeZero d] (cop : Nat.Coprime 2 d) (B : Finset (ZMod d))
    (drop : 2*d*Periodic.rho 3 d<B.card) :
    ∃ (x : ZMod d) (w : (midpointGraph B).Walk x x), Odd w.length := by
  by_contra! even
  have bip : (midpointGraph B).IsBipartite :=
    SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
      even
  have pd : 0<d := NeZero.pos d
  have hd : 0<(2*(d:ℝ)) := by positivity
  have le := (div_le_iff₀ hd).mp (density_of_bipartite cop B bip)
  linarith

end Erdos142General.ParityLift
