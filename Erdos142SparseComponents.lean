import Erdos142SparseExtraction
import Erdos142SumsetModel

/-! Peeling high-incidence sites from a sparse progression hypergraph. -/
namespace Erdos142SparseComponents
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical Pointwise

/-- Vertex incidence, with each ascending progression counted once. -/
def visits (k : ℕ) (w : ℕ × ℕ) (x : ℕ) : Prop := ∃ j∈range k, w.1+j*w.2=x

instance (k : ℕ) (w : ℕ × ℕ) (x : ℕ) : Decidable (visits k w x) :=
  inferInstanceAs (Decidable (∃ j∈range k, w.1+j*w.2=x))

def degree (k N : ℕ) (B : Finset ℕ) (x : ℕ) :=
  ((progressions k N B).filter fun w => visits k w x).card

theorem erase_count (k N : ℕ) (B : Finset ℕ) (x : ℕ) :
    (progressions k N (B.erase x)).card + degree k N B x = (progressions k N B).card := by
  classical
  have eqn : progressions k N (B.erase x) =
      (progressions k N B).filter (fun w => ¬visits k w x) := by
    ext w
    simp only [progressions, mem_filter, mem_erase, visits, not_exists, not_and]
    constructor
    · rintro ⟨fit,pos,terms⟩
      exact ⟨⟨fit,pos,fun j hj => (terms j hj).2⟩,fun j hj => (terms j hj).1⟩
    · rintro ⟨⟨fit,pos,terms⟩,miss⟩
      exact ⟨fit,pos,fun j hj => ⟨miss j hj,terms j hj⟩⟩
  rw [eqn,degree,add_comm]
  exact card_filter_add_card_filter_not ..

private theorem drop_starts {k N : ℕ} (hk : 2≤k) (B : Finset ℕ) (fit : B⊆range N) :
    ∃ A⊆B, APFree k A ∧ B.card≤A.card+(progressions k N B).card := by
  let E := progressions k N B
  let A := B \ E.image Prod.fst
  refine ⟨A,sdiff_subset,?_,?_⟩
  · intro a d hit
    by_contra! pos
    have all (j) (hj : j<k) := (mem_sdiff.mp (hit j hj)).1
    have start : a∈A := by simpa using hit 0 (by omega)
    have end₁ : a+d<N := mem_range.mp (fit (by simpa using all 1 (by omega)))
    have edge : (a,d)∈E := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega,fun j hj => all j (mem_range.mp hj)⟩
    exact (mem_sdiff.mp start).2 (mem_image.mpr ⟨_,edge,rfl⟩)
  · exact (card_le_card_sdiff_add_card (s:=B) (t:=E.image Prod.fst)).trans
      (Nat.add_le_add_left card_image_le _)

/-- Remove sites of degree greater than t until every surviving site has
degree at most t. Each deletion saves at least t over the one-per-edge cap
bound. For t=1 the remaining progression edges are vertex-disjoint. -/
theorem peel {k N : ℕ} (hk : 2≤k) (t : ℕ) (B : Finset ℕ) (fit : B⊆range N) :
    ∃ W⊆B, (∀ x∈W, degree k N W x≤t) ∧ ∃ A⊆W, APFree k A ∧
      B.card+t*(B.card-W.card)≤A.card+(progressions k N B).card := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : ∀x∈B, degree k N B x≤t
    · obtain ⟨A,sub,free,sz⟩ := drop_starts hk B fit
      exact ⟨B,Subset.rfl,h,A,sub,free,by simpa using sz⟩
    · push Not at h
      obtain ⟨x,hx,high⟩ := h
      obtain ⟨W,sub,cap,A,AW,free,bound⟩ :=
        ih (B.erase x) (erase_ssubset hx) ((erase_subset ..).trans fit)
      refine ⟨W,sub.trans (erase_subset ..),cap,A,AW,free,?_⟩
      have sz := card_erase_add_one hx
      have inside := card_le_card sub
      have pieces : B.card-W.card=((B.erase x).card-W.card)+1 := by omega
      rw [pieces,Nat.mul_add_one]
      have count := erase_count k N B x
      omega

/-- The number of sites needed to reduce to vertex-disjoint progressions is
at most the excess of the edge count over the unavoidable |B|−r(k,N). -/
theorem disjoint_remainder {k N : ℕ} (hk : 2≤k) (B : Finset ℕ) (fit : B⊆range N) :
    ∃ W⊆B, (∀ x∈W, degree k N W x≤1) ∧
      B.card+(B.card-W.card)≤r k N+(progressions k N B).card := by
  obtain ⟨W,sub,cap,A,AW,free,sz⟩ := peel hk 1 B fit
  simp only [one_mul] at sz
  exact ⟨W,sub,cap,sz.trans (Nat.add_le_add_right (le_r (AW.trans (sub.trans fit)) free) _)⟩

/-- A locally sparse portion of a leaf cannot occupy a small-sumset chart
with many sites. The ambient chart may itself contain many progressions. -/
theorem chart_bound {k N m : ℕ} (hk : 3≤k) (hm : 0 < m)
    (B X : Finset ℕ) (fit : B⊆range N) (chart : B⊆X)
    (budget : (progressions k N B).card ≤ m*B.card) :
    7*B.card*r k m≤256*m*r k (32*(X+X).card) := by
  obtain ⟨A,AB,free,fin⟩ := Erdos142SparseExtraction.extract (by omega) hm B fit budget
  have localCap := Erdos142SumsetModel.localized hk A X free
  rw [inter_eq_left.mpr (AB.trans chart)] at localCap
  exact fin.trans <| (Nat.mul_le_mul_left (128*m) localCap).trans_eq (by ring)

end Erdos142SparseComponents
