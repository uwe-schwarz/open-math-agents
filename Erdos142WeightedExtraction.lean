import Erdos142SparseExtraction
import Erdos142SparseGreedy

/-! Sparse extraction for a fractional site distribution on an ordinary
integer interval. Coordinate-by-coordinate rounding is exact for the
multilinear expected progression count. -/
namespace Erdos142WeightedExtraction
open Finset Erdos142SparseGreedy Erdos142General Erdos142DirectionSupport
open scoped Classical

private theorem round_coords {V : Type*} [DecidableEq V] (S : Finset V)
    (L : (V→ℝ)→ℝ)
    (affine : ∀p v,L p=(1-p v)*L (Function.update p v 0)+p v*L (Function.update p v 1))
    (p : V→ℝ) (dom : ∀v,0≤p v ∧ p v≤1) :
    ∃q : V→ℝ, L p≤L q ∧ (∀v∈S,q v=0 ∨ q v=1) ∧ ∀v∉S,q v=p v := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,by simp,by simp⟩
  | @insert v S hv ih =>
    have step : ∃b : ℝ,(b=0 ∨ b=1) ∧ L p≤L (Function.update p v b) := by
      have eqn := affine p v
      let a := L (Function.update p v 0)
      let b := L (Function.update p v 1)
      change L p=(1-p v)*a+p v*b at eqn
      rcases le_total a b with up|down
      · exact ⟨1,Or.inr rfl,by dsimp [b] at *; nlinarith only [eqn,mul_nonneg (sub_nonneg.mpr (dom v).2) (sub_nonneg.mpr up)]⟩
      · exact ⟨0,Or.inl rfl,by dsimp [a] at *; nlinarith only [eqn,mul_nonneg (dom v).1 (sub_nonneg.mpr down)]⟩
    obtain ⟨b,hb,gain⟩ := step
    let u := Function.update p v b
    have bounds (x) : 0≤u x ∧ u x≤1 := by
      by_cases h : x=v
      · subst x; rcases hb with rfl|rfl <;> simp [u]
      · simpa [u,h] using dom x
    obtain ⟨q,better,rounded,old⟩ := ih u bounds
    refine ⟨q,gain.trans better,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · rw [old x hv]; simpa [u] using hb
      · exact rounded x h
    · intro x hx
      rw [old x (fun mem=>hx (mem_insert_of_mem mem))]
      have ne : x≠v := fun e=>hx (mem_insert.mpr (Or.inl e))
      exact Function.update_of_ne ne _ _

private theorem affine_prod {V : Type*} [DecidableEq V] (S : Finset V) (p : V→ℝ) (v : V) :
    (∏x∈S,p x)=(1-p v)*(∏x∈S,Function.update p v 0 x)+p v*(∏x∈S,Function.update p v 1 x) := by
  classical
  by_cases h : v∈S
  · rw [prod_update_of_mem h,prod_update_of_mem h]
    simpa using prod_eq_mul_prod_sdiff_singleton_of_mem h (f:=p)
  · rw [prod_update_of_notMem h,prod_update_of_notMem h]; ring

/-- Binary rounding for arbitrary finite hypergraphs with one common
penalty D on the ordinary (unweighted) number of retained edges. -/
theorem round {V E : Type*} [DecidableEq V] [DecidableEq E]
    (S : Finset V) (H : Finset E) (sites : E→Finset V) (fit : ∀e∈H,sites e⊆S)
    (D : ℝ) (p : V→ℝ) (dom : ∀v,0≤p v ∧ p v≤1) :
    ∃B⊆S,D*(∑v∈S,p v)-(∑e∈H,∏v∈sites e,p v)≤
      D*B.card-(H.filter (fun e=>sites e⊆B)).card := by
  classical
  let L (p : V→ℝ) := D*(∑v∈S,p v)-(∑e∈H,∏v∈sites e,p v)
  have affine (p : V→ℝ) (v : V) : L p=(1-p v)*L (Function.update p v 0)+p v*L (Function.update p v 1) := by
    have sitesEq := sum_congr (s₁:=H) rfl (fun e _=>affine_prod (sites e) p v)
    have vertices := sum_congr (s₁:=S) rfl (fun z _=>affine_prod {z} p v)
    simp only [prod_singleton,sum_add_distrib,←mul_sum] at sitesEq vertices
    dsimp [L]; rw [sitesEq,vertices]; ring
  obtain ⟨q,gain,snap,_⟩ := round_coords S L affine p dom
  let B := S.filter (fun z=>q z=1)
  have value (z) (hz : z∈S) : q z=if z∈B then 1 else 0 := by
    rcases snap z hz with h|h <;> simp [B,h,hz]
  have num : (∑z∈S,q z)=(B.card:ℝ) := by
    calc
      _ = ∑z∈S,if z∈B then (1:ℝ) else 0 := sum_congr rfl value
      _ = _ := by simp [inter_eq_right.mpr (show B⊆S from filter_subset _ _)]
  have edge (e) (he : e∈H) : (∏v∈sites e,q v)=if sites e⊆B then 1 else 0 := by
    by_cases sub : sites e⊆B
    · rw [ite_eq_left sub]; apply prod_eq_one; intro z hz
      exact (mem_filter.mp (sub hz)).2
    · rw [ite_eq_right sub]
      obtain ⟨v,hv,miss⟩ := not_subset.mp sub
      exact prod_eq_zero hv (by rw [value v (fit e he hv),ite_eq_right miss])
  have cnt : (∑e∈H,∏v∈sites e,q v)=((H.filter (fun e=>sites e⊆B)).card:ℝ) := by
    calc
      _ = ∑e∈H,if sites e⊆B then (1:ℝ) else 0 := sum_congr rfl edge
      _ = _ := by simp
  refine ⟨B,filter_subset _ _,?_⟩
  simpa only [L,num,cnt] using gain

/-- Sparse extraction applies to arbitrary fractional site masses. -/
theorem weighted {k N D : ℕ} (hk : 2≤k) (pos : 0<D) (p : ℕ→ℝ)
    (dom : ∀v,0≤p v ∧ p v≤1)
    (budget : 2*(∑e∈progressions k N (range N),∏v∈terms k e.1 e.2,p v)≤
      (D:ℝ)*(∑v∈range N,p v)) :
    7*(∑v∈range N,p v)*r k D≤256*(D:ℝ)*r k N := by
  classical
  let H := progressions k N (range N)
  let sites (e : ℕ×ℕ) := terms k e.1 e.2
  have fit (e) (he : e∈H) : sites e⊆range N := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp he).2.2 j hj
  obtain ⟨B,sub,gain⟩ := round (range N) H sites fit D p dom
  have eqn : H.filter (fun e=>sites e⊆B)=progressions k N B := by
    ext e
    simp only [H,progressions,mem_filter]
    constructor
    · rintro ⟨⟨h,hd,_⟩,incl⟩
      exact ⟨h,hd,fun j hj=>incl (mem_image.mpr ⟨j,hj,rfl⟩)⟩
    · rintro ⟨h,hd,all⟩
      refine ⟨⟨h,hd,fun j hj=>sub (all j hj)⟩,?_⟩
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact all j hj
  rw [eqn] at gain
  let mass := ∑v∈range N,p v
  let edges := ∑e∈H,∏v∈sites e,p v
  change 2*edges≤(D:ℝ)*mass at budget
  change (D:ℝ)*mass-edges≤(D:ℝ)*B.card-(progressions k N B).card at gain
  have nn : 0 ≤ mass := sum_nonneg (fun v _=>(dom v).1)
  have dp : (0:ℝ)<D := by exact_mod_cast pos
  have count : (progressions k N B).card≤D*B.card := by
    exact_mod_cast (show ((progressions k N B).card:ℝ)≤(D:ℝ)*B.card by
      nlinarith only [gain,budget,mul_nonneg dp.le nn])
  have lower : mass≤2*B.card := by
    have h : (D:ℝ)*mass≤(D:ℝ)*(2*B.card) := by
      nlinarith only [gain,budget,Nat.cast_nonneg (α:=ℝ) (progressions k N B).card]
    exact (mul_le_mul_iff_right₀ dp).mp h
  obtain ⟨W,ws,cap,sz⟩ := Erdos142SparseExtraction.extract hk pos B sub count
  have w := sz.trans (Nat.mul_le_mul_left _ (le_r (ws.trans sub) cap))
  have estimate : 7*(B.card:ℝ)*r k D≤128*(D:ℝ)*r k N := by exact_mod_cast w
  change 7*mass*r k D≤_
  nlinarith only [estimate,mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℝ) (r k D))]
end Erdos142WeightedExtraction
