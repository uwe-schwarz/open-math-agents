import Erdos142ExternalDeficit

/-! A finite width selection preserving a constant proportion of endpoint
points around every midpoint in a smaller cell. -/
noncomputable section
namespace Erdos142ReferencePlateau
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private def widen (U Z : Finset G) : ℕ→Finset G
  | 0 => U
  | n+1 => widen U Z n+Z

omit [Fintype G] in
private theorem reflected (U Z : Finset G) (c : G)
    (same : ∀x∈U,c+c-x∈U) (sym : ∀z∈Z,-z∈Z) (j : ℕ) :
    ∀x∈widen U Z j,c+c-x∈widen U Z j := by
  induction j with
  | zero => exact same
  | succ j ih =>
    intro x hx
    obtain ⟨u,hu,z,hz,rfl⟩ := mem_add.mp hx
    exact (show c+c-(u+z)=(c+c-u)+(-z) by abel) ▸ add_mem_add (ih u hu) (sym z hz)

/-- A symmetric base and a symmetric set of allowed displacements. After m
steps one must encounter a layer growing by at most a factor two. -/
theorem choose (U Z C : Finset G) (c : G) (cu : c∈U) (z0 : 0∈Z)
    (same : ∀x∈U,c+c-x∈U) (sym : ∀z∈Z,-z∈Z) (near : ∀y∈C,y-c∈Z ∧ (y-c)+(y-c)∈Z)
    {m : ℕ} (mp : 0< m) (big : Fintype.card G≤2^m*U.card) :
    ∃U₀ V : Finset G,V⊆U₀ ∧ C⊆U₀ ∧ U.card≤V.card ∧ U₀.card≤2*V.card ∧
      U₀⊆(fun X : Finset G=>X+Z)^[m] U ∧ ∀y∈C,∀x∈V,y+y-x∈U₀ := by
  have step (j) : widen U Z j⊆widen U Z (j+1) := by
    intro x hx; simpa [widen] using add_mem_add hx z0
  have mono : Monotone (widen U Z) := monotone_nat_of_le_succ step
  have layer : ∃j< m,(widen U Z (j+1)).card≤2*(widen U Z j).card := by
    by_contra! grow
    have powb (j : ℕ) (hj : j< m) : 2^(j+1)*U.card<(widen U Z (j+1)).card := by
      induction j with
      | zero => simpa [widen,Nat.pow_one] using grow 0 mp
      | succ j ih =>
        have u := Nat.mul_le_mul_left 2 (ih (by omega)).le
        simpa only [pow_succ',Nat.mul_assoc] using u.trans_lt (grow _ hj)
    have top := powb (m-1) (by omega)
    rw [Nat.sub_add_cancel mp] at top
    exact (big.trans_lt top).not_ge (card_le_univ _)
  obtain ⟨j,jm,good⟩ := layer
  have sub : U⊆widen U Z j := mono (Nat.zero_le _)
  have iter (i : ℕ) : (fun X : Finset G=>X+Z)^[i] U=widen U Z i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
  refine ⟨widen U Z (j+1),widen U Z j,step _,?_,card_le_card sub,good,by rw [iter]; exact mono jm,?_⟩
  · intro y hy
    simpa [widen] using add_mem_add (sub cu) (near y hy).1
  · intro y hy x hx
    have part := add_mem_add (reflected U Z c same sym j x hx) (near y hy).2
    exact (show y+y-x=(c+c-x)+((y-c)+(y-c)) by abel) ▸ part

end Erdos142ReferencePlateau
