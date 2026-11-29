import Erdos142OrbitPolynomial
import Erdos142FoldTransfer
import Erdos142PlanarSlab

/-! Passage from a cyclic cap to an integer interval with simultaneous control of
all translated polynomial-phase correlations. -/
noncomputable section
namespace Erdos142FlatCrop
open Finset Polynomial Erdos142General
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def natBias (B : Finset ℕ) (P : Polynomial (ZMod p)) : ℂ :=
  (∑x∈B,ZMod.stdAddChar (P.eval (x:ZMod p)))/(B.card:ℂ)

private theorem unnormalize {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    (S.card:ℝ)*‖(∑x∈S,f x)/(S.card:ℂ)‖=‖∑x∈S,f x‖ := by
  by_cases hs : S=∅
  · simp [hs]
  · rw [norm_div,Complex.norm_natCast]
    have hp : (S.card:ℝ)≠0 := by exact_mod_cast (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
    field_simp

/-- A single translate works for all phase polynomials. The loss in the
unnormalized exponential sum is at most the number of discarded elements. -/
theorem exists_flat {k N : ℕ} (A : Finset (ZMod p)) (hk : 2≤k) (fit : N≤p)
    (free : Folds.Free k A) :
    ∃t : ZMod p, ∃B ⊆ range N, APFree k B ∧ N*A.card≤p*B.card ∧
      B.card≤A.card ∧ ∀P : Polynomial (ZMod p), (B.card:ℝ)*‖natBias B P‖≤
      (A.card:ℝ)*‖Erdos142OrbitPolynomial.bias A (taylor t P)‖+((A.card:ℝ)-B.card) := by
  classical
  obtain ⟨c,B,sub,keep,large⟩ := Erdos142PlanarSlab.translate_interval (fun x : ℕ => (x:ZMod p)) A N
  let F (x : ℕ) : ZMod p := c+(x:ZMod p)
  let U := B.image F
  have inj : Set.InjOn F (↑B : Set ℕ) := by
    intro x hx y hy he
    have cast : (x:ZMod p)=(y:ZMod p) := add_left_cancel he
    have eq := congrArg ZMod.val cast
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp (sub hx)).trans_le fit),
      ZMod.val_natCast_of_lt ((mem_range.mp (sub hy)).trans_le fit)] at eq
  have incl : U⊆A := image_subset_iff.mpr keep
  have size : U.card=B.card := card_image_of_injOn inj
  have small : B.card≤A.card := size ▸ card_le_card incl
  refine ⟨-c,B,sub,?_,by simpa using large,small,?_⟩
  · intro a d full
    have zero := free (c+(a:ZMod p)) (d:ZMod p) (by
      intro j hj
      simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using keep _ (full j hj))
    have bound := (mem_range.mp (sub (full 1 (by omega)))).trans_le fit
    simp only [one_mul] at bound
    have dp : d<p := by omega
    have eq := congrArg ZMod.val zero
    simpa [ZMod.val_natCast_of_lt dp] using eq
  · intro P
    let χ (y : ZMod p) := ZMod.stdAddChar ((taylor (-c) P).eval y)
    have align : (∑x∈B,ZMod.stdAddChar (P.eval (x:ZMod p)))=∑y∈U,χ y := by
      dsimp only [U]
      rw [sum_image (fun x hx y hy hxy => inj hx hy hxy)]
      apply sum_congr rfl
      intro x _
      simp [χ,F,taylor_eval]
    rw [natBias,Erdos142OrbitPolynomial.bias,unnormalize,unnormalize,align]
    change ‖∑x∈U,χ x‖ ≤ ‖∑x∈A,χ x‖+_
    have eq := sum_sdiff_eq_sub incl (f:=χ)
    have rewrite : (∑x∈U,χ x)=(∑x∈A,χ x)-(∑x∈A\U,χ x) := by rw [eq]; abel
    rw [rewrite]
    apply (norm_sub_le ..).trans
    apply add_le_add_right
    refine (norm_sum_le ..).trans ?_
    have unit (x : ZMod p) : ‖χ x‖=1 := AddChar.norm_apply _ _
    simp [unit,card_sdiff_of_subset incl,size,Nat.cast_sub small]

end Erdos142FlatCrop
