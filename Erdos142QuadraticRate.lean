import Erdos142QuadraticUniform
import Erdos142RelativeRate

/-! A quantitative relative Roth threshold uniform in the base and all coefficients. -/

noncomputable section
namespace Erdos142QuadraticRate
open Finset Real Erdos142General Erdos142QuadraticAtoms Erdos142DigitLines

abbrev budget := Erdos142RelativeRate.budget

variable {q D r : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q

private theorem bounds (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : 4*(r+1)^2≤D) (ne : (atom B L c).Nonempty) {A : Finset ℕ} (hf : APFree 3 A) :
    Erdos142RelativeRate.Bounds q (q^D) ((atom B L c).filter (fun x => digit x∈A)).card
      (atom B L c).card (4*(r+1)^2) (2*r+1) (3*(r+1)) := by
  refine ⟨?_,ambient_bound _ hf,?_⟩
  · have ht := (Fact.out : Nat.Prime q).two_le
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<q-1)).trans
      ((atom_mass B L c ne).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  · intro M hM hq
    simpa using integer_atom_sliced_at_scale 1 B L c le_rfl hd (by simpa using hq) hM
      (by decide) (by decide) hf

/-- The explicit threshold at reciprocal relative density `u`. -/
theorem relative_size (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : 4*(r+1)^2≤D) (ne : (atom B L c).Nonempty) {A : Finset ℕ} (hf : APFree 3 A)
    {u : ℝ} (hu : 1≤u)
    (hit : ((atom B L c).card:ℝ) ≤ u*(((atom B L c).filter (fun x => digit x∈A)).card:ℝ)) :
    log (q^D:ℕ) ≤ budget (1+log (4*u)+(2*r+1:ℕ)*
      ((3*(r+1):ℕ)*(log (2*(4*(r+1)^2):ℕ) + budget (1+log (8*u)) + 2))) := by
  have qp := (Fact.out : Nat.Prime q).pos
  exact Erdos142RelativeRate.relative_size (by positivity) ne.card_pos (pow_pos qp _) qp
    (bounds B L c hd ne hf) hu hit

/-- A uniform 36th-power size bound with a seventh logarithmic power. -/
theorem uniform_size (r : ℕ) : ∃ C : ℝ, 1≤C ∧
    ∀ (q D : ℕ) [Fact q.Prime] (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
      (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q),
      4*(r+1)^2≤D → (atom B L c).Nonempty → ∀ (A : Finset ℕ), APFree 3 A →
      ∀ u : ℝ, 1≤u → ((atom B L c).card:ℝ)≤u*(((atom B L c).filter (fun x => digit x∈A)).card:ℝ) →
      let h := 1+log (8*u)
      log (q^D:ℕ) ≤ C*h^36*(1+log h)^7 := by
  obtain ⟨C,C1,h⟩ := Erdos142RelativeRate.uniform_size (4*(r+1)^2) (2*r+1) (3*(r+1)) (by positivity)
  refine ⟨C,C1,?_⟩
  intro q D _ B L c hd ne A hf u hu hit
  have qp := (Fact.out : Nat.Prime q).pos
  exact h q (q^D) _ _ qp (pow_pos qp D) ne.card_pos (bounds B L c hd ne hf) u hu hit

/-- Relative density decay throughout every quadratic digit fiber. -/
theorem uniform_roth (r : ℕ) : ∃ C : ℝ, 1≤C ∧
    ∀ (q D : ℕ) [Fact q.Prime] (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
      (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q),
      4*(r+1)^2≤D → ∀ (A : Finset ℕ), APFree 3 A →
      let n := log (q^D:ℕ)
      (((atom B L c).filter (fun x => digit x∈A)).card:ℝ) ≤
        8*exp (1-(n/(C*(1+log n)^7))^((36:ℝ)⁻¹))*((atom B L c).card:ℝ) := by
  classical
  obtain ⟨C,C1,h⟩ := Erdos142RelativeRate.uniform_roth (4*(r+1)^2) (2*r+1) (3*(r+1)) (by positivity)
  refine ⟨C,C1,?_⟩
  intro q D _ B L c hd A hf
  by_cases ne : (atom B L c).Nonempty
  · have D2 : 2≤D := by nlinarith only [hd,Nat.zero_le r,sq_nonneg (r:ℤ)]
    have q2 := (Fact.out : Nat.Prime q).two_le
    have four : 4≤q^D := (Nat.pow_le_pow_left q2 2).trans (Nat.pow_le_pow_right (by omega) D2)
    exact h q _ _ _ (by omega) four (card_le_card (filter_subset ..)) (bounds B L c hd ne hf)
  · simp [not_nonempty_iff_eq_empty.mp ne]

end Erdos142QuadraticRate
