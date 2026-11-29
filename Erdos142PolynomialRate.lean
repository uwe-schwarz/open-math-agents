import Erdos142PolynomialUniform
import Erdos142RelativeRate

/-! Quantitative relative Roth for every fixed number and degree of polynomial constraints. -/

noncomputable section
namespace Erdos142PolynomialFlats
open Finset MvPolynomial Real Erdos142General Erdos142DigitLines

/-- The 36th-root relative estimate is uniform over all bases and dimensions
above the explicit cutoff, with its constant depending only on rank and degree. -/
theorem uniform_roth (r s : ℕ) : ∃ C : ℝ, 1≤C ∧
    ∀ (q D : ℕ) [Fact q.Prime] (P : Fin r → MvPolynomial (Fin D) (ZMod q))
      (c : Fin r → ZMod q), (∀ i, (P i).totalDegree ≤ s) → cutoff r 1 s≤D → 4≤q^D →
      ∀ A : Finset ℕ, APFree 3 A → let n := log (q^D:ℕ)
        (((atom P c).filter (fun x => digit x∈A)).card:ℝ) ≤
          8*exp (1-(n/(C*(1+log n)^7))^((36:ℝ)⁻¹))*((atom P c).card:ℝ) := by
  classical
  let d := cutoff r 1 s
  have dp : 0<d := by
    dsimp [d]
    induction s with
    | zero => simp [cutoff]
    | succ s ih => exact Nat.add_pos_left ih _
  obtain ⟨C,C1,h⟩ := Erdos142RelativeRate.uniform_roth d (r*s+1) d dp
  refine ⟨C,C1,?_⟩
  intro q D _ P c degrees hd four A hf
  by_cases ne : (atom P c).Nonempty
  · have q2 := (Fact.out : Nat.Prime q).two_le
    apply h q _ _ _ (by omega) four (card_le_card (filter_subset ..))
    refine ⟨?_,Erdos142QuadraticAtoms.ambient_bound _ hf,?_⟩
    · exact (Nat.le_mul_of_pos_left _ (by omega : 0<q-1)).trans
        ((atom_mass P c degrees ne).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
    · intro M hM hq
      simpa using integer_atom_sliced (d:=d) 1 P c degrees le_rfl hd (by simpa using hq) hM
        (by decide) (by decide) hf
  · simp [not_nonempty_iff_eq_empty.mp ne]

end Erdos142PolynomialFlats
