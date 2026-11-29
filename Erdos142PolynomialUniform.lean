import Erdos142PolynomialAtoms
import Erdos142QuadraticUniform

/-! Relative Szemerédi in all prime digit alphabets on exact bounded-degree polynomial fibers. -/

noncomputable section
namespace Erdos142PolynomialFlats
open Finset MvPolynomial Erdos142General Erdos142DigitLines

variable {q D r s : ℕ} [Fact q.Prime]

/-- A nonempty fiber has relative mass bounded from below in terms of the total degree. -/
theorem atom_mass (P : Fin r → MvPolynomial (Fin D) (ZMod q)) (c : Fin r → ZMod q)
    (degrees : ∀ i, (P i).totalDegree ≤ s) (nonempty : (atom P c).Nonempty) :
    (q-1)*q^D ≤ (q^(r*s+1)-1)*(atom P c).card := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  let Q i := P i - C (c i)
  have deg : (∑ i, (Q i).totalDegree) < r*s+1 := by
    apply lt_of_le_of_lt (sum_le_sum (g:=fun _ => s) (fun i _ => (totalDegree_sub_C_le _ _).trans (degrees i)))
    simp
  have zero (y : Fin D → ZMod q) : (∀ i, eval y (Q i)=0) ↔ ∀ i, eval y (P i)=c i := by simp [Q,sub_eq_zero]
  have eq : univ.filter (fun y : Fin D → ZMod q => ∀ i, eval y (Q i)=0) = atom P c := by
    ext y
    simp [atom, zero]
  have h := Erdos142PolynomialFiberMass.fiber_mass Q deg x ((zero x).mpr (mem_filter.mp hx).2)
  rwa [eq] at h

/-- Relative progression-free density tends uniformly to zero as q^D grows, simultaneously
for all coefficients, target levels and prime bases at fixed degree and number of equations. -/
theorem relative_szemeredi (r s k : ℕ) (hk : 3≤k) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ (q D : ℕ) [Fact q.Prime], cutoff r 1 s ≤ D → N≤q^D →
      ∀ (P : Fin r → MvPolynomial (Fin D) (ZMod q)) (c : Fin r → ZMod q) (A : Finset ℕ),
        (∀ i, (P i).totalDegree ≤ s) → APFree k A →
        (((atom P c).filter (fun x => digit x∈A)).card:ℝ) ≤ ε*((atom P c).card:ℝ) := by
  let d := cutoff r 1 s
  let M := ack (4*k+1) (k+⌈1/(ε/2)⌉₊)
  let Q := (2*d*M)^d
  let C := (Q+1)^(r*s+1)
  have hM : 0<M := ack_pos _ _
  have hC : 0<(C:ℝ) := by dsimp [C]; positivity
  refine ⟨ack (4*k+1) (k+⌈1/(ε/C)⌉₊),?_⟩
  intro q D hprime hd hn P c A degrees hf
  by_cases big : Q≤q
  · have h := integer_atom_sliced (d:=d) 1 P c degrees le_rfl hd (by simpa [Q] using big) hM (by decide) (by omega) hf
    simp only [one_mul,Nat.reduceAdd] at h
    have hr := density_lt_of_ack hk (show 0<ε/2 by positivity) (N:=M) le_rfl
    have hs : (M:ℝ)*(((atom P c).filter (fun x => digit x∈A)).card:ℝ) ≤
        2*(Erdos142General.r k M:ℝ)*((atom P c).card:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (by exact_mod_cast hM)
    nlinarith only [hs,mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) (atom P c).card)]
  · by_cases ne : (atom P c).Nonempty
    · have mass := atom_mass P c degrees ne
      have qq := (Fact.out : Nat.Prime q).two_le
      have scale : q^D ≤ C*(atom P c).card := calc
        q^D ≤ (q-1)*q^D := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := mass
        _ ≤ C*(atom P c).card := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega : q≤Q+1) _))
      have hr := density_lt_of_ack hk (div_pos hε hC) hn
      have amb := Erdos142QuadraticAtoms.ambient_bound (atom P c) hf
      have hdens : (((atom P c).filter (fun x => digit x∈A)).card:ℝ) < ε/C*(q^D:ℕ) :=
        (show _≤(Erdos142General.r k (q^D):ℝ) by exact_mod_cast amb).trans_lt hr
      have hs : ((q^D:ℕ):ℝ) ≤ (C:ℝ)*((atom P c).card:ℝ) := by exact_mod_cast scale
      calc
        _ ≤ _ := hdens.le
        _ ≤ ε/C*((C:ℝ)*((atom P c).card:ℝ)) := mul_le_mul_of_nonneg_left hs (div_nonneg hε.le hC.le)
        _ = _ := by field_simp
    · simp [not_nonempty_iff_eq_empty.mp ne]

end Erdos142PolynomialFlats
