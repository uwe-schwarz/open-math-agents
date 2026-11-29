import Erdos142PolynomialRadix

/-! Coefficient masses of the shift polynomial used in the mixed-polynomial
digit construction. Every coefficient is an ordinary signed integer. -/

open Finset Polynomial

namespace Erdos142StencilRadix

noncomputable def stencil (D : ℕ) : ℤ[X] := (X-1)^(D+1)*(X+1)^(D-1)

noncomputable def radix (D : ℕ) : ℕ := max 2 <| max
  (∑ j : Fin (2*D+1), ((stencil D).coeff j.val).toNat)
  (∑ j : Fin (2*D+1), (-((stencil D).coeff j.val)).toNat)

theorem one_lt_radix (D : ℕ) : 1 < radix D := by
  exact lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)

theorem coeff_stencil (D j : ℕ) : (stencil D).coeff j =
    ∑ i ∈ range (j+1), ((-1 : ℤ)^(D+1-i)*(D+1).choose i)*((D-1).choose (j-i)) := by
  unfold stencil
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [show (X-1 : ℤ[X])=X+C (-1:ℤ) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,coeff_X_add_one_pow]

theorem radix_two : radix 2 = 3 := by
  norm_num [radix,coeff_stencil,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]

theorem radix_four : radix 4 = 11 := by
  norm_num [radix,coeff_stencil,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]

/-- A balanced signed relation on packed integers lifts to the individual digits
when each side of the relation has weight at most the radix factor. -/
theorem reflect_signed {b n B : ℕ} {ι : Type*} [Fintype ι]
    (hb : 0 < b) (hB : 0 < B) (w : ι → ℤ) (x : ι → Fin n → ℕ)
    (hx : ∀ j, x j ∈ Behrend.box n b)
    (hpos : ∑ j, (w j).toNat ≤ B) (hneg : ∑ j, (-(w j)).toNat ≤ B)
    (h : ∑ j, w j * (Behrend.map (B*b) (x j) : ℤ) = 0) :
    ∀ i, ∑ j, w j * (x j i : ℤ) = 0 := by
  let p := fun j => (w j).toNat
  let q := fun j => (-(w j)).toNat
  have signed (j) : w j = (p j : ℤ) - (q j : ℤ) := by dsimp [p,q]; omega
  have expand (y : ι → ℕ) :
      (∑ j, w j * (y j : ℤ)) = (∑ j, p j*y j : ℕ) - (∑ j, q j*y j : ℕ) := by
    push_cast
    simp only [signed, sub_mul, sum_sub_distrib]
  have hz : (∑ j, w j * (Behrend.map (B*b) (x j) : ℤ)) = 0 := h
  rw [expand] at hz
  have hh : ∑ j, p j*Behrend.map (B*b) (x j) =
      ∑ j, q j*Behrend.map (B*b) (x j) := by omega
  have lifted := Erdos142PolynomialRadix.reflect_weights hb hB
    p q x hx hpos hneg hh
  intro i
  rw [expand, lifted i]
  simp

/-- The integer stencil equation at a packed point implies the same equation
at each coordinate, for arbitrary positive digit width. -/
theorem reflect_stencil {D b n : ℕ} (hb : 0 < b)
    (x : Fin (2*D+1) → Fin n → ℕ) (hx : ∀ j, x j ∈ Behrend.box n b)
    (h : ∑ j, ((stencil D).coeff j.val) * (Behrend.map (radix D*b) (x j) : ℤ) = 0) :
    ∀ i, ∑ j, ((stencil D).coeff j.val) * (x j i : ℤ) = 0 := by
  exact reflect_signed hb (Nat.zero_lt_of_lt (one_lt_radix D)) _ x hx
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) h

end Erdos142StencilRadix
