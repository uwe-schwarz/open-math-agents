import Erdos142QuadraticAtomResult

/-! Integer progressions detected by nonnegative weights on quadratic digit data. -/

noncomputable section

namespace Erdos142QuadraticAtoms
open Finset Erdos142General Erdos142DigitLines

variable {q D r k M K : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q
local notation "C" => Fin r → ZMod q

/-- The tuple of quadratic values read at one digit vector. -/
def values (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (x : V) : C := fun i => B i x x + L i x

private theorem fiber_sum (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (P : V → Prop) [DecidablePred P] (w : C → ℝ) :
    (∑ x ∈ univ.filter P, w (values B L x)) =
      ∑ c : C, (((atom B L c).filter P).card : ℝ) * w c := by
  classical
  rw [← sum_fiberwise' (univ.filter P) (values B L) w]
  apply sum_congr rfl
  intro c _
  have he : (univ.filter P).filter (fun x => values B L x=c) = (atom B L c).filter P := by
    ext x
    simp only [atom,mem_filter,mem_univ,true_and,InAtom,values,funext_iff]
    exact and_comm
  simp [he,nsmul_eq_mul]

/-- Every nonnegative weighting of the quadratic fibers obeys the same bound. -/
theorem weighted (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (w : C → ℝ) (hw : ∀ c, 0≤w c)
    (hd : 4*(r+1)^2 ≤ D) (hq : (2*D*M*K)^(3*(r+1)) ≤ q)
    (hM : 0<M) (hK : 0<K) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    (K:ℝ)*M*(∑ x ∈ univ.filter (fun x : V => digit x∈A), w (values B L x)) ≤
      ((K:ℝ)+1)*Erdos142General.r k M*∑ x : V, w (values B L x) := by
  classical
  rw [fiber_sum]
  have hall := fiber_sum B L (fun _ => True) w
  simp only [filter_true] at hall
  rw [hall, mul_sum, mul_sum]
  apply sum_le_sum
  intro c _
  have hn := integer_atom_at_scale K B L c hd hq hM hK hk hf
  have hr : (K:ℝ)*M*(((atom B L c).filter (fun x => digit x∈A)).card : ℝ) ≤
      ((K:ℝ)+1)*Erdos142General.r k M*((atom B L c).card:ℝ) := by exact_mod_cast hn
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr (hw c)

private theorem r_self_lt {k : ℕ} (hk : 0<k) : Erdos142General.r k k < k := by
  obtain ⟨T,hT,hf,hs⟩ := r_spec hk k
  by_contra! he
  have eq := eq_of_subset_of_card_le hT (by simpa [hs] using he)
  have hbad := hf 0 1 (by intro j hj; simpa [eq] using hj)
  omega

/-- Each nonempty quadratic digit fiber contains a positive-step integer progression. -/
theorem contains_progression (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : C) (hc : (atom B L c).Nonempty)
    (hd : 4*(r+1)^2 ≤ D) (hq : (2*D*k*k)^(3*(r+1)) ≤ q) (hk : 0<k) :
    ∃ a d : ℕ, 0<d ∧ ∀ j<k, a+j*d ∈ (atom B L c).image digit := by
  classical
  by_contra! hn
  have hf : APFree k ((atom B L c).image digit) := by
    intro a d hits
    by_contra hd0
    obtain ⟨j,hj,hout⟩ := hn a d (Nat.pos_of_ne_zero hd0)
    exact hout (hits j hj)
  have h := integer_atom_at_scale k B L c hd hq hk hk hk hf
  have eq : (atom B L c).filter (fun x => digit x ∈ (atom B L c).image digit) = atom B L c :=
    filter_eq_self.mpr (fun x hx => mem_image_of_mem _ hx)
  rw [eq] at h
  have hh := Nat.le_of_mul_le_mul_right h (card_pos.mpr hc)
  have hr := r_self_lt hk
  nlinarith only [hh, Nat.mul_le_mul_left k (show Erdos142General.r k k+1≤k by omega),hr]

end Erdos142QuadraticAtoms
