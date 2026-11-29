import Erdos142QuadraticAtoms
import Erdos142DigitLines
import Erdos142KMResultSix

/-! An integer progression-free density bound on each finite-field quadratic atom. -/

namespace Erdos142QuadraticAtoms
open Erdos142General Erdos142DigitLines Finset Real

variable {q D r k M : ℕ} [Fact q.Prime]

/-- The atom can be arbitrarily sparse. Its size cancels from the relative upper bound. -/
theorem integer_atom {t H : ℕ}
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : (r+1)*(t+r)+2*r ≤ D) (hs : q^(D-t) < (H+1)^D) (hH : H<q)
    (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    q*M*((atom B L c).filter (fun x => digit x∈A)).card ≤
      Erdos142General.r k M*(q+M*(D*(2*H)))*(atom B L c).card := by
  apply count_atom_of_lines B L c _ hd hs hH
  intro S v nv hit closed
  exact flat hH hk nv hit S closed hf

/-- Explicit alphabet and dimension thresholds for a loss of at most `1+1/K`. -/
theorem integer_atom_at_scale (K : ℕ)
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : 4*(r+1)^2 ≤ D) (hq : (2*D*M*K)^(3*(r+1)) ≤ q)
    (hM : 0<M) (hK : 0<K) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    K*M*((atom B L c).filter (fun x => digit x∈A)).card ≤
      (K+1)*Erdos142General.r k M*(atom B L c).card := by
  obtain ⟨t,ht1,ht2,he⟩ := choose_dimension r D hd
  have hD : 0<D := lt_of_lt_of_le (by positivity : 0 < 4*(r+1)^2) hd
  obtain ⟨H,hH,hs,hcost⟩ := choose_height hD hM hK ht2 he hq
  have h := integer_atom (M := M) B L c ht1 hs hH hk hf
  have hfac : K*(q+M*(D*(2*H))) ≤ (K+1)*q := by nlinarith only [hcost]
  have hprod := Nat.mul_le_mul_left K h
  have hex := Nat.mul_le_mul_right (Erdos142General.r k M*(atom B L c).card) hfac
  apply Nat.le_of_mul_le_mul_left (c := q) _ (Fact.out : q.Prime).pos
  calc
    _ = K*(q*M*((atom B L c).filter (fun x => digit x∈A)).card) := by ac_rfl
    _ ≤ K*(Erdos142General.r k M*(q+M*(D*(2*H)))*(atom B L c).card) := hprod
    _ = (K*(q+M*(D*(2*H))))*(Erdos142General.r k M*(atom B L c).card) := by ac_rfl
    _ ≤ _ := hex.trans_eq (by ac_rfl)

/-- The unconditional sixth-root Roth estimate at relative density on the quadratic atom. -/
theorem relative_roth
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : 4*(r+1)^2 ≤ D) (hq : (2*D*M)^(3*(r+1)) ≤ q)
    (hM : 0<M) {A : Finset ℕ} (hf : APFree 3 A) :
    (((atom B L c).filter (fun x => digit x∈A)).card : ℝ) ≤
      8 * Real.exp (1-(Real.log M/(1+Real.log (Real.log M)))^((6:ℝ)⁻¹)/10^172) *
      ((atom B L c).card : ℝ) := by
  have h := integer_atom_at_scale 1 B L c hd (by simpa using hq) hM (by decide) (by decide) hf
  simp only [one_mul, Nat.reduceAdd] at h
  have ha : (M:ℝ) * (((atom B L c).filter (fun x => digit x∈A)).card : ℝ) ≤
      2 * (Erdos142General.r 3 M:ℝ) * ((atom B L c).card : ℝ) := by exact_mod_cast h
  have hb := mul_le_mul_of_nonneg_right (Erdos142KMResultSix.interval M)
    (by positivity : 0 ≤ ((atom B L c).card : ℝ))
  apply le_of_mul_le_mul_left (a := (M:ℝ)) _ (by exact_mod_cast hM)
  nlinarith only [ha,hb]

end Erdos142QuadraticAtoms
