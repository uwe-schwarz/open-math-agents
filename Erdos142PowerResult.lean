import Erdos142OuterPolynomial
import Erdos142InnerPolynomial

/-! Optimized progression-free lower bounds from repeated polynomial radius layers. -/

namespace Erdos142PowerResult

open Erdos142General Erdos142StackCounting Erdos142MultiAsymptotic
open Erdos142PolarizedRadii Erdos142StencilRadix Filter Real

/-- The inner radix factors at degrees $2^i,2^{i+1},\ldots$. -/
noncomputable def innerRadices (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => radix (2^i) :: innerRadices (i+1) n

/-- An ordinary radix-two layer followed by the polarized polynomial layers. -/
noncomputable def radices (m : ℕ) : List ℕ := 2 :: innerRadices 1 (m-2)

/-- Leading coefficient of the construction for progression length at least $2^m$. -/
noncomputable def coefficient (m : ℕ) : ℝ :=
  (m:ℝ)*(weight (radices m))^((m:ℝ)⁻¹)

private theorem inner_length (i n : ℕ) : (innerRadices i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [innerRadices,List.length_cons,ih]

theorem radices_length {m : ℕ} (hm : 2 ≤ m) : (radices m).length+1=m := by
  simp only [radices,List.length_cons,inner_length]
  omega

private theorem inner_gt_one (i n : ℕ) : ∀ B ∈ innerRadices i n, 1 < B := by
  induction n generalizing i with
  | zero => simp [innerRadices]
  | succ n ih =>
    intro B h
    rcases List.mem_cons.mp h with rfl|ht
    · exact one_lt_radix _
    · exact ih _ _ ht

private theorem radices_gt_one (m : ℕ) : ∀ B∈radices m, 1<B := by
  intro B h
  rcases List.mem_cons.mp h with rfl|ht
  · decide
  · exact inner_gt_one _ _ _ ht

private def layer (k : ℕ) : ℕ → Finset ℕ → Prop
  | 0 => APFree k
  | i+1 => Admissible k (2^(i+1))

private theorem layer_pos {k i : ℕ} (hi : 0 < i) : layer k i = Admissible k (2^i) := by
  cases i with
  | zero => omega
  | succ i => rfl

/-- The finite inner steps required for the given progression length. -/
def InnerSteps (k : ℕ) : Prop := ∀ D : ℕ, 2 ≤ D → 4*D ≤ k →
    Step (Admissible k D) (Admissible k (2*D)) (radix D)

private theorem inner_certified {m k : ℕ} (hk : 2^m ≤ k) (H : InnerSteps k) (i n : ℕ)
    (hi : 0 < i) (hm : i+n+1 ≤ m) :
    Certified (layer k) (innerRadices i n) i := by
  induction n generalizing i with
  | zero =>
    change layer k i {0}
    rw [layer_pos hi]
    exact admissible_singleton _ _ _
  | succ n ih =>
    refine ⟨?_,ih (i+1) (by omega) (by omega)⟩
    rw [layer_pos hi,layer_pos (by omega : 0 < i+1)]
    have hD : 2 ≤ 2^i := (by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)))
    have hmax : 2^(i+2) ≤ k :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ m by omega)).trans hk
    have hsize : 4*2^i ≤ k := by
      simpa [pow_add,Nat.mul_comm] using hmax
    simpa only [pow_succ',Nat.mul_comm] using H _ hD hsize

/-- All finite counting hypotheses are discharged by the ordinary outer step and the inner steps. -/
theorem power_bound_of_steps {m k : ℕ} (hm : 3 ≤ m) (hk : 2^m ≤ k) (H : InnerSteps k)
    {c : ℝ} (hc : coefficient m < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*exp (-c*(log N)^((m:ℝ)⁻¹)) ≤ r k N := by
  have hlen := radices_length (by omega : 2 ≤ m)
  have h8 : 8 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans hk
  have hcert : Certified (layer k) (radices m) 0 :=
    ⟨Erdos142OuterPolynomial.outer_step (by omega),inner_certified hk H 1 (m-2) (by decide) (by omega)⟩
  have hcost : (((radices m).length+1:ℕ):ℝ) *
      (weight (radices m))^((((radices m).length+1:ℕ):ℝ)⁻¹) < c := by
    rwa [hlen]
  have fbound := eventually_lower_of_certified (radices_gt_one m) hcert
    (f := r k) (fun _ _ hA hP => le_r hA hP) hcost
  simpa only [hlen] using fbound

theorem coefficient_sixteen :
    coefficient 4 = 4*(8*log 2*log 3*log 11)^(1/4:ℝ) := by
  have hl : radices 4 = [2,3,11] := by
    change [2,radix 2,radix 4] = _
    rw [radix_two,radix_four]
  simp only [coefficient,hl,weight,Nat.cast_ofNat,mul_one,one_div]
  congr 2
  ring

/-- Strict comparison with the sixteen-term coefficient from O'Bryant's Theorem 1,
written as a fourth root in natural logarithms. -/
theorem coefficient_sixteen_lt_obryant :
    coefficient 4 < 4*(64*(log 2)^3)^(1/4:ℝ) := by
  rw [coefficient_sixteen]
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have h3 : 0 < log (3:ℝ) := log_pos (by norm_num)
  have h11 : 0 < log (11:ℝ) := log_pos (by norm_num)
  have h3u : log (3:ℝ) < 2*log 2 := calc
    _ < log ((2:ℝ)^2) := log_lt_log (by norm_num) (by norm_num)
    _ = _ := by rw [log_pow]; norm_num
  have h11u : log (11:ℝ) < 4*log 2 := calc
    _ < log ((2:ℝ)^4) := log_lt_log (by norm_num) (by norm_num)
    _ = _ := by rw [log_pow]; norm_num
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply rpow_lt_rpow (by positivity) _ (by norm_num)
  calc
    _ < 8*log 2*(2*log 2)*(4*log 2) := by gcongr
    _ = _ := by ring

/-- The first three radix factors in the sixteen-term bound are 2, 3 and 11. -/
theorem sixteen_bound_of_steps (H : InnerSteps 16) {c : ℝ}
    (hc : 4*(8*log 2*log 3*log 11)^(1/4:ℝ) < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*exp (-c*(log N)^(1/4:ℝ)) ≤ r 16 N := by
  simpa only [Nat.cast_ofNat,one_div] using
    power_bound_of_steps (m:=4) (k:=16) (by decide) (by decide) H (coefficient_sixteen ▸ hc)

/-- The unconditional multi-level construction for every fixed progression length at least
a power $2^m$ with $m$ at least three. -/
theorem power_bound {m k : ℕ} (hm : 3 ≤ m) (hk : 2^m ≤ k) {c : ℝ}
    (hc : coefficient m < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*exp (-c*(log N)^((m:ℝ)⁻¹)) ≤ r k N :=
  power_bound_of_steps hm hk (fun _ hD hkD => Erdos142InnerPolynomial.inner_step hD hkD) hc

/-- The endpoint coefficient holds with only one power of (log N)^(1/m) in the
denominator, for all sufficiently large N at each fixed length. -/
theorem power_bound_exact {m k : ℕ} (hm : 3 ≤ m) (hk : 2^m ≤ k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((m:ℝ)⁻¹)
      (N:ℝ) ≤ C*t*exp (coefficient m*t)*r k N := by
  have hlen := radices_length (by omega : 2 ≤ m)
  have h8 : 8 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans hk
  have hcert : Certified (layer k) (radices m) 0 :=
    ⟨Erdos142OuterPolynomial.outer_step (by omega),
     inner_certified hk (fun _ hD hkD => Erdos142InnerPolynomial.inner_step hD hkD)
       1 (m-2) (by decide) (by omega)⟩
  simpa only [hlen,coefficient] using exact_lower_of_certified
    (radices_gt_one m) hcert (f := r k) (fun _ _ hA hP => le_r hA hP)

/-- The unconditional sixteen-term lower bound with an explicit coefficient. -/
theorem sixteen_bound {c : ℝ} (hc : 4*(8*log 2*log 3*log 11)^(1/4:ℝ) < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*exp (-c*(log N)^(1/4:ℝ)) ≤ r 16 N :=
  sixteen_bound_of_steps (fun _ hD hkD => Erdos142InnerPolynomial.inner_step hD hkD) hc

end Erdos142PowerResult
