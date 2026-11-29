import Erdos142FlexibleRadix
import Erdos142GeneralPacking

/-! A finite choice of radix factors gives an explicit lower bound for every
progression length, at its endpoint exponential coefficient. -/

namespace Erdos142FlexibleResult

open Erdos142General Erdos142StackCounting Erdos142MultiAsymptotic Erdos142FlexibleRadix
  Finset Polynomial Filter Real

/-- Number of coefficients carried over from the preceding squared radius. -/
def previous (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => nextAlt (2^i) (s i)

noncomputable def radices (s : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => radix (2^i) (s i) :: radices s (i+1) n

/-- The checks on a finite choice of alternating degrees. -/
def Allowed (k n : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ i < n, previous s i ≤ s i ∧ s i ≤ 2^i ∧ samples (2^i) (s i) ≤ k

theorem certified_schedule {k i n : ℕ} {s : ℕ → ℕ}
    (h : ∀ j, i ≤ j → j < i+n →
      previous s j ≤ s j ∧ s j ≤ 2^j ∧ samples (2^j) (s j) ≤ k) :
    Certified (fun j => Admits k (2^j) (previous s j)) (radices s i n) i := by
  induction n generalizing i with
  | zero => exact admits_singleton _ _ _
  | succ n ih =>
    obtain ⟨ha,hs,hk⟩ := h i le_rfl (by omega)
    refine ⟨?_,ih (fun j hj hji => h j (by omega) (by omega))⟩
    simpa only [previous,pow_succ',Nat.mul_comm] using packing_step ha hs hk

theorem radices_length (s : ℕ → ℕ) (i n : ℕ) : (radices s i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [radices,ih]

theorem radices_gt_one (s : ℕ → ℕ) (i n : ℕ) : ∀ B∈radices s i n, 1<B := by
  induction n generalizing i with
  | zero => simp [radices]
  | succ n ih =>
    intro B h
    rcases List.mem_cons.mp h with rfl|hh
    · exact one_lt_radix _ _
    · exact ih _ _ hh

private theorem free_of_plain {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : Admits k 1 0 A) : APFree k A := by
  intro a d h
  let p : ℝ[X] := C (a:ℝ)+X*C (d:ℝ)
  have hd : p.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C])
  have fits : Fits k 1 0 (fun j => ((a+j*d:ℕ):ℝ)) := by
    refine ⟨p,0,hd,by simp,fun j _ => ?_⟩
    simp [p]
  have flat := hA _ fits h
  have h1 : a+1*d=a+0*d := (show ∀ j<k, a+j*d=a+0*d from flat) 1 (by omega)
  simpa using h1

/-- Optimized endpoint bound for any certified schedule, including the
unpolarized Rankin schedule and delayed introduction of alternating modes. -/
theorem schedule_lower {k n : ℕ} (hk : 2 ≤ k) {s : ℕ → ℕ} (h : Allowed k n s) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+1 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t*exp (m*(weight (radices s 0 n))^m⁻¹*t)*r k N := by
  have hc := certified_schedule (i:=0) (k:=k) (n:=n) (s:=s) (fun j _ hj => h j (by omega))
  simpa only [radices_length] using exact_lower_of_certified (radices_gt_one s 0 n) hc (f:=r k)
    (fun N A hsub hA => le_r hsub (free_of_plain hk (by simpa [previous] using hA)))

/-- The ordinary schedule works through every degree with twice that degree
strictly below the progression length. -/
theorem plain_allowed {k n : ℕ} (hk : 2^n < k) : Allowed k n (fun _ => 0) := by
  intro i hi
  have ha : previous (fun _ => 0) i = 0 := by cases i <;> simp [previous,nextAlt]
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ n by omega)
  rw [pow_succ'] at he
  exact ⟨ha.le,Nat.zero_le _,by simp [samples]; omega⟩

/-- Every fixed k ≥ 3 admits the Rankin exponent 1/ceil(log₂ k). -/
theorem every_length {k : ℕ} (hk : 3 ≤ k) :
    let n := Nat.clog 2 k - 1
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+1 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t*exp (m*(weight (radices (fun _ => 0) 0 n))^m⁻¹*t)*r k N := by
  exact schedule_lower (by omega) (plain_allowed (Nat.pow_pred_clog_lt_self 2 (by omega)))

end Erdos142FlexibleResult
