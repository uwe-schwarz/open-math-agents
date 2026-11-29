import Mathlib

/-! Alternating polynomial interpolation and rigidity of finite Euclidean shells. -/

open Finset Polynomial Filter
open scoped Polynomial

namespace Erdos142PolynomialShell

theorem zero_of_initial {p : ℝ[X]} {m : ℕ}
    (hd : p.degree < (m : WithBot ℕ)) (h : ∀ j < m, p.eval (j : ℝ) = 0) : p = 0 := by
  by_contra hp
  have hh : p.natDegree < m := by simpa [degree_eq_natDegree hp] using hd
  apply hp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun j : Fin m => (j.val : ℝ))
  · intro i j h
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact Fin.ext (by exact_mod_cast h)
  · exact fun j => h j.val j.isLt
  · simpa using hh

/-- An ordinary polynomial and a polynomial with alternating sign are
determined by a consecutive initial segment of length equal to the sum of
their respective strict degree bounds. -/
theorem alternating_poly_zero {m n : ℕ} {A B : ℝ[X]}
    (hA : A.degree < (m : WithBot ℕ)) (hB : B.degree < (n : WithBot ℕ))
    (h : ∀ j < m+n, A.eval (j : ℝ) + (-1 : ℝ)^j * B.eval (j : ℝ) = 0) :
    A = 0 ∧ B = 0 := by
  induction m generalizing A B with
  | zero =>
    have ha : A = 0 := zero_of_initial hA (by simp)
    refine ⟨ha, zero_of_initial hB (fun j hj => ?_)⟩
    have hh := h j (by omega)
    simpa [ha] using hh
  | succ m ih =>
    have hdiff : (taylor 1 A - A).degree < (m : WithBot ℕ) := by
      by_cases h0 : A = 0
      · simp [h0]
      have ha : A.natDegree < m+1 := by
        rw [degree_eq_natDegree h0] at hA
        exact_mod_cast hA
      have hs := degree_sub_lt_right (degree_taylor A 1) h0 (leadingCoeff_taylor 1 A)
      exact hs.trans_le (by rw [degree_eq_natDegree h0]; exact_mod_cast Nat.le_of_lt_succ ha)
    have hsum : (-(taylor 1 B + B)).degree < (n : WithBot ℕ) := by
      rw [degree_neg]
      exact (degree_add_le _ _).trans_lt (by simpa [degree_taylor] using hB)
    have hnext (j : ℕ) (hj : j < m+n) :
        (taylor 1 A - A).eval (j : ℝ) + (-1 : ℝ)^j * (-(taylor 1 B + B)).eval (j : ℝ) = 0 := by
      have h₀ := h j (by omega)
      have h₁ := h (j+1) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, pow_succ] at h₁
      simp only [eval_sub, eval_neg, eval_add, taylor_eval]
      linear_combination h₁ - h₀
    obtain ⟨_, hb⟩ := ih hdiff hsum hnext
    have ht : taylor 1 B = -B := by linear_combination -hb
    have hl := congrArg Polynomial.leadingCoeff ht
    rw [leadingCoeff_taylor, leadingCoeff_neg] at hl
    have hB0 : B = 0 := leadingCoeff_eq_zero.mp (by linarith)
    refine ⟨zero_of_initial hA (fun j hj => ?_), hB0⟩
    simpa [hB0] using h j (by omega)

/-- The coordinate trajectory defined by an ordinary and an alternating polynomial. -/
def trajectory {ι : Type*} (P Q : ι → ℝ[X]) (j : ℕ) (i : ι) : ℝ :=
  (P i).eval (j : ℝ) + (-1 : ℝ)^j * (Q i).eval (j : ℝ)

theorem constant_of_bounded_sq (p : ℝ[X]) {R : ℝ}
    (h : ∀ j : ℕ, (p.eval (j : ℝ))^2 ≤ R) : p = C (p.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra hdeg
  have hp := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  have hn : Tendsto (fun j : ℕ => ‖(j : ℝ)‖) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
  obtain ⟨j,hj⟩ := ((p.tendsto_norm_atTop hp hn).eventually_gt_atTop (|R|+1)).exists
  rw [Real.norm_eq_abs] at hj
  have hs := h j
  nlinarith [sq_abs (p.eval (j : ℝ)), abs_nonneg R, le_abs_self R,
    mul_nonneg (sub_nonneg.mpr hj.le) (by positivity : 0 ≤ |p.eval (j : ℝ)|+|R|+1)]

/-- A polynomial vector with an alternating polynomial component can have
two alternating squared-radius levels for this many successive steps only if
both polynomial components are constant. -/
theorem polynomial_shell_alternating {ι : Type*} [Fintype ι] {D s k : ℕ} {R T : ℝ}
    (P Q : ι → ℝ[X]) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ D) (hQ : ∀ i, (Q i).natDegree ≤ s-1)
    (hk : 3*D+s+1 ≤ k)
    (shell : ∀ j < k, ∑ i, (trajectory P Q j i)^2 = R + (-1 : ℝ)^j*T) :
    ∀ i, P i = C ((P i).coeff 0) ∧ Q i = C ((Q i).coeff 0) := by
  let A : ℝ[X] := (∑ i, ((P i)^2 + (Q i)^2)) - C R
  let B : ℝ[X] := (∑ i, C 2 * (P i * Q i)) - C T
  have hA : A.natDegree ≤ 2*D := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_sum_le_of_forall_le
      intro i _
      apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hP i))
      · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((hQ i).trans (by omega)))
    · simp
  have hB : B.natDegree ≤ D+(s-1) := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le 2 _).trans
        (natDegree_mul_le.trans (Nat.add_le_add (hP i) (hQ i)))
    · simp
  have hA' : A.degree < ((2*D+1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : A.natDegree < 2*D+1))
  have hB' : B.degree < ((D+s : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : B.natDegree < D+s))
  have he (j : ℕ) (hj : j < (2*D+1)+(D+s)) :
      A.eval (j : ℝ) + (-1 : ℝ)^j * B.eval (j : ℝ) = 0 := by
    have hp : ((-1 : ℝ)^j)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hpt (i : ι) : (trajectory P Q j i)^2 =
        ((P i).eval (j : ℝ))^2 + ((Q i).eval (j : ℝ))^2 +
        (-1 : ℝ)^j * (2 * ((P i).eval (j : ℝ) * (Q i).eval (j : ℝ))) := by
      unfold trajectory
      linear_combination ((Q i).eval (j : ℝ))^2 * hp
    have h := shell j (by omega)
    simp only [hpt, sum_add_distrib, ← mul_sum] at h
    simp only [A, B, eval_sub, eval_finsetSum, eval_add, eval_mul, eval_C, eval_pow,
      sum_add_distrib, ← mul_sum]
    linear_combination h
  obtain ⟨hz,_⟩ := alternating_poly_zero hA' hB' he
  have hsums (j : ℕ) : ∑ i, (((P i).eval (j : ℝ))^2 + ((Q i).eval (j : ℝ))^2) = R := by
    have hv := congrArg (Polynomial.eval (j : ℝ)) hz
    simpa only [A, eval_sub, eval_C, eval_finsetSum, eval_add, eval_pow, eval_zero,
      sub_eq_zero] using hv
  intro i
  have hbnd (j : ℕ) : ((P i).eval (j : ℝ))^2 + ((Q i).eval (j : ℝ))^2 ≤ R := by
    rw [← hsums j]
    exact single_le_sum (f := fun i => ((P i).eval (j : ℝ))^2 + ((Q i).eval (j : ℝ))^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  exact ⟨constant_of_bounded_sq (P i) (R := R) (fun j => by nlinarith [hbnd j, sq_nonneg ((Q i).eval (j : ℝ))]),
    constant_of_bounded_sq (Q i) (R := R) (fun j => by nlinarith [hbnd j, sq_nonneg ((P i).eval (j : ℝ))])⟩

/-- A single squared radius is a specialization of the two alternating levels. -/
theorem polynomial_shell_constant {ι : Type*} [Fintype ι] {D s k : ℕ} {R : ℝ}
    (P Q : ι → ℝ[X]) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ D) (hQ : ∀ i, (Q i).natDegree ≤ s-1)
    (hk : 3*D+s+1 ≤ k)
    (shell : ∀ j < k, ∑ i, (trajectory P Q j i)^2 = R) :
    ∀ i, P i = C ((P i).coeff 0) ∧ Q i = C ((Q i).coeff 0) :=
  polynomial_shell_alternating (T := 0) P Q hs hsD hP hQ hk (by simpa using shell)

/-- The rigidity conclusion as an equality of the full coordinate vectors. -/
theorem polynomial_shell_periodic {ι : Type*} [Fintype ι] {D s k : ℕ} {R : ℝ}
    (P Q : ι → ℝ[X]) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ D) (hQ : ∀ i, (Q i).natDegree ≤ s-1)
    (hk : 3*D+s+1 ≤ k)
    (shell : ∀ j < k, ∑ i, (trajectory P Q j i)^2 = R) :
    ∀ j : ℕ, trajectory P Q (j+2) = trajectory P Q j := by
  have h := polynomial_shell_constant P Q hs hsD hP hQ hk shell
  intro j
  funext i
  obtain ⟨hp,hq⟩ := h i
  unfold trajectory
  conv_lhs => rw [hp, hq]
  conv_rhs => rw [hp, hq]
  simp [pow_add]

/-- The shell segment may start at any natural index; both original
polynomial components are then constant globally. -/
theorem polynomial_shell_constant_offset {ι : Type*} [Fintype ι] {D s k : ℕ} {R : ℝ}
    (P Q : ι → ℝ[X]) (start : ℕ) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ D) (hQ : ∀ i, (Q i).natDegree ≤ s-1)
    (hk : 3*D+s+1 ≤ k)
    (shell : ∀ j < k, ∑ i, (trajectory P Q (start+j) i)^2 = R) :
    ∀ i, P i = C ((P i).coeff 0) ∧ Q i = C ((Q i).coeff 0) := by
  let U (i : ι) := taylor (start : ℝ) (P i)
  let V (i : ι) := C ((-1 : ℝ)^start) * taylor (start : ℝ) (Q i)
  have hsign : (-1 : ℝ)^start ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu (i : ι) : (U i).natDegree = (P i).natDegree := natDegree_taylor _ _
  have hv (i : ι) : (V i).natDegree = (Q i).natDegree := by
    simp only [V, natDegree_C_mul hsign, natDegree_taylor]
  have ht (j : ℕ) (i : ι) : trajectory U V j i = trajectory P Q (start+j) i := by
    simp only [trajectory,U,V,taylor_eval,eval_mul,eval_C,Nat.cast_add,pow_add]
    rw [add_comm (j : ℝ) start]
    ring
  have h := polynomial_shell_constant U V hs hsD
    (fun i => (hu i).le.trans (hP i)) (fun i => (hv i).le.trans (hQ i)) hk
    (fun j hj => by simpa only [ht] using shell j hj)
  intro i
  obtain ⟨ha,hb⟩ := h i
  refine ⟨eq_C_of_natDegree_eq_zero ?_, eq_C_of_natDegree_eq_zero ?_⟩
  · rw [← hu, ha, natDegree_C]
  · rw [← hv, hb, natDegree_C]

end Erdos142PolynomialShell
