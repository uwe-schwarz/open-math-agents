import Erdos142PolynomialShell

/-! Finite scalar recurrences with characteristic roots 1 and −1. -/

open Finset Polynomial Module
open scoped Polynomial

namespace Erdos142PolynomialRecurrence

noncomputable def kernel (m s : ℕ) : ℝ[X] := (X-1)^m*(X+1)^s

private def shift : Module.End ℝ (ℕ → ℝ) where
  toFun f j := f (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow (n : ℕ) (f : ℕ → ℝ) (j : ℕ) : (shift^n) f j = f (j+n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    rfl

private theorem degree_diff {p : ℝ[X]} {n : ℕ} (hp : p.degree < (↑(n+1) : WithBot ℕ)) :
    (taylor 1 p-p).degree < (n : WithBot ℕ) := by
  by_cases h : p=0
  · simp [h]
  have hs := degree_sub_lt_right (degree_taylor p 1) h (leadingCoeff_taylor 1 p)
  apply hs.trans_le
  rw [degree_eq_natDegree h] at hp ⊢
  exact_mod_cast (by exact_mod_cast hp : p.natDegree<n+1) |> Nat.le_of_lt_succ

private theorem annihilate_plain {m : ℕ} {p : ℝ[X]} (hp : p.degree < (m : WithBot ℕ)) :
    ((shift-1)^m) (fun j => p.eval (j : ℝ)) = 0 := by
  induction m generalizing p with
  | zero =>
    have h : p=0 := by simpa using hp
    funext j
    simp [h]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have he : (shift-1) (fun j => p.eval (j : ℝ)) = fun j : ℕ => (taylor 1 p-p).eval (j : ℝ) := by
      funext j
      simp [shift,taylor_eval]
    rw [he]
    exact ih (degree_diff hp)

private theorem annihilate_alt {s : ℕ} {q : ℝ[X]} (hq : q.degree < (s : WithBot ℕ)) :
    ((shift+1)^s) (fun j => (-1:ℝ)^j * q.eval (j : ℝ)) = 0 := by
  induction s generalizing q with
  | zero =>
    have h : q=0 := by simpa using hq
    funext j
    simp [h]
  | succ s ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have he : (shift+1) (fun j => (-1:ℝ)^j * q.eval (j : ℝ)) =
        fun j : ℕ => (-1:ℝ)^j * (-(taylor 1 q-q)).eval (j : ℝ) := by
      funext j
      simp [shift,taylor_eval,pow_succ]
      ring
    rw [he]
    exact ih (by rw [degree_neg]; exact degree_diff hq)

theorem kernel_natDegree (m s : ℕ) : (kernel m s).natDegree = m+s := by
  change (((X-C (1:ℝ))^m)*((X+C (1:ℝ))^s)).natDegree = _
  rw [natDegree_mul ((monic_X_sub_C (1:ℝ)).pow m).ne_zero ((monic_X_add_C (1:ℝ)).pow s).ne_zero,
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_add_C]
  simp

theorem kernel_monic (m s : ℕ) : (kernel m s).Monic :=
  ((monic_X_sub_C (1:ℝ)).pow m).mul ((monic_X_add_C (1:ℝ)).pow s)

theorem kernel_top (m s : ℕ) : (kernel m s).coeff (m+s) = 1 := by
  rw [← kernel_natDegree,← leadingCoeff,(kernel_monic m s).leadingCoeff]

theorem eval_trajectory_kernel {m s : ℕ} {p q : ℝ[X]}
    (hp : p.degree < (m : WithBot ℕ)) (hq : q.degree < (s : WithBot ℕ)) (j : ℕ) :
    ∑ t : Fin (m+s+1), (kernel m s).coeff t.val *
      (p.eval ((j+t.val : ℕ) : ℝ)+(-1 : ℝ)^(j+t.val)*q.eval ((j+t.val : ℕ) : ℝ))=0 := by
  let f : ℕ → ℝ := fun i => p.eval (i : ℝ)
  let g : ℕ → ℝ := fun i => (-1:ℝ)^i*q.eval (i : ℝ)
  have hf : (aeval shift (kernel m s)) f=0 := by
    rw [kernel,mul_comm,map_mul,map_pow,map_pow,map_sub,map_add,aeval_X,map_one,
      mul_apply_eq_comp,annihilate_plain hp,map_zero]
  have hg : (aeval shift (kernel m s)) g=0 := by
    rw [kernel,map_mul,map_pow,map_pow,map_sub,map_add,aeval_X,map_one,
      mul_apply_eq_comp,annihilate_alt hq,map_zero]
  have h := congrFun ((map_add (aeval shift (kernel m s)) f g).trans (by rw [hf,hg,zero_add])) j
  rw [aeval_eq_sum_range, kernel_natDegree, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,shift_pow,Pi.add_apply,Pi.zero_apply,f,g] using h

/-- Any prescribed m+s initial real values admit interpolation by an ordinary
polynomial of degree below m and an alternating polynomial of degree below s. -/
theorem interpolate (m s : ℕ) (x : ℕ → ℝ) :
    ∃ p q : ℝ[X], p.degree < (m : WithBot ℕ) ∧ q.degree < (s : WithBot ℕ) ∧
      ∀ j < m+s, x j = p.eval (j : ℝ)+(-1:ℝ)^j*q.eval (j : ℝ) := by
  let L : (degreeLT ℝ m × degreeLT ℝ s) →ₗ[ℝ] (Fin (m+s) → ℝ) :=
    { toFun := fun v j => v.1.val.eval (j.val : ℝ)+(-1:ℝ)^j.val*v.2.val.eval (j.val : ℝ)
      map_add' := by intro a b; funext j; simp; ring
      map_smul' := by intro c a; funext j; simp; ring }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    obtain ⟨hp,hq⟩ := Erdos142PolynomialShell.alternating_poly_zero
      (mem_degreeLT.mp v.1.property) (mem_degreeLT.mp v.2.property)
      (fun j hj => congrFun hv ⟨j,hj⟩)
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)
  have hd : Module.finrank ℝ (degreeLT ℝ m × degreeLT ℝ s) =
      Module.finrank ℝ (Fin (m+s) → ℝ) := by
    rw [Module.finrank_prod, (degreeLTEquiv ℝ m).finrank_eq, (degreeLTEquiv ℝ s).finrank_eq]
    simp
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    (fun j : Fin (m+s) => x j.val)
  exact ⟨v.1,v.2,mem_degreeLT.mp v.1.property, mem_degreeLT.mp v.2.property,
    fun j hj => (congrFun hv ⟨j,hj⟩).symm⟩

/-- On any finite initial segment the shift-polynomial recurrence is
equivalent to the ordinary-plus-alternating polynomial model. -/
theorem represents_iff_recurrence (m s k : ℕ) (x : ℕ → ℝ) :
    (∃ p q : ℝ[X], p.degree < (m : WithBot ℕ) ∧ q.degree < (s : WithBot ℕ) ∧
      ∀ j < k, x j = p.eval (j : ℝ)+(-1:ℝ)^j*q.eval (j : ℝ)) ↔
    ∀ j, j+(m+s)<k → ∑ t : Fin (m+s+1), (kernel m s).coeff t.val*x (j+t.val)=0 := by
  constructor
  · rintro ⟨p,q,hp,hq,hx⟩ j hj
    calc
      _ = _ := Finset.sum_congr rfl (fun (t : Fin (m+s+1)) _ => congrArg ((kernel m s).coeff t.val * ·) (hx (j+t.val) (by have := t.isLt; omega)))
      _ = 0 := eval_trajectory_kernel hp hq j
  · intro rec
    obtain ⟨p,q,hp,hq,hfit⟩ := interpolate m s x
    refine ⟨p,q,hp,hq,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hik
      by_cases hstart : i < m+s
      · exact hfit i hstart
      let j := i-(m+s)
      have hi : j+(m+s)=i := by dsimp [j]; omega
      have hx := rec j (hi ▸ hik)
      have hy := eval_trajectory_kernel hp hq j
      rw [Fin.sum_univ_castSucc] at hx hy
      have hprev : ∀ t : Fin (m+s), x (j+t.val) =
          p.eval ((j+t.val : ℕ) : ℝ)+(-1:ℝ)^(j+t.val)*q.eval ((j+t.val : ℕ) : ℝ) :=
        fun t => ih (j+t.val) (by have := t.isLt; omega) (by have := t.isLt; omega)
      simp only [Fin.val_castSucc, Fin.val_last, kernel_top, one_mul,hi,hprev] at hx hy
      linarith

/-- A finite sequence of vectors satisfying the scalar recurrence in each
coordinate and lying on two alternating squared-radius levels is two-periodic
throughout the given window. -/
theorem recurrence_shell_periodic {ι : Type*} [Fintype ι]
    {D s k : ℕ} {R T : ℝ} (x : ℕ → ι → ℝ) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hk : 3*D+s+1 ≤ k)
    (rec : ∀ i j, j+(D+1+s)<k → ∑ t : Fin (D+1+s+1),
      (kernel (D+1) s).coeff t.val*x (j+t.val) i = 0)
    (shell : ∀ j < k, ∑ i, (x j i)^2 = R+(-1:ℝ)^j*T) :
    ∀ j, j+2 < k → x (j+2) = x j := by
  classical
  have hr (i : ι) := (represents_iff_recurrence (D+1) s k (fun j => x j i)).mpr (rec i)
  choose P Q hP hQ he using hr
  have hPd (i : ι) : (P i).natDegree ≤ D := by
    by_cases h : P i = 0
    · simp [h]
    · have hd := hP i
      rw [degree_eq_natDegree h] at hd
      exact Nat.le_of_lt_succ (by exact_mod_cast hd)
  have hQd (i : ι) : (Q i).natDegree ≤ s-1 := by
    by_cases h : Q i = 0
    · simp [h]
    · have hd := hQ i
      rw [degree_eq_natDegree h] at hd
      have : (Q i).natDegree < s := by exact_mod_cast hd
      omega
  have h := Erdos142PolynomialShell.polynomial_shell_alternating P Q hs hsD hPd hQd hk
    (R := R) (T := T) (fun j hj => by
      simpa only [Erdos142PolynomialShell.trajectory, ← he _ j hj] using shell j hj)
  intro j hj
  funext i
  rw [he i _ hj, he i _ (by omega)]
  obtain ⟨ha,hb⟩ := h i
  conv_lhs => rw [ha,hb]
  conv_rhs => rw [ha,hb]
  simp [pow_add]

end Erdos142PolynomialRecurrence
