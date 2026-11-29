import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! A Fourier criterion for a sampled subgroup to meet every translate
of a difference set. It applies to arbitrary finite abelian groups. -/

noncomputable section
namespace Erdos142ChartMixing
open Finset
open scoped ComplexConjugate

variable {G U J : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup U] [Fintype U]

private def mass (C : Finset G) (χ : AddChar G ℂ) : ℝ := ‖∑ a∈C, χ a‖^2

private lemma mass_eq (C : Finset G) (χ : AddChar G ℂ) :
    (mass C χ : ℂ) = ∑ a∈C, ∑ b∈C, χ (a-b) := by
  rw [mass,Complex.ofReal_pow,←Complex.mul_conj']
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  exact sum_comm

private lemma mass_total (C : Finset G) :
    ∑ χ : AddChar G ℂ, mass C χ = Fintype.card G*(C.card:ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [mass_eq]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=C),AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [mul_comm]

omit [Fintype G] in
private lemma zero_mass (C : Finset G) : mass C (0 : AddChar G ℂ) = (C.card:ℝ)^2 := by
  simp [mass]

/-- Failure to cover a single translate requires a definite amount of Fourier
mass among the nontrivial characters annihilating the sampled subgroup. -/
theorem obstruction (C : Finset G) (f : U →+ G) (t : G)
    (miss : ∀ a∈C, ∀ b∈C, ∀ u, a-b+f u≠t) :
    (C.card:ℝ)^2 ≤ ∑ χ ∈ univ.erase (0 : AddChar G ℂ),
      (if χ.compAddMonoidHom f=0 then mass C χ else 0) := by
  classical
  let F (χ : AddChar G ℂ) : ℂ :=
    if χ.compAddMonoidHom f=0 then (mass C χ:ℂ)*χ (-t) else 0
  have evalχ (χ : AddChar G ℂ) :
      (Fintype.card U:ℂ)*F χ = ∑ a∈C, ∑ b∈C, ∑ u:U, χ (a-b+f u-t) := by
    have orth := AddChar.sum_eq_ite (χ.compAddMonoidHom f)
    simp only [AddChar.compAddMonoidHom_apply] at orth
    simp only [sub_eq_add_neg _ t,AddChar.map_add_eq_mul,←sum_mul,←mul_sum,orth]
    by_cases h : χ.compAddMonoidHom f=0
    · simp only [h,ite_true,F,mass_eq,mul_assoc]
      ring
    · simp [h,F]
  have allzero : ∑ χ, F χ=0 := by
    have nz : (Fintype.card U:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    apply (mul_right_inj' nz).mp
    rw [mul_zero]
    rw [mul_sum]
    simp only [evalχ]
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    rw [sum_comm]
    apply sum_eq_zero
    intro b hb
    rw [sum_comm]
    exact sum_eq_zero (fun u _ => by simp [AddChar.sum_apply_eq_ite,sub_eq_zero,miss a ha b hb u])
  have atzero : F 0=(C.card:ℂ)^2 := by
    have e : (0 : AddChar G ℂ).compAddMonoidHom f=0 := by ext; simp
    simp [F,e,zero_mass]
  have rest := sum_erase_add univ F (mem_univ (0 : AddChar G ℂ))
  rw [allzero,atzero] at rest
  have eq := congrArg (fun z : ℂ => ‖z‖) (eq_neg_of_add_eq_zero_left rest)
  rw [norm_neg,norm_pow,Complex.norm_natCast] at eq
  rw [←eq]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro χ _
  by_cases h : χ.compAddMonoidHom f=0 <;>
    simp [F,h,mass]

/-- With a uniform bound on how often a nonzero character is annihilated,
only a small proportion of the sampled subgroups can miss any translate. -/
theorem count_bad [Fintype J] (C : Finset G) (f : J → U →+ G) (q s : ℕ)
    (rare : ∀ χ : AddChar G ℂ, χ≠0 →
      q*(univ.filter (fun j => χ.compAddMonoidHom (f j)=0)).card ≤ s*Fintype.card J)
    (bad : Finset J) (witness : ∀ j∈bad, ∃ t : G, ∀ a∈C, ∀ b∈C, ∀ u, a-b+f j u≠t) :
    q*bad.card*C.card ≤ s*Fintype.card J*Fintype.card G := by
  classical
  by_cases empty : C=∅
  · simp [empty]
  have pos : 0<(C.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  let K := univ.erase (0 : AddChar G ℂ)
  have per (j : J) (hj : j∈bad) : (C.card:ℝ)^2 ≤ ∑ χ∈K, if χ.compAddMonoidHom (f j)=0 then mass C χ else 0 := by
    obtain ⟨t,ht⟩ := witness j hj
    exact obstruction C (f j) t ht
  have e1 : (bad.card:ℝ)*(C.card:ℝ)^2 ≤
      ∑ χ∈K, ∑ j∈bad, if χ.compAddMonoidHom (f j)=0 then mass C χ else 0 := by
    rw [sum_comm]
    simpa using sum_le_sum (s:=bad) per
  have e2 (χ : AddChar G ℂ) (hχ : χ∈K) :
      (q:ℝ)*(∑ j∈bad, if χ.compAddMonoidHom (f j)=0 then mass C χ else 0) ≤
      (s*Fintype.card J:ℕ)*mass C χ := by
    have h := (Nat.mul_le_mul_left q (card_le_card
      (filter_subset_filter (fun j => χ.compAddMonoidHom (f j)=0) (subset_univ bad)))).trans
      (rare χ (mem_erase.mp hχ).1)
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  have total : ∑ χ∈K,mass C χ ≤ (Fintype.card G:ℝ)*C.card := by
    rw [←mass_total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun χ _ _ => sq_nonneg _)
  have interm : (q:ℝ)*(∑ χ∈K, ∑ j∈bad, if χ.compAddMonoidHom (f j)=0 then mass C χ else 0) ≤
      (s*Fintype.card J:ℕ)*∑ χ∈K, mass C χ := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum e2
  have h := (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg q)).trans interm
  have z := h.trans (mul_le_mul_of_nonneg_left total (by positivity))
  have hh : ((q:ℝ)*bad.card*C.card)*C.card ≤ ((s:ℝ)*Fintype.card J*Fintype.card G)*C.card := by
    push_cast at z
    nlinarith only [z]
  exact_mod_cast (le_of_mul_le_mul_right hh pos)

end Erdos142ChartMixing
