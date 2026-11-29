import Erdos142ChartMixing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.MvPolynomial.Basic

/-! For most random integer charts, scalar multiples of their polynomial
coefficient vector approximate all target vectors simultaneously. -/

noncomputable section
namespace Erdos142ChartInterpolation
open Finset MvPolynomial
open scoped Classical

variable {q d s : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
local notation "K" => ZMod q
local notation "V" => I → ZMod q

private def dot (w : V) : V →ₗ[K] K := ∑ i, w i • LinearMap.proj i

private lemma dot_apply (w y : V) : dot w y=∑ i,w i*y i := by
  simp [dot,LinearMap.sum_apply]

private def character (w : V) : AddChar V ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (dot w).toAddMonoidHom

private theorem surj : Function.Surjective (@character q _ I _) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
  refine ⟨?_,by simp⟩
  intro w w' h
  funext i
  have e := congrArg (fun χ : AddChar V ℂ => χ (Pi.single i (1 : K))) h
  apply ZMod.injective_stdAddChar
  simpa [character,dot_apply,Pi.single_apply,mul_ite] using e

/-- Along the coefficient vector evaluated at g, the multiplier runs over
the whole prime field. -/
def line (P : I → MvPolynomial (Fin d) K) (g : Fin d → K) : K →+ V :=
  (LinearMap.toSpanSingleton K V (fun i => eval g (P i))).toAddMonoidHom

omit [Fintype I] in
private lemma line_apply (P : I → MvPolynomial (Fin d) K) (g : Fin d → K)
    (a : K) (i : I) : line P g a i = a*eval g (P i) := rfl

/-- At density α in coefficient space at most a fraction s/(qα) of the
charts miss even one translate of C−C. The estimate is uniform in every
coefficient target and valid for any linearly independent polynomial family. -/
theorem interpolate (P : I → MvPolynomial (Fin d) K)
    (ind : LinearIndependent K P) (deg : ∀ i, (P i).totalDegree ≤ s)
    (C : Finset V) (bad : Finset (Fin d → K))
    (miss : ∀ g∈bad, ∃ t : V, ∀ a∈C, ∀ b∈C, ∀ u : K, a-b+line P g u≠t) :
    q*bad.card*C.card ≤ s*q^d*q^(Fintype.card I) := by
  classical
  have rare (χ : AddChar V ℂ) (ne : χ≠0) :
      q*(univ.filter (fun g => χ.compAddMonoidHom (line P g)=0)).card ≤
      s*Fintype.card (Fin d → K) := by
    obtain ⟨w,rfl⟩ := surj χ
    let R := ∑ i,w i • P i
    have rn : R≠0 := by
      intro h
      have wz : w=0 := funext ((Fintype.linearIndependent_iff.mp ind) w h)
      apply ne
      ext v
      simp [character,dot_apply,wz]
    have rd : R.totalDegree≤s :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (deg i)
    have incl : univ.filter (fun g => (character w).compAddMonoidHom (line P g)=0) ⊆
        (Fintype.piFinset (fun _ : Fin d => (univ : Finset K))).filter (fun g => eval g R=0) := by
      intro g hg
      have h := congrArg (fun χ : AddChar K ℂ => χ 1) (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨by simp,?_⟩
      apply ZMod.injective_stdAddChar
      simpa [character,dot_apply,line_apply,R, map_sum,MvPolynomial.smul_eq_C_mul,smul_eq_mul] using h
    have zz := schwartz_zippel_totalDegree rn (univ : Finset K)
    simp only [card_univ,ZMod.card] at zz
    have qp : 0<(q:ℚ≥0) := by exact_mod_cast (Fact.out : q.Prime).pos
    have h := (div_le_div_iff₀ (pow_pos qp d) qp).mp zz
    have hn : (univ.filter (fun g => (character w).compAddMonoidHom (line P g)=0)).card*q ≤
        R.totalDegree*q^d := (Nat.mul_le_mul_right _ (card_le_card incl)).trans (by exact_mod_cast h)
    simpa [Nat.mul_comm] using hn.trans (Nat.mul_le_mul_right _ rd)
  simpa using Erdos142ChartMixing.count_bad C (line P) q s rare bad miss

/-- Centered residues of size less than H are the tolerances in each coordinate. -/
def models (P : I → MvPolynomial (Fin d) K) (H : ℕ) (g : Fin d → K) : Prop :=
  ∀ t : V, ∃ u : K, ∀ i, ∃ z : ℤ, |z| < (H:ℤ) ∧ t i-u*eval g (P i)=(z:K)

/-- Counting all failures simultaneously gives the optimal exponential
dependence on the number of requested coefficients up to the width of the
centered interval. -/
theorem box_bound (P : I → MvPolynomial (Fin d) K)
    (ind : LinearIndependent K P) (deg : ∀ i, (P i).totalDegree ≤ s)
    {H : ℕ} (hH : H≤q) :
    q*(univ.filter (fun g => ¬models P H g)).card*H^(Fintype.card I) ≤
      s*q^d*q^(Fintype.card I) := by
  classical
  let S := (range H).image (Nat.cast : ℕ → K)
  let C := Fintype.piFinset (fun _ : I => S)
  have sc : S.card=H := by
    rw [show S=(range H).image (Nat.cast : ℕ → K) by rfl,card_image_of_injOn,card_range]
    intro a ha b hb eq
    have xa : a<q := lt_of_lt_of_le (mem_range.mp ha) hH
    have xb : b<q := lt_of_lt_of_le (mem_range.mp hb) hH
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt xa,Nat.mod_eq_of_lt xb] using congrArg ZMod.val eq
  have cc : C.card=H^(Fintype.card I) := by simp [C,sc]
  rw [←cc]
  apply interpolate P ind deg C
  intro g hg
  have bad := (mem_filter.mp hg).2
  unfold models at bad
  push Not at bad
  obtain ⟨t,ht⟩ := bad
  refine ⟨t,fun a ha b hb u eq => ?_⟩
  obtain ⟨i,hi⟩ := ht u
  obtain ⟨v,hv,vi⟩ := mem_image.mp (Fintype.mem_piFinset.mp ha i)
  obtain ⟨w,hw,wi⟩ := mem_image.mp (Fintype.mem_piFinset.mp hb i)
  have small : |(v:ℤ)-w| < H := abs_lt.mpr ⟨by have := mem_range.mp hw; omega,
    by have := mem_range.mp hv; omega⟩
  apply hi _ small
  have e := congrFun eq i
  simp only [Pi.add_apply,Pi.sub_apply,line_apply,←vi,←wi] at e
  push_cast
  linear_combination -e

/-- In particular at least one chart models every coefficient target. -/
theorem exists_chart (P : I → MvPolynomial (Fin d) K)
    (ind : LinearIndependent K P) (deg : ∀ i, (P i).totalDegree ≤ s)
    {H : ℕ} (hH : H≤q) (space : s*q^(Fintype.card I) < q*H^(Fintype.card I)) :
    ∃ g, models P H g := by
  classical
  by_contra! fail
  have h := box_bound P ind deg hH
  simp [fail] at h
  have pos : 0<q^d := pow_pos (Fact.out : q.Prime).pos _
  nlinarith only [Nat.mul_lt_mul_of_pos_right space pos,h]

end Erdos142ChartInterpolation
