import Erdos142EightRadix
import Erdos142FlexibleRadix

/-! Short alphabets excluding both ordinary midpoint triples and quadratic trajectories. -/

namespace Erdos142QuarticAlphabet
open Finset Erdos142Eight

theorem finite (n b : ℕ) :
    ∃ U : Finset ℕ, U ⊆ range ((3*b)^n) ∧ QuadraticFree U ∧
      ThreeAPFree (U : Set ℕ) ∧ b^n ≤ (n*(b-1)^2+1)*U.card := by
  classical
  obtain ⟨r,_,hc,_⟩ := Erdos142EightShell.exists_large_eight_shell n b
  let S := Behrend.sphere n b r
  let f := Behrend.map (3*b) (n:=n)
  have small {x : Fin n → ℕ} (hx : x∈S) (i : Fin n) : x i < b :=
    Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
  refine ⟨S.image f, ?_, quadratic_free_image n b r, ?_, ?_⟩
  · rintro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (map_lt_pow (fun i => by have := small hx i; omega))
  · rw [coe_image]
    apply ThreeAPFree.image' f (Behrend.map_injOn.mono _) Behrend.threeAPFree_sphere
    rw [Set.add_subset_iff]
    intro x hx y hy i
    change x i + y i < 3*b
    have := small hx i
    have := small hy i
    omega
  · rw [card_image_of_injOn]
    · exact hc
    · apply Behrend.map_injOn.mono
      intro x hx i
      have := small hx i
      omega

theorem admits {U : Finset ℕ} (h : QuadraticFree U) :
    Erdos142FlexibleRadix.Admits 8 2 0 U := by
  rintro y ⟨p,q,hp,hq,he⟩ hy
  have zero : q=0 := by simpa using hq
  simp only [zero,Polynomial.eval_zero,mul_zero,add_zero] at he
  apply h y hy
  intro j hj
  have identity (x : ℝ) :
      p.eval (x+3)+3*p.eval (x+1)=p.eval x+3*p.eval (x+2) := by
    simp only [Polynomial.eval_eq_sum_range' (n:=3) (by omega : p.natDegree<3),
      sum_range_succ, sum_range_zero]
    ring
  have evals := identity (j:ℝ)
  have v3 := he (j+3) (by omega)
  have v2 := he (j+2) (by omega)
  have v1 := he (j+1) (by omega)
  have v0 := he j (by omega)
  push_cast at v3 v2 v1
  rw [← v3, ← v2, ← v1, ← v0] at evals
  exact_mod_cast evals

end Erdos142QuarticAlphabet
