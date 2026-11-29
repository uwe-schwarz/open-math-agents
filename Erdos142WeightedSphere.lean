import Erdos142QuarticAlphabet

/-! One digit sphere simultaneously excludes polynomial paths and weighted midpoint triples. -/

noncomputable section
namespace Erdos142WeightedSphere
open Polynomial Finset Erdos142FlexibleRadix Erdos142PolynomialShell

def WeightedFree (J : ℕ) (U : Finset ℕ) : Prop :=
  ∀ x∈U, ∀ y∈U, ∀ z∈U, J*x+y=(J+1)*z → x=z

theorem alphabet {k D J : ℕ} (hk : 2*D<k) (hj : 0<J) (budget : J+1 ≤ radix D 0)
    (n b : ℕ) (hb : 0<b) :
    ∃ U : Finset ℕ, U⊆range ((radix D 0*b)^n) ∧
      (Admits k D 0 U ∧ WeightedFree J U) ∧ b^n ≤ (n*(b-1)^2+1)*U.card := by
  classical
  obtain ⟨r,_,hc,_⟩ := Erdos142EightShell.exists_large_eight_shell n b
  let S := Behrend.sphere n b r
  let f := Behrend.map (radix D 0*b) (n:=n)
  have small {x : Fin n → ℕ} (hx : x∈S) (i : Fin n) : x i < b :=
    Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
  have hbase : b≤radix D 0*b := Nat.le_mul_of_pos_left _ (one_lt_radix D 0).le
  have nrg {x : Fin n → ℕ} (hx : x∈S) : ∑ i, (x i:ℝ)^2=(r:ℝ) := by
    exact_mod_cast (show ∑ i, (x i)^2=r from (mem_filter.mp hx).2)
  refine ⟨S.image f,?_,⟨?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Erdos142Eight.map_lt_pow (fun i => (small hx i).trans_le hbase))
  · intro z fit hz
    have pick (j : ℕ) : ∃ x : Fin n → ℕ, j<k → x∈S ∧ f x=z j := by
      by_cases h : j<k
      · obtain ⟨x,hx,he⟩ := mem_image.mp (hz j h)
        exact ⟨x,fun _ => ⟨hx,he⟩⟩
      · exact ⟨0,fun hj => (h hj).elim⟩
    choose x hx using pick
    obtain ⟨P,Q,hP,hQ,vals⟩ := lift_digits (a:=0) (s:=0) le_rfl hb x z fit
      (fun j hj => Behrend.sphere_subset_box (hx j hj).1) (fun j hj => (hx j hj).2)
    have zero (i) : Q i=0 := by simpa using hQ i
    simp only [trajectory,zero,eval_zero,mul_zero,add_zero] at vals
    have polys := ordinary_sphere hk P hP (r:ℝ) (fun j hj => by
      simpa only [← vals j hj] using nrg (hx j hj).1)
    have pos : 0<k := by omega
    change ∀ j<k, z j=z 0
    intro j hj
    have eqx : x j=x 0 := by
      funext i
      apply Nat.cast_injective (R:=ℝ)
      rw [vals j hj,vals 0 pos,polys i,eval_C,eval_C]
    rw [← (hx j hj).2, ← (hx 0 pos).2, eqx]
  · intro X hX Y hY Z hZ e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
    have eqm : f (J • x + y)=f ((J+1) • z) := by simpa only [map_add,map_nsmul,smul_eq_mul] using e
    have big := Nat.mul_le_mul_right b budget
    have eqv := Behrend.map_injOn (x₁:=J • x+y) (x₂:=(J+1) • z) (d:=radix D 0*b)
      (fun i => by
        change J*x i + y i < _
        have := Nat.mul_le_mul_left J (small hx i).le
        have := small hy i
        rw [add_mul,one_mul] at big
        omega)
      (fun i => by
        change (J+1)*z i < _
        exact (Nat.mul_lt_mul_of_pos_left (small hz i) (by omega)).trans_le big) eqm
    have eqr (i : Fin n) : (J:ℝ)*x i+y i=((J:ℝ)+1)*z i := by
      exact_mod_cast (show J*x i+y i=(J+1)*z i from congrFun eqv i)
    have ident (i : Fin n) : (J:ℝ)*((x i:ℝ)-y i)^2=
        ((J:ℝ)+1)*((J:ℝ)*(x i:ℝ)^2+(y i:ℝ)^2)-((J:ℝ)+1)^2*(z i:ℝ)^2 := by
      have t := congrArg (fun v : ℝ => v^2) (eqr i)
      linear_combination -t
    have sum : ∑ i, (J:ℝ)*((x i:ℝ)-y i)^2=0 := by
      simp only [ident,sum_sub_distrib,← mul_sum,sum_add_distrib,nrg hx,nrg hy,nrg hz]
      ring
    have Jpos : 0<(J:ℝ) := by exact_mod_cast hj
    have eqxy (i : Fin n) : (x i:ℝ)=y i := by
      have h := single_le_sum (f:=fun l : Fin n => (J:ℝ)*((x l:ℝ)-y l)^2)
        (fun l _ => mul_nonneg Jpos.le (sq_nonneg _)) (mem_univ i)
      rw [sum] at h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h Jpos) (sq_nonneg _)))
    apply congrArg f
    funext i
    apply Nat.cast_injective (R:=ℝ)
    have e := eqr i
    rw [←eqxy i] at e
    exact mul_left_cancel₀ (show (J:ℝ)+1≠0 by linarith) (by linarith)
  · rw [card_image_of_injOn]
    · exact hc
    · apply Behrend.map_injOn.mono
      intro x hx i
      exact (small hx i).trans_le hbase

end Erdos142WeightedSphere
