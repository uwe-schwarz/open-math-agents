import Erdos142PolynomialRecurrence
import Erdos142PolarizedRadii
import Erdos142StencilRadix
import Erdos142StackCounting

/-! The inner radix layer for powers of two. The arithmetic constraint is
a polynomial of the shift, and a two-periodic radius is sufficient. -/

open Finset Polynomial Erdos142PolynomialShell Erdos142PolarizedRadii
  Erdos142StencilRadix Erdos142PolynomialRadix Erdos142StackCounting

namespace Erdos142InnerPolynomial

theorem alternating_values {k : ℕ} (v : ℕ → ℝ)
    (h : ∀ j, j+2 < k → v (j+2)=v j) :
    ∃ R T : ℝ, ∀ j < k, v j=R+(-1:ℝ)^j*T := by
  refine ⟨(v 0+v 1)/2,(v 0-v 1)/2,fun j => ?_⟩
  induction j using Nat.twoStepInduction with
  | zero => intro _; norm_num; ring
  | one => intro _; norm_num; ring
  | more j ih _ =>
    intro hj
    rw [h j hj, ih (by omega),pow_add]
    norm_num

private noncomputable abbrev ShiftKernel (D : ℕ) : ℝ[X] := ((stencil D).map (Int.castRingHom ℝ))

private def HasRec (k D : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ j, j+2*D < k → ∑ u : Fin (2*D+1), (ShiftKernel D).coeff u.val*z (j+u.val)=0

private def HasRep (k D : ℕ) (z : ℕ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], P.natDegree ≤ D ∧ Q.natDegree ≤ D-2 ∧
    ∀ j < k, z j=P.eval (j:ℝ)+(-1:ℝ)^j*Q.eval (j:ℝ)

private theorem digits {D n b k : ℕ} (hb : 0<b)
    (equiv : ∀ z, HasRep k D z ↔ HasRec k D z) (x : ℕ → Fin n → ℕ)
    (y : ℕ → ℕ) (hy : Model k D y)
    (hx : ∀ j < k, x j ∈ Behrend.box n b)
    (hpack : ∀ j < k, Behrend.map (radix D*b) (x j)=y j) :
    ∃ P Q : Fin n → ℝ[X], (∀ i, (P i).natDegree ≤ D) ∧ (∀ i, (Q i).natDegree ≤ D-2) ∧
      ∀ j < k, ∀ i, (x j i : ℝ)=trajectory P Q j i := by
  classical
  have hyrec := (equiv (fun j => (y j:ℝ))).mp hy
  have each (i : Fin n) : HasRep k D (fun j => (x j i:ℝ)) := by
    apply (equiv _).mpr
    intro j hj
    have hr := hyrec j hj
    have hreal : ∑ u : Fin (2*D+1), ((stencil D).coeff u.val:ℝ) *
        (Behrend.map (radix D*b) (x (j+u.val)) : ℝ)=0 := by
      have local_eq (u : Fin (2*D+1)) : Behrend.map (radix D*b) (x (j+u.val))=y (j+u.val) :=
        hpack _ (by have := u.isLt; omega)
      simpa only [local_eq, ShiftKernel, coeff_map, Int.coe_castRingHom] using hr
    have hint : ∑ u : Fin (2*D+1), (stencil D).coeff u.val *
        (Behrend.map (radix D*b) (x (j+u.val)) : ℤ)=0 := by exact_mod_cast hreal
    have hv := reflect_stencil hb (fun u : Fin (2*D+1) => x (j+u.val))
      (fun u => hx _ (by have := u.isLt; omega)) hint i
    simp only [ShiftKernel,coeff_map,Int.coe_castRingHom]
    exact_mod_cast hv
  choose P Q hp hq hh using each
  exact ⟨P,Q,hp,hq,fun j hj i => hh i j hj⟩

private theorem inner_of_recurrence {k D : ℕ} (hD : 2 ≤ D)
    (equiv : ∀ z, HasRep k D z ↔ HasRec k D z)
    (flat : ∀ {ι : Type} [Fintype ι] (P Q : ι → ℝ[X]),
      (∀ i, (P i).natDegree ≤ D) → (∀ i, (Q i).natDegree ≤ D-2) →
      (∀ j, j+2 < k → (∑ i, (trajectory P Q (j+2) i)^2)=∑ i, (trajectory P Q j i)^2) →
      ∀ j, trajectory P Q (j+2)=trajectory P Q j) :
    Step (Admissible k D) (Admissible k (2*D)) (radix D) := by
  apply counting_step (Nat.zero_lt_of_lt (one_lt_radix D)) (admissible_singleton _ _ _)
    (fun _ _ t hp hu => crop_admissible t hp hu)
  intro n b t K S A hb hs data y hy hmem
  have witness (j : ℕ) : ∃ (x : Fin n → ℕ) (s : ℕ), j < k →
      x∈Behrend.box n b ∧ s∈S ∧ Behrend.map (radix D*b) x=y j ∧
        (∑ i, (x i)^2)+K=t+s := by
    by_cases hj : j < k
    · obtain ⟨x,hx,s,hmem,he,hw⟩ := data _ (hmem j hj)
      exact ⟨x,s,fun _ => ⟨hx,hmem,he,hw⟩⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose x s hw using witness
  obtain ⟨P,Q,hP,hQ,hcoord⟩ := digits hb equiv x y hy (fun j hj => (hw j hj).1)
    (fun j hj => (hw j hj).2.2.1)
  have hm := model_energy hD x P Q hP hQ hcoord s t K (fun j hj => (hw j hj).2.2.2)
  have hper := hs s hm (fun j hj => (hw j hj).2.1)
  have flatnorm (j : ℕ) (hj : j+2 < k) :
      (∑ i, (trajectory P Q (j+2) i)^2)=∑ i, (trajectory P Q j i)^2 := by
    have h₁ := (hw (j+2) hj).2.2.2
    have hj' : j < k := by omega
    have h₂ := (hw j hj').2.2.2
    rw [hper j hj] at h₁
    have hn : (∑ i, (x (j+2) i)^2)=∑ i, (x j i)^2 := by omega
    simp only [← hcoord (j+2) hj,← hcoord j hj']
    exact_mod_cast hn
  have hflat := flat P Q hP hQ flatnorm
  intro j hj
  have hj' : j < k := by omega
  have same : x (j+2)=x j := by
    funext i
    have hne : (x (j+2) i:ℝ) = x j i := by rw [hcoord _ hj,hcoord _ hj',hflat j]
    exact_mod_cast hne
  rw [← (hw _ hj).2.2.1, ← (hw _ hj').2.2.1,same]

theorem degree_lt_succ_iff (P : ℝ[X]) (d : ℕ) :
    P.degree < ((d+1 : ℕ) : WithBot ℕ) ↔ P.natDegree ≤ d := by
  by_cases hp : P=0
  · simp [hp]
  rw [degree_eq_natDegree hp]
  exact_mod_cast Nat.lt_succ_iff

/-- At every degree D≥2, this reduced radix transfers the energy model
at degree 2D to the digit model at degree D over at least 4D samples. -/
theorem inner_step {k D : ℕ} (hD : 2 ≤ D) (hk : 4*D ≤ k) :
    Step (Admissible k D) (Admissible k (2*D)) (radix D) := by
  apply inner_of_recurrence hD
  · intro z
    have e := Erdos142PolynomialRecurrence.represents_iff_recurrence (D+1) (D-1) k z
    have hsize : D+1+(D-1)=2*D := by omega
    rw [hsize] at e
    have hpoly : ShiftKernel D = Erdos142PolynomialRecurrence.kernel (D+1) (D-1) := by
      simp [ShiftKernel,stencil,Erdos142PolynomialRecurrence.kernel]
    dsimp [HasRep,HasRec]
    rw [hpoly,← e]
    have hs : D-1=D-2+1 := by omega
    simp only [degree_lt_succ_iff,hs,degree_lt_succ_iff]
  · intro ι _ P Q hP hQ hflat j
    obtain ⟨R,T,he⟩ := alternating_values (fun j => ∑ i, (trajectory P Q j i)^2) hflat
    have h := polynomial_shell_alternating (s := D-1) (D := D) P Q (by omega) (by omega)
      hP (by simpa only [Nat.sub_sub] using hQ) (by omega) he
    funext i
    obtain ⟨hp,hq⟩ := h i
    unfold trajectory
    conv_lhs => rw [hp,hq]
    conv_rhs => rw [hp,hq]
    simp [pow_add]

end Erdos142InnerPolynomial
