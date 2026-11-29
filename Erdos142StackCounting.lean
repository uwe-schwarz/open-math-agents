import Erdos142MultiAsymptotic

/-! Composition of finite counting estimates along a stack of nested quadratic shells. -/

namespace Erdos142StackCounting

open Finset Filter Erdos142MultiAsymptotic

/-- A single layer converts a set in the energy interval into a set of packed integers. -/
def Step (P Q : Finset ℕ → Prop) (B : ℕ) : Prop :=
  ∀ n b N : ℕ, 0 < N → N ≤ (B*b)^n → ∀ S : Finset ℕ,
    S ⊆ range (n*(b-1)^2+1) → Q S →
    ∃ T : Finset ℕ, T ⊆ range N ∧ P T ∧
      N*S.card ≤ 4*B^n*(n*(b-1)^2+1)*T.card

/-- The innermost predicate admits a singleton. Each preceding predicate admits a packing step. -/
def Certified (P : ℕ → Finset ℕ → Prop) : List ℕ → ℕ → Prop
  | [], i => P i {0}
  | B :: Bs, i => Step (P i) (P (i+1)) B ∧ Certified P Bs (i+1)

/-- The shell-range cardinalities cancel, leaving one constant loss per packing step. -/
theorem exists_large_of_stack {Bs : List ℕ} {N L i : ℕ} {P : ℕ → Finset ℕ → Prop}
    (h : RadixStack Bs N L) (hN : 0 < N) (hc : Certified P Bs i) :
    ∃ A : Finset ℕ, A ⊆ range N ∧ P i A ∧ N ≤ 4^Bs.length*L*A.card := by
  induction Bs generalizing N L i with
  | nil =>
    cases h
    exact ⟨{0}, by simpa using hN, hc, by simp⟩
  | cons B Bs ih =>
    cases h with
    | cons n b hpack hs =>
      rename_i loss
      let K := n*(b-1)^2+1
      have hK : 0 < K := Nat.zero_lt_succ _
      obtain ⟨S,hS,hQ,hsize⟩ := ih hs hK hc.2
      obtain ⟨T,hT,hP,hlift⟩ := hc.1 n b N hN hpack S hS hQ
      refine ⟨T,hT,hP,?_⟩
      have hcancel : N*K ≤ (4^(B::Bs).length*(B^n*loss)*T.card)*K := calc
        N*K ≤ N*(4^Bs.length*loss*S.card) := Nat.mul_le_mul_left N hsize
        _ = (4^Bs.length*loss)*(N*S.card) := by ring
        _ ≤ (4^Bs.length*loss)*(4*B^n*K*T.card) := Nat.mul_le_mul_left _ hlift
        _ = _ := by simp only [List.length_cons, pow_succ]; ring
      exact Nat.le_of_mul_le_mul_right hcancel hK

/-- Passing from the certified predicates to their common extremal upper envelope. -/
theorem eventually_lower_of_certified {Bs : List ℕ} {i : ℕ} {P : ℕ → Finset ℕ → Prop}
    {f : ℕ → ℕ} {c : ℝ} (hB : ∀ B ∈ Bs, 1 < B) (hc : Certified P Bs i)
    (hf : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → P i A → A.card ≤ f N)
    (hcost : ((Bs.length+1:ℕ):ℝ)*(weight Bs)^(((Bs.length+1:ℕ):ℝ)⁻¹) < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N:ℝ)*Real.exp (-c*(Real.log N)^(((Bs.length+1:ℕ):ℝ)⁻¹)) ≤ f N := by
  apply eventually_lower_of_stack (C := (4:ℝ)^Bs.length) hB _ hcost
  intro N L hN hstack
  obtain ⟨A,hA,hP,hsize⟩ := exists_large_of_stack hstack hN hc
  exact_mod_cast hsize.trans (Nat.mul_le_mul_left _ (hf N A hA hP))

/-- The exact optimized exponential coefficient with a single linear loss
in the final logarithmic scale. -/
theorem exact_lower_of_certified {Bs : List ℕ} {i : ℕ} {P : ℕ → Finset ℕ → Prop}
    {f : ℕ → ℕ} (hB : ∀ B∈Bs, 1<B) (hc : Certified P Bs i)
    (hf : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → P i A → A.card ≤ f N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (Bs.length+1 : ℕ)
      let t := (Real.log N)^m⁻¹
      (N:ℝ) ≤ C*t*Real.exp (m*(weight Bs)^m⁻¹*t)*f N := by
  apply eventually_exact_of_stack (K:=(4:ℝ)^Bs.length) (by positivity) hB
  intro N L hN hstack
  obtain ⟨A,hA,hP,hsize⟩ := exists_large_of_stack hstack hN hc
  exact_mod_cast hsize.trans (Nat.mul_le_mul_left _ (hf N A hA hP))

end Erdos142StackCounting
