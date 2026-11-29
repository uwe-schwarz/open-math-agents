import Erdos142KMBudget

/-! The degree-12 instance of the Bohr-set density iteration. -/

noncomputable section
namespace Erdos142KMIteration

open Real Finset Filter Erdos142BohrGeometry Erdos142Bohr
variable {P : ℕ} [NeZero P]

def shape : Erdos142KMBudget.Shape := ⟨10^40,8,2,by decide,by decide,by decide,by decide⟩

abbrev dyadic := Erdos142KMBudget.dyadic
abbrev scale := Erdos142KMBudget.scale
abbrev rankCost := Erdos142KMBudget.rankCost shape
abbrev retention := Erdos142KMBudget.retention shape
abbrev Step (A : Finset (ZMod P)) := Erdos142KMBudget.Step shape A
abbrev CapBound := Erdos142KMBudget.CapBound 12

theorem log_bound (A : Finset (ZMod P)) (h E : ℕ)
    (hdens : dyadic h≤(A.card:ℝ)/P) (reg : Finset (ZMod P) → ℝ → Prop)
    (base : reg ∅ 1) (step : Step A h reg E) :
    log P ≤ 10^65*((E:ℝ)+1)*((h:ℝ)+1)^12 :=
  Erdos142KMBudget.log_bound shape A h E hdens reg base step

theorem cap_of_steps (A : Finset (ZMod P)) (ne : A.Nonempty) (E : ℕ)
    (steps : ∀ h : ℕ, 1≤h → dyadic h≤(A.card:ℝ)/P →
      ∃ reg : Finset (ZMod P) → ℝ → Prop, reg ∅ 1 ∧ Step A h reg E) :
    log P ≤ 10^75*((E:ℝ)+1)*(1+log ((P:ℝ)/A.card))^12 :=
  Erdos142KMBudget.cap_of_steps shape A ne E steps

theorem invert {L C u : ℝ} (hL : 0≤L) (hC : 0<C) (hu : 1≤u)
    (bound : L≤C*(1+log u)^12) :
    u⁻¹ ≤ exp (1-L^((12:ℝ)⁻¹)/C^((12:ℝ)⁻¹)) :=
  Erdos142KMBudget.invert (by decide) hL hC hu bound

theorem cyclic_bound {C : ℝ} (hC : 0<C) (cap : CapBound C)
    (P : ℕ) (hp : P.Prime) (hP : 2<P) (A : Finset (ZMod P))
    (ne : A.Nonempty) (free : ThreeAPFree (A : Set (ZMod P))) :
    (A.card:ℝ) ≤ P*exp (1-(log P)^((12:ℝ)⁻¹)/C^((12:ℝ)⁻¹)) :=
  Erdos142KMBudget.cyclic_bound (by decide) hC cap P hp hP A ne free

theorem r_three_bound {C : ℝ} (hC : 0<C) (cap : CapBound C) {N : ℕ} (hN : 0<N) :
    (Erdos142General.r 3 N:ℝ) ≤ 4*N*exp (1-(log N)^((12:ℝ)⁻¹)/C^((12:ℝ)⁻¹)) :=
  Erdos142KMBudget.r_three_bound (by decide) hC cap hN

theorem eventually_r_three {C : ℝ} (hC : 0<C) (cap : CapBound C) :
    ∀ᶠ N : ℕ in atTop, (Erdos142General.r 3 N:ℝ) ≤
      N*exp (-((2*C^((12:ℝ)⁻¹))⁻¹)*(log N)^((12:ℝ)⁻¹)) :=
  Erdos142KMBudget.eventually_r_three (by decide) hC cap

end Erdos142KMIteration
