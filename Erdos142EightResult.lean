import Erdos142EightRadix
import Erdos142EightAsymptotic

/-! A quantitative eight-term lower bound for the interval extremum in Erdős problem 142. -/

namespace Erdos142Eight

open Filter Real

theorem eight_lower {c : ℝ} (hc : 3*(4*log 2*log 3)^(1/3 : ℝ)<c) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)*exp (-c*(log N)^(1/3 : ℝ)) ≤ eightNumber N :=
  eventually_lower_of_two_radix_optimized finite_eight_bound hc

/-- A version stated entirely in terms of subsets of the original interval. -/
theorem eight_lower_interval {c : ℝ} (hc : 3*(4*log 2*log 3)^(1/3 : ℝ)<c) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ APFree S ∧
      (N : ℝ)*exp (-c*(log N)^(1/3 : ℝ)) ≤ S.card := by
  filter_upwards [eight_lower hc] with N hN
  obtain ⟨A,hA,ha,hcard⟩ := eightNumber_spec N
  let S := A.image Nat.succ
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp (hA hx)⟩
  · intro a d h
    have h₀ := h 0 (by decide)
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h₀
    have hpos : 0<a := by simp only [Nat.zero_mul, Nat.add_zero] at hz; omega
    apply ha (a-1) d
    intro j hj
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (h j hj)
    have : a-1+j*d=x := by omega
    simpa [this] using hx
  · have : S.card=A.card := Finset.card_image_of_injective _ Nat.succ_injective
    rwa [this,hcard]

end Erdos142Eight
