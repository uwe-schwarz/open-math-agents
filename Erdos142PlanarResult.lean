import Erdos142PlanarPacking
import Erdos142SlabAsymptotic

/-! Sharp logarithmic prefactors at the exact certified three- and four-term
coefficients. -/

namespace Erdos142PlanarSlab

open Real Filter Erdos142General Erdos142Torus MeasureTheory

theorem endpoint {k : ℕ} (cert : Certificate k) {ρ : ℝ} (hρ : 0<ρ) (h1 : ρ<1)
    (harea : ρ≤volume.real cert.mask) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*sqrt (sqrt (log N))*exp (-(2*sqrt (log (1/ρ))*sqrt (log N))) ≤ r k N := by
  obtain ⟨F,hF,h⟩ := finite_packing cert hρ harea
  exact Erdos142SlabAsymptotic.exact_lower (r k) hρ h1 hF
    (fun d b N hd hb _ _ => h d b N hd hb)

theorem three_exact :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*sqrt (sqrt (log N))*exp (-(2*sqrt (log (1/certifiedArea))*sqrt (log N))) ≤ r 3 N :=
  endpoint three (by norm_num [certifiedArea]) (by norm_num [certifiedArea]) block_volume_real_lower

theorem four_exact :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*sqrt (sqrt (log N))*exp (-(2*sqrt (log (81/25))*sqrt (log N))) ≤ r 4 N := by
  obtain h := endpoint four (ρ:=(5/9)^2) (by norm_num) (by norm_num) Erdos142FourMask.area.ge
  norm_num at h ⊢
  exact h

end Erdos142PlanarSlab
