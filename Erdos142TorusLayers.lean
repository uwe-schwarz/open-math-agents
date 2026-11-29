import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A finite maximum of weighted positive parts of affine functions. -/

noncomputable section
namespace Erdos142Torus.Layers
open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def value (s m : ι → ℝ) (a u v : ℝ) (i : ι) : ℝ :=
  m i * (a - s i * u - v)

def envelope (s m : ι → ℝ) (a u v : ℝ) : ℝ :=
  max 0 (univ.sup' univ_nonempty (value s m a u v))

theorem nonneg (s m : ι → ℝ) (a u v : ℝ) : 0 ≤ envelope s m a u v := le_max_left ..

theorem term_le (s m : ι → ℝ) (a u v : ℝ) (i : ι) : value s m a u v i ≤ envelope s m a u v :=
  (Finset.le_sup' _ (mem_univ i)).trans (le_max_right ..)

private theorem active {s m : ι → ℝ} {a u v : ℝ} (h : 0 < envelope s m a u v) :
    ∃ i, envelope s m a u v = value s m a u v i := by
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup' univ_nonempty (value s m a u v)
  unfold envelope at h ⊢
  exact ⟨i, (max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl 0)).le).trans hi⟩

theorem midpoint (s m : ι → ℝ) {a ux vx uy vy uz vz : ℝ}
    (hu : ux + uz = 2*uy) (hv : vx + vz = 2*vy) :
    2*envelope s m a uy vy ≤ envelope s m a ux vx + envelope s m a uz vz := by
  by_cases h : 0 < envelope s m a uy vy
  · obtain ⟨i,hi⟩ := active h
    have e : 2*value s m a uy vy i = value s m a ux vx i + value s m a uz vz i := by
      unfold value
      linear_combination (m i * s i) * hu + m i * hv
    linarith [term_le s m a ux vx i, term_le s m a uz vz i]
  · linarith [nonneg s m a ux vx, nonneg s m a uz vz]

/-- A retained endpoint below all affine scores pays a fixed gap for an active midpoint. -/
theorem collar (s m : ι → ℝ) {a ux vx uy vy uq vq gr : ℝ}
    (hu : ux + uq = 2*uy) (hv : vx + vq = 2*vy)
    (hpos : 0 < envelope s m a uy vy) (hout : ∀ i, value s m a uq vq i ≤ -gr) :
    2*envelope s m a uy vy + gr ≤ envelope s m a ux vx := by
  obtain ⟨i,hi⟩ := active hpos
  have e : 2*value s m a uy vy i = value s m a ux vx i + value s m a uq vq i := by
    unfold value
    linear_combination (m i * s i) * hu + m i * hv
  linarith [term_le s m a ux vx i, hout i]

/-- At a wrapped endpoint one surviving affine score dominates all later scores.
Earlier scores vanish on the positive-part envelope under the given slope condition. -/
theorem seam [LinearOrder ι] (s m : ι → ℝ) {a ux vx uy vy η g : ℝ} (j : ι)
    (hs : Antitone s) (sm : ∀ i, 0 ≤ s i) (mm : ∀ i, 0 ≤ m i)
    (hu : 0 ≤ uy) (hv : 0 ≤ vy) (inside : η ≤ a-s j*ux-vx)
    (crossed : a ≤ s j*uy) (margin : g ≤ m j*η)
    (later : ∀ i > j, 2*m i*a+g ≤ m j*η) :
    2*envelope s m a uy vy+g ≤ envelope s m a ux vx := by
  have lo := (mul_le_mul_of_nonneg_left inside (mm j)).trans (term_le s m a ux vx j)
  by_cases h : 0 < envelope s m a uy vy
  · obtain ⟨i,hi⟩ := active h
    have hji : j < i := by
      by_contra! le
      have use := mul_le_mul_of_nonneg_right (hs le) hu
      have bad := mul_nonpos_of_nonneg_of_nonpos (mm i)
        (by linarith : a-s i*uy-vy ≤ 0)
      rw [hi] at h
      exact (not_lt_of_ge bad) h
    have cap := mul_le_mul_of_nonneg_left (show a-s i*uy-vy ≤ a by nlinarith [mul_nonneg (sm i) hu]) (mm i)
    rw [hi]
    unfold value
    linarith [later i hji]
  · linarith

end Erdos142Torus.Layers
