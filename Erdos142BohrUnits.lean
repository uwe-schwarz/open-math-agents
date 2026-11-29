import Erdos142BohrGeometry

/-! Transport Bohr frequencies and annuli under multiplication by minus two. -/

noncomputable section
namespace Erdos142BohrUnits

open Finset Erdos142BohrGeometry
variable {P : ℕ} [Fact P.Prime]

def negDoubleFreq (Γ : Finset (ZMod P)) : Finset (ZMod P) :=
  Γ.image (fun γ => γ / (-2))

private theorem two_nz (hP : 2<P) : (2:ZMod P) ≠ 0 := by
  intro e
  have h : ((2:ℕ):ZMod P) = 0 := by simpa using e
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt hP, ZMod.val_zero] at this
  omega

theorem negDouble_inj (hP : 2<P) :
    Function.Injective (fun x : ZMod P => -(2*x)) := by
  intro x y h
  exact mul_left_cancel₀ (two_nz hP) (neg_inj.mp h)

theorem negDouble_freq_card (hP : 2<P) (Γ : Finset (ZMod P)) :
    (negDoubleFreq Γ).card = Γ.card := by
  apply card_image_of_injective
  intro x y eq
  exact (div_left_inj₀ (neg_ne_zero.mpr (two_nz hP))).mp eq

theorem negDouble_bohr (hP : 2<P) (Γ : Finset (ZMod P)) (r : ℝ) :
    (bohr Γ r).image (fun x => -(2*x)) = bohr (negDoubleFreq Γ) r := by
  ext x
  have htwo := two_nz hP
  have ht : (-2:ZMod P) ≠ 0 := neg_ne_zero.mpr (two_nz hP)
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    apply mem_bohr.mpr
    intro w hw
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hw
    have e : γ / (-2) * -(2*y) = γ*y := by field_simp [htwo]
    simpa only [e] using mem_bohr.mp hy γ hγ
  · intro hx
    refine mem_image.mpr ⟨x/(-2), ?_, ?_⟩
    · apply mem_bohr.mpr
      intro γ hγ
      have h := mem_bohr.mp hx (γ/(-2)) (mem_image_of_mem _ hγ)
      simpa only [div_mul_eq_mul_div, mul_div_assoc] using h
    · field_simp [htwo]

theorem negDouble_bohr_card (hP : 2<P) (Γ : Finset (ZMod P)) (r : ℝ) :
    (bohr (negDoubleFreq Γ) r).card = (bohr Γ r).card := by
  rw [← negDouble_bohr hP, card_image_of_injective _ (negDouble_inj hP)]

theorem negDouble_diff_card (hP : 2<P) (Γ : Finset (ZMod P)) (a b : ℝ) :
    (bohr (negDoubleFreq Γ) a \ bohr (negDoubleFreq Γ) b).card =
      (bohr Γ a \ bohr Γ b).card := by
  rw [← negDouble_bohr hP, ← negDouble_bohr hP, ← image_sdiff _ _ (negDouble_inj hP),
    card_image_of_injective _ (negDouble_inj hP)]

end Erdos142BohrUnits
