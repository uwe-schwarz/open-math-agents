import Erdos142BohrKernel

/-! # Recentering two finite convolution averages and counting reflected translates -/

open Finset Erdos142Bohr

namespace Erdos142BohrAverages

variable {G : Type*} [AddCommGroup G]

/-- Pull the part of a translate that lies in a set back to coordinates on the kernel. -/
noncomputable def near (A B : Finset G) (x : G) : Finset G := by
  classical
  exact B.filter fun b => x + b ∈ A

@[simp] theorem mem_near {A B : Finset G} {x b : G} :
    b ∈ near A B x ↔ b ∈ B ∧ x+b ∈ A := by classical simp [near]

theorem near_subset (A B : Finset G) (x : G) : near A B x ⊆ B := by
  classical
  exact filter_subset _ _

/-- Symmetry identifies the convolution average with the density in a translated kernel. -/
theorem avg_eq_near {A B : Finset G} (x : G) (hsym : ∀ b ∈ B, -b ∈ B) :
    avg A B x = ((near A B x).card : ℝ) / B.card := by
  classical
  unfold avg
  congr 2
  apply card_bij (fun b _ => -b)
  · intro b hb
    obtain ⟨hb,ha⟩ := mem_filter.mp hb
    exact mem_near.mpr ⟨hsym b hb, by simpa [sub_eq_add_neg] using ha⟩
  · intro b _ c _ h
    exact neg_injective h
  · intro b hb
    obtain ⟨hb,ha⟩ := mem_near.mp hb
    exact ⟨-b,mem_filter.mpr ⟨hsym b hb,by simpa using ha⟩,neg_neg b⟩

variable [Fintype G]

/-- All the mass of the finite convolution lies in any container of its sumset. -/
theorem mass_in {A H C : Finset G} (hH : H.Nonempty)
    (hAC : ∀ a ∈ A, ∀ h ∈ H, a + h ∈ C) :
    ∑ x ∈ C, avg A H x = (A.card : ℝ) := by
  classical
  rw [← avg_sum A H hH]
  apply sum_subset (subset_univ C)
  intro x _ hx
  simp [avg]
  left
  intro h hmem ha
  exact hx (by simpa using hAC (x-h) ha h hmem)

variable [DecidableEq G]

/-- A lower bound on the mass in the smaller domain after accounting for its outer collar. -/
theorem mass_in_lower {A H B C : Finset G} (hH : H.Nonempty)
    (hAC : ∀ a ∈ A, ∀ h ∈ H, a + h ∈ C) :
    (A.card : ℝ) - (C \ B).card ≤ ∑ x ∈ B, avg A H x := by
  have ha := mass_in hH hAC
  have hcap : ∑ x ∈ C \ B, avg A H x ≤ ((C \ B).card : ℝ) := by
    simpa using sum_le_sum (s := C \ B) (fun x _ => avg_le_one A H x)
  have hcs : C ⊆ B ∪ (C \ B) := by intro x hx; simp only [mem_union, mem_sdiff]; tauto
  have hsplit := sum_le_sum_of_subset_of_nonneg (f := avg A H) hcs (fun x _ _ => avg_nonneg A H x)
  have hd : Disjoint B (C \ B) := disjoint_left.mpr fun _ hb hcb => (mem_sdiff.mp hcb).2 hb
  rw [sum_union hd, ha] at hsplit
  linarith

/-- Either one of two kernel scales gains density, or they have a common dense translate. -/
theorem two_scales {A B Bplus H J : Finset G} {α η : ℝ}
    (hB : B.Nonempty) (hH : H.Nonempty) (hJ : J.Nonempty)
    (hAH : ∀ a ∈ A, ∀ h ∈ H, a+h ∈ Bplus)
    (hAJ : ∀ a ∈ A, ∀ j ∈ J, a+j ∈ Bplus)
    (hden : α * B.card ≤ (A.card : ℝ))
    (hleak : ((Bplus \ B).card : ℝ) ≤ η * B.card) :
    (∃ x ∈ B, α+η < avg A H x ∨ α+η < avg A J x) ∨
      ∃ x ∈ B, α-3*η ≤ avg A H x ∧ α-3*η ≤ avg A J x := by
  classical
  by_cases hg : ∃ x ∈ B, α+η < avg A H x ∨ α+η < avg A J x
  · exact Or.inl hg
  right
  push Not at hg
  have hmH := mass_in_lower (B := B) hH hAH
  have hmJ := mass_in_lower (B := B) hJ hAJ
  have htotal : (2*α-2*η) * (B.card : ℝ) ≤
      ∑ x ∈ B, (avg A H x + avg A J x) := by
    rw [sum_add_distrib]
    linarith only [hmH,hmJ,hden,hleak]
  obtain ⟨x,hx,ht⟩ : ∃ x ∈ B, 2*α-2*η ≤ avg A H x + avg A J x := by
    by_contra! hf
    have hs := sum_lt_sum_of_nonempty hB hf
    simp only [sum_const, nsmul_eq_mul] at hs
    linarith
  obtain ⟨h₁,h₂⟩ := hg x hx
  exact ⟨x,hx,by linarith,by linarith⟩

/-- The average over the reflected translate remains large in the absence of an increment. -/
theorem counting_baseline {A1 B0 Bplus K A2 : Finset G} {α η : ℝ}
    (hK : K.Nonempty) (hAK : ∀ a ∈ A1, ∀ h ∈ K, a+h ∈ Bplus)
    (hleak : ((Bplus \ B0).card : ℝ) ≤ η * B0.card)
    (hden : (α-η) * B0.card ≤ (A1.card : ℝ))
    (hcap : ∀ x ∈ Bplus, avg A1 K x ≤ α+η)
    (href : ∀ v ∈ A2, ∀ u ∈ A1, 2 • v-u ∈ Bplus)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ α^2/100) :
    (α/2) * A1.card * A2.card ≤ ∑ v ∈ A2, ∑ u ∈ A1, avg A1 K (2 • v-u) := by
  classical
  have hs : Bplus ⊆ B0 ∪ (Bplus \ B0) := by intro x hx; simp only [mem_union, mem_sdiff]; tauto
  have hb0 : (Bplus.card : ℝ) ≤ B0.card + ((Bplus \ B0).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hm := mass_in hK hAK
  have hl' : η ≤ 1 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]
  have hbp : (Bplus.card : ℝ) ≤ (1+η)*B0.card := by linarith
  have herr : ∑ x ∈ Bplus, (α+η - avg A1 K x) ≤ (4*η)*B0.card := by
    rw [sum_sub_distrib,hm]
    simp only [sum_const, nsmul_eq_mul]
    have hB0 : (0:ℝ) ≤ B0.card := by positivity
    have hprod : (α+η)*(1+η) - (α-η) ≤ 4*η := by
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hα'),mul_nonneg hη (sub_nonneg.mpr hl')]
    nlinarith only [mul_le_mul_of_nonneg_right hprod hB0,
      mul_le_mul_of_nonneg_left hbp (add_nonneg hα hη), hden]
  have hηα : η ≤ α/2 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]
  have hsmall : (4*η) * B0.card ≤ (α/2) * A1.card := by
    have hsα : 4*η ≤ (α/2)*(α-η) := by
      nlinarith [mul_nonneg hα (sub_nonneg.mpr hηα)]
    exact (mul_le_mul_of_nonneg_right hsα (by positivity : (0:ℝ) ≤ B0.card)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ α/2))
  have per (v : G) (hv : v ∈ A2) : (α/2)*A1.card ≤ ∑ u ∈ A1, avg A1 K (2 • v-u) := by
    have inj : Set.InjOn (fun u : G => 2 • v-u) (A1 : Set G) := by
      intro a _ b _ h
      exact sub_right_inj.mp h
    have hsub : A1.image (fun u => 2 • v-u) ⊆ Bplus := by
      rintro _ hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact href v hv u hu
    have hb := sum_le_sum_of_subset_of_nonneg (f := fun x => α+η - avg A1 K x) hsub
      (fun x hx _ => sub_nonneg.mpr (hcap x hx))
    rw [sum_image (fun _ ha _ hb h => inj ha hb h),sum_sub_distrib] at hb
    simp only [sum_const,nsmul_eq_mul] at hb
    have hn : 0 ≤ η * (A1.card : ℝ) := by positivity
    linarith only [hb,herr,hsmall,hn]
  have hh := sum_le_sum (s := A2) per
  simpa only [sum_const,nsmul_eq_mul,mul_comm (A2.card : ℝ)] using hh

end Erdos142BohrAverages
