import Mathlib
import Erdos142MidpointHoles
import Erdos142FourierRegularity

/-! Progression pullback and scale optimization for Hunter's midpoint-potential question. -/

open Finset Filter
open scoped Topology

namespace Erdos142Hunter

/-- Each nonconstant three-term arithmetic progression in `S` has a midpoint
second difference at least one. -/
def UnitGap (S : Finset ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S →
    1 ≤ F a + F (a+2*d) - 2*F (a+d)

private lemma cast_site {A : Finset ℕ} {x : ℤ} (hx : x ∈ A.image ((↑) : ℕ → ℤ)) :
    0 ≤ x ∧ x.toNat ∈ A := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ⟨by positivity, by simpa using ha⟩

/-- Restrict the bounds of a natural-indexed potential to surviving integer sites. -/
theorem bounds_cast {A : Finset ℕ} {T : Finset ℤ} {F : ℕ → ℝ} {H : ℝ}
    (hT : T ⊆ A.image ((↑) : ℕ → ℤ)) (hf : ∀ x ∈ A, 0 ≤ F x ∧ F x ≤ H) :
    ∀ x ∈ T, 0 ≤ F x.toNat ∧ F x.toNat ≤ H := by
  intro x hx
  exact hf _ (cast_site (hT hx)).2

/-- Every centered integer move in the surviving set lifts to an ordinary
nonconstant progression with the same second difference. -/
theorem unitGap_cast {A : Finset ℕ} {T : Finset ℤ} {F : ℕ → ℝ}
    (hT : T ⊆ A.image ((↑) : ℕ → ℤ)) (hg : UnitGap A F) :
    ∀ x ∈ T, ∀ h : ℕ, 0 < h → x-h ∈ T → x+h ∈ T →
      1 ≤ Erdos142MidpointHoles.secondDiff (fun z => F z.toNat) x h := by
  intro x hx h hp hl hr
  obtain ⟨hal,ha⟩ := cast_site (hT hl)
  have hm := (cast_site (hT hx)).2
  have he := (cast_site (hT hr)).2
  have h₁ : (x-(h : ℤ)).toNat+h = x.toNat := by omega
  have h₂ : (x-(h : ℤ)).toNat+2*h = (x+h).toNat := by omega
  have H := hg _ h hp ha (h₁.symm ▸ hm) (h₂.symm ▸ he)
  simpa only [h₁,h₂,Erdos142MidpointHoles.secondDiff] using H

/-- The regularity output needed here is a positive-step affine copy of a
uniform set of length at least the target parameter. -/
def RegularSlices (α : ℝ) (Uniform : Finset ℕ → ℕ → Prop) (E T₀ : ℕ) : Prop :=
  ∀ T ≥ T₀, ∀ N ≥ T^E, ∀ S : Finset ℕ, S ⊆ range N → α ≤ (S.card : ℝ)/N →
    ∃ a q n : ℕ, 0 < q ∧ T ≤ n ∧ Uniform ((range n).filter (fun x => a+x*q ∈ S)) n

/-- The finite graph estimate after restriction to a uniform interval of length `n`. -/
def UniformHeight (Uniform : Finset ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range n → Uniform A n →
    ∀ (F : ℕ → ℝ) (H : ℝ), (∀ x ∈ A, 0 ≤ F x ∧ F x ≤ H) → UnitGap A F →
      (n.sqrt : ℝ)^2 ≤ 8000*H

private theorem pullback_gap {a q n : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}
    (hq : 0 < q) (hF : UnitGap S F) :
    UnitGap ((range n).filter (fun x => a+x*q ∈ S)) (fun x => F (a+x*q)) := by
  intro b d hd h₀ h₁ h₂
  have hz := (mem_filter.mp h₀).2
  have hm := (mem_filter.mp h₁).2
  have he := (mem_filter.mp h₂).2
  rw [Nat.add_mul, ← Nat.add_assoc] at hm
  rw [Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc] at he
  simpa only [Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc] using
    hF (a+b*q) (d*q) (Nat.mul_pos hd hq) hz hm he

/-- A polynomial scale bound for the regularity theorem gives a polynomial lower
bound on the range of a potential with unit midpoint gap. -/
theorem eventual_height_of_regular {α : ℝ} {Uniform : Finset ℕ → ℕ → Prop} {E T₀ : ℕ}
    (hE : 0 < E) (hreg : RegularSlices α Uniform E T₀) (hlocal : UniformHeight Uniform) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N : ℝ) ≤ S.card →
      ∀ (F : ℕ → ℝ) (H : ℝ), (∀ x ∈ S, 0 ≤ F x ∧ F x ≤ H) → UnitGap S F →
        (N : ℝ)^(1/(E : ℝ)) ≤ 64000*H := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hlocal
  let t (N : ℕ) := (N : ℝ)^(1/(E : ℝ))
  have hθ : 0 < 1/(E : ℝ) := by positivity
  have htend : Tendsto t atTop atTop := (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htend.eventually (eventually_ge_atTop ((T₀ : ℝ)+n₀+2))] with N hN ht
  intro S hS hα F H hf hg
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let T := ⌊t N⌋₊
  have hlo : (T : ℝ) ≤ t N := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hhi : t N < (T : ℝ)+1 := Nat.lt_floor_add_one _
  have hT₀ : T₀ ≤ T := by exact_mod_cast (show (T₀ : ℝ) ≤ T by linarith [Nat.cast_nonneg (α := ℝ) n₀])
  have hTn : n₀ ≤ T := by exact_mod_cast (show (n₀ : ℝ) ≤ T by linarith [Nat.cast_nonneg (α := ℝ) T₀])
  have hTpos : 0 < T := by
    exact_mod_cast (show (0 : ℝ) < T by linarith [Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) T₀])
  have hp : (t N)^E = N := by
    simpa only [t, one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) N) hE.ne'
  have hTN : T^E ≤ N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) T) hlo E
    rw [hp] at h
    exact_mod_cast h
  obtain ⟨a,q,n,hq,hn,hu⟩ := hreg T hT₀ N hTN S hS ((le_div_iff₀ hNr).mpr hα)
  let A := (range n).filter (fun x => a+x*q ∈ S)
  have hheight := hn₀ n (hTn.trans hn) A (filter_subset _ _) hu
    (fun x => F (a+x*q)) H (fun x hx => hf _ (mem_filter.mp hx).2) (pullback_gap hq hg)
  have hnpos : 0 < n := hTpos.trans_le hn
  have hspos : (1 : ℝ) ≤ n.sqrt := by
    exact_mod_cast (show 1 ≤ n.sqrt by simpa using Nat.sqrt_le_sqrt (show 1 ≤ n from hnpos))
  have hsn : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have h4 : (n : ℝ) ≤ 4*(n.sqrt : ℝ)^2 := by
    have := (sq_le_sq₀ (by positivity : 0 ≤ (n.sqrt : ℝ)+1) (by positivity : 0 ≤ 2*(n.sqrt : ℝ))).mpr
      (show (n.sqrt : ℝ)+1 ≤ 2*(n.sqrt : ℝ) by linarith)
    nlinarith only [this, hsn]
  have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  change t N ≤ 64000*H
  linarith only [hhi,hTn',hn₁,h4,hheight]

/-- Scaling a bounded potential gives a nonconstant progression with small
midpoint second difference, in the form asked by Hunter. -/
theorem eventual_small_gap_of_regular {α : ℝ} {Uniform : Finset ℕ → ℕ → Prop} {E T₀ : ℕ}
    (hE : 0 < E) (hreg : RegularSlices α Uniform E T₀) (hlocal : UniformHeight Uniform) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N : ℝ) ≤ S.card →
      ∀ f : ℕ → ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
        ∃ a d : ℕ, 0 < d ∧ a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧
          f a + f (a+2*d) - 2*f (a+d) ≤ 128000*(N : ℝ)^(-(1/(E : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventual_height_of_regular hE hreg hlocal] with N hN h
  intro S hS hα f hf
  let w := (N : ℝ)^(1/(E : ℝ))
  have hw : 0 < w := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  rw [Real.rpow_neg (Nat.cast_nonneg N)]
  change ∃ a d : ℕ, 0 < d ∧ a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧
    f a + f (a+2*d) - 2*f (a+d) ≤ 128000*w⁻¹
  by_contra! hnone
  let F (x : ℕ) := f x * (w/128000)
  have hF (x : ℕ) (hx : x ∈ S) : 0 ≤ F x ∧ F x ≤ w/128000 := by
    obtain ⟨hl,hu⟩ := hf x hx
    exact ⟨mul_nonneg hl (by positivity), by simpa [F] using (mul_le_mul_of_nonneg_right hu (show 0 ≤ w/128000 by positivity))⟩
  have hg : UnitGap S F := by
    intro a d hd ha hm he
    have hsmall := hnone a d hd ha hm he
    have h' : 128000 < (f a + f (a+2*d) - 2*f (a+d))*w :=
      (div_lt_iff₀ hw).mp (by simpa [div_eq_mul_inv] using hsmall)
    dsimp [F]
    linarith
  have hcontr := h S hS hα F (w/128000) hF hg
  change w ≤ _ at hcontr
  linarith

/-- At most one square-root cell in a thousand fails the density and Fourier conditions. -/
def RegularCells (δ η : ℝ) (A : Finset ℕ) (n : ℕ) : Prop := by
  classical
  exact 1000*((range n.sqrt).filter (fun i => ¬Erdos142FourierRegularity.Good A n.sqrt i δ η)).card
    ≤ n.sqrt

/-- Fourier regularity supplies the positive-step progressions used by both
conclusions, with the same polynomial scale exponent. -/
theorem of_uniform_cell_height {α δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hlocal : UniformHeight (RegularCells (α-δ) η)) :
    ∃ θ : ℝ, 0 < θ ∧
      (∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N : ℝ) ≤ S.card →
        ∀ (F : ℕ → ℝ) (H : ℝ), (∀ x ∈ S, 0 ≤ F x ∧ F x ≤ H) → UnitGap S F →
          (N : ℝ)^θ ≤ 64000*H) ∧
      (∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ range N → α*(N : ℝ) ≤ S.card →
        ∀ f : ℕ → ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
          ∃ a d : ℕ, 0 < d ∧ a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧
            f a + f (a+2*d) - 2*f (a+d) ≤ 128000*(N : ℝ)^(-θ)) := by
  classical
  obtain ⟨E,T₀,hE,hreg⟩ := Erdos142FourierRegularity.exists_regular_slice (α := α) hδ hη hη₁
  have hr : RegularSlices α (RegularCells (α-δ) η) E T₀ := by
    intro T hT N hN S hS hα
    obtain ⟨a,q,n,hq,_,hn,_,hu⟩ := hreg T hT N hN S hS hα
    exact ⟨a,q,n,hq,hn,hu⟩
  exact ⟨1/(E : ℝ),by positivity,eventual_height_of_regular hE hr hlocal,
    eventual_small_gap_of_regular hE hr hlocal⟩

end Erdos142Hunter
