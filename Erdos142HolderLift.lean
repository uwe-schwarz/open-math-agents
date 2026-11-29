import Erdos142Unbalancing
import Erdos142BohrKernel

/-! # A localized convolution moment is bounded by an autocorrelation moment -/

noncomputable section
namespace Erdos142HolderLift

open Finset ZMod Erdos142FourierPairs Erdos142Unbalancing Erdos142Bohr

variable {q : ℕ} [NeZero q]

/-- Real convolution, unnormalized. -/
def rconv (f g : ZMod q → ℝ) (t : ZMod q) : ℝ := ∑ y, f y*g (t-y)

theorem dft_rconv (f g : ZMod q → ℝ) (k : ZMod q) :
    dft (fun x => (rconv f g x:ℂ)) k =
      dft (fun x => (f x:ℂ)) k * dft (fun x => (g x:ℂ)) k := by
  have e : (fun x => (rconv f g x:ℂ)) = conv (fun x => (f x:ℂ)) (fun x => (g x:ℂ)) := by
    funext x
    simp [rconv,conv]
  rw [e,dft_conv]

theorem spectral_rconv {f g : ZMod q → ℝ} (hf : Spectral f) (hg : Spectral g) :
    Spectral (rconv f g) := by
  intro k
  obtain ⟨a,ha,ea⟩ := hf k
  obtain ⟨b,hb,eb⟩ := hg k
  exact ⟨a*b,mul_nonneg ha hb, by rw [dft_rconv,ea,eb,Complex.ofReal_mul]⟩

/-- Fourier majorization by a function with nonnegative real coefficients. -/
def Major (f g : ZMod q → ℝ) : Prop :=
  ∀ k, ∃ a : ℝ, 0≤a ∧ dft (fun x => (g x:ℂ)) k = a ∧ ‖dft (fun x => (f x:ℂ)) k‖≤a

theorem major_self {f : ZMod q → ℝ} (hf : Spectral f) : Major f f := by
  intro k
  obtain ⟨a,ha,he⟩ := hf k
  exact ⟨a,ha,he,by rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]⟩

theorem major_square (f : ZMod q → ℝ) : Major (rconv f f) (corr f f) := by
  intro k
  refine ⟨_,sq_nonneg _,dft_autocorr f k,?_⟩
  rw [dft_rconv,norm_mul,pow_two]

theorem major_shift {f g : ZMod q → ℝ} (hfg : Major f g) (t : ZMod q) :
    Major (fun x => f (x+t)) g := by
  intro k
  obtain ⟨a,ha,eg,ef⟩ := hfg k
  refine ⟨a,ha,eg,?_⟩
  simpa only [sub_neg_eq_add] using
    (norm_dft_translate (fun x => (f x:ℂ)) (-t) k).le.trans ef

theorem major_mul {f₁ f₂ g₁ g₂ : ZMod q → ℝ} (h1 : Major f₁ g₁) (h2 : Major f₂ g₂) :
    Major (fun x => f₁ x*f₂ x) (fun x => g₁ x*g₂ x) := by
  choose a ha ea ma using h1
  choose b hb eb mb using h2
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  intro k
  let S := ∑i,a i*b (k-i)
  have hs : 0≤S := sum_nonneg (fun i _ => mul_nonneg (ha i) (hb _))
  refine ⟨S/q,div_nonneg hs hq.le,?_,?_⟩
  · have h := congrFun (dft_product (fun x => (g₁ x:ℂ)) (fun x => (g₂ x:ℂ))) k
    simp only [conv,ea,eb] at h
    push_cast
    rw [eq_div_iff hq']
    simpa only [S,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm (q:ℂ)] using h.symm
  · have h := congrFun (dft_product (fun x => (f₁ x:ℂ)) (fun x => (f₂ x:ℂ))) k
    have e : ‖(q:ℂ)*dft (fun x => (f₁ x:ℂ)*(f₂ x:ℂ)) k‖ ≤ S := by
      rw [← h]
      apply (norm_sum_le _ _).trans
      exact sum_le_sum (fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (ma i) (mb _) (norm_nonneg _) (ha i))
    rw [norm_mul,Complex.norm_natCast] at e
    push_cast
    exact (le_div_iff₀ hq).mpr (by linarith only [e])

/-- Shifting the convolution inside a positively weighted even moment loses
nothing when it is replaced by the unshifted difference correlation. -/
theorem shifted {ν : ZMod q → ℝ} (hs : Spectral ν) (f : ZMod q → ℝ)
    (t : ZMod q) (p : ℕ) :
    |moment ν (fun x => rconv f f (x+t)) p| ≤ moment ν (corr f f) p := by
  let a := fun x => rconv f f (x+t)
  let b := corr f f
  have h (j : ℕ) : Major (fun x => ν x*a x^j) (fun x => ν x*b x^j) := by
    induction j with
    | zero => simpa using major_self hs
    | succ j ih =>
      simpa only [pow_succ,mul_assoc] using major_mul ih (major_shift (major_square f) t)
  obtain ⟨u,_,eq,le⟩ := h p 0
  rw [dft_apply_zero] at eq le
  have e : moment ν b p = u := by exact_mod_cast eq
  change _ ≤ moment ν b p
  rw [e]
  simpa only [moment,a,Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_sum] using le

/-- A larger neighborhood covers every shift of the input window by the
support of the smoothing measure. This costs only its cardinality ratio. -/
theorem local_lift {B Bplus : Finset (ZMod q)} {ν f : ZMod q → ℝ} (p : ℕ)
    (hp : Even p) (hν : Spectral ν) (hw : ∀x, 0≤ν x) (ht : ∑x,ν x=1)
    (hs : ∀x∈B, ∀z,0<ν z → x-z∈Bplus) :
    ∑ x∈B,(rconv f f x)^p ≤ (Bplus.card:ℝ)*moment ν (corr f f) p := by
  let F := fun x => (rconv f f x)^p
  have hm (t : ZMod q) : (∑ z,ν z*F (z+t)) ≤ moment ν (corr f f) p :=
    (le_abs_self _).trans (shifted hν f t p)
  have hs' (z : ZMod q) (hz : 0<ν z) : ∑ x∈B,F x ≤ ∑ t∈Bplus,F (z+t) := by
    have hsub : B.image (fun x => x-z) ⊆ Bplus := by
      intro t h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact hs x hx z hz
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun t => F (z+t)) hsub
      (fun t _ _ => hp.pow_nonneg _)
    rw [sum_image (by intro x _ y _ he; exact sub_left_injective he)] at h
    simpa only [add_comm z, sub_add_cancel] using h
  calc
    ∑ x∈B,F x = ∑ z,ν z*(∑x∈B,F x) := by rw [←sum_mul,ht,one_mul]
    _ ≤ ∑ z,ν z*(∑t∈Bplus,F (z+t)) := by
      apply sum_le_sum
      intro z _
      by_cases hn : ν z=0
      · simp [hn]
      exact mul_le_mul_of_nonneg_left (hs' z (lt_of_le_of_ne (hw z) (Ne.symm hn))) (hw _)
    _ = ∑t∈Bplus,∑z,ν z*F (z+t) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑_t∈Bplus,moment ν (corr f f) p := sum_le_sum (fun t _ => hm t)
    _ = _ := by simp [nsmul_eq_mul]

end Erdos142HolderLift
