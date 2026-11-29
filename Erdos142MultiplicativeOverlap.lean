import Erdos142ShapeSpectrum

/-! Multiplicative overlap estimates for translations of a source and its masks. -/
noncomputable section
namespace Erdos142MultiplicativeOverlap
open Finset Erdos142FourierPairs Erdos142AffineComparison
open scoped Classical ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

def mean (f : ZMod p → ℂ) : ℂ := (∑ x, f x) / p

private theorem sum_eq_mean (f : ZMod p → ℂ) : ∑ x, f x = (p : ℂ) * mean f := by
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold mean
  field_simp

private theorem sum_center (f : ZMod p → ℂ) : ∑ x, (f x - mean f) = 0 := by
  simp [sum_sub_distrib, nsmul_eq_mul, sum_eq_mean f, ZMod.card]

private theorem energy_center (f : ZMod p → ℂ) :
    energy (fun x => f x - mean f) ≤ energy f := by
  let m := mean f
  have id : energy (fun x => f x - m) + (p : ℝ) * ‖m‖ ^ 2 = energy f := by
    apply Complex.ofReal_injective
    simp only [energy, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, ← map_sum,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [sum_eq_mean f]
    dsimp only [m]
    rw [map_mul, map_natCast]
    ring
  linarith only [id, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg ‖m‖)]

/-- The identity multiplier anomaly costs at most one copy of the
total affine second moment. -/
theorem concurrent (f w : ZMod p → ℂ) :
    (∑ u : ZMod p, ∑ t : ZMod p,
      ‖probe (fun x => f x - mean f) w (u, (u-1)*t)‖^2) ≤
      2 * (p : ℝ) * energy f * energy w := by
  let f₀ (x : ZMod p) := f x - mean f
  let P (u b : ZMod p) := ‖probe f₀ w (u,b)‖^2
  have all : (∑ u : ZMod p, ∑ b : ZMod p, P u b) = (p:ℝ)*energy f₀*energy w := by
    simpa only [Fintype.sum_prod_type, P] using Erdos142AffineComparison.variance f₀ w (sum_center f)
  have row (u : ZMod p) (hu : u ∈ univ.erase 1) :
      (∑ t : ZMod p, P u ((u-1)*t)) = ∑ b : ZMod p, P u b :=
    Equiv.sum_comp (Equiv.mulLeft₀ (u-1) (sub_ne_zero.mpr (mem_erase.mp hu).1)) (P u)
  have cs : P 1 0 ≤ energy f₀ * energy w := by
    have h := norm_sum_le univ (fun x : ZMod p => w x*f₀ x)
    simp only [norm_mul] at h
    have s := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)
    simpa only [P,probe,one_mul,add_zero,energy,mul_comm (∑ x, ‖w x‖^2)] using s
  have lim := sum_le_sum_of_subset_of_nonneg (erase_subset (1:ZMod p) univ)
    (f := fun u => ∑ b : ZMod p, P u b) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  rw [all] at lim
  change (∑ u : ZMod p, ∑ t : ZMod p, P u ((u-1)*t)) ≤ _
  rw [← sum_erase_add _ _ (mem_univ (1:ZMod p)), sum_congr rfl row]
  simp only [sub_self,zero_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h := add_le_add lim (mul_le_mul_of_nonneg_left cs (Nat.cast_nonneg p))
  have cmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (energy_center f)
    (Nat.cast_nonneg p)) (show 0 ≤ energy w from sum_nonneg (fun _ _ => sq_nonneg _))
  change (p:ℝ)*energy f₀*energy w ≤ _ at cmp
  linarith only [h,cmp]

/-- A moving linear combination may choose arbitrary phases depending on the
translation. Only the sum of the uniform coefficient bounds enters. -/
theorem mix {ι : Type*} (I : Finset ι) (f w : ι → ZMod p → ℂ)
    (c : ι → ZMod p → ℂ) (bound : ι → ℝ)
    (hc : ∀ i ∈ I, ∀ t, ‖c i t‖ ≤ bound i) :
    (∑ u : ZMod p, ∑ t : ZMod p, ‖∑ i ∈ I, c i t *
      probe (fun x => f i x - mean (f i)) (w i) (u,(u-1)*t)‖^2) ≤
    2 * (p:ℝ) * (∑ i ∈ I, bound i) * ∑ i ∈ I, bound i * energy (f i) * energy (w i) := by
  let P (i : ι) (u t : ZMod p) :=
    probe (fun x => f i x - mean (f i)) (w i) (u,(u-1)*t)
  let B := ∑ i ∈ I, bound i
  have hn (i) (hi : i ∈ I) := (norm_nonneg _).trans (hc i hi 0)
  have bn : 0 ≤ B := sum_nonneg hn
  have point (u t : ZMod p) : ‖∑ i ∈ I, c i t * P i u t‖^2 ≤
      B * ∑ i ∈ I, bound i * ‖P i u t‖^2 := by
    have triangle := norm_sum_le I (fun i => c i t * P i u t)
    simp only [norm_mul] at triangle
    have ub := triangle.trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hc i hi t)
      (norm_nonneg (P i u t))))
    apply (pow_le_pow_left₀ (norm_nonneg _) ub 2).trans
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hn
      (fun i hi => mul_nonneg (hn i hi) (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ u : ZMod p, ∑ t : ZMod p, B * ∑ i ∈ I, bound i * ‖P i u t‖^2 :=
      sum_le_sum (fun u _ => sum_le_sum (fun t _ => point u t))
    _ = B * ∑ i ∈ I, bound i * (∑ u : ZMod p, ∑ t : ZMod p, ‖P i u t‖^2) := by
      simp_rw [←mul_sum]
      congr 1
      have row (u : ZMod p) : (∑ t : ZMod p, ∑ i ∈ I, bound i * ‖P i u t‖^2) =
          ∑ i ∈ I, bound i * ∑ t : ZMod p, ‖P i u t‖^2 := by
        rw [sum_comm]
        simp only [←mul_sum]
      simp_rw [row]
      rw [sum_comm]
      simp only [←mul_sum]
    _ ≤ B * ∑ i ∈ I, bound i * (2*(p:ℝ)*energy (f i)*energy (w i)) := by
      apply mul_le_mul_of_nonneg_left _ bn
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (concurrent (f i) (w i)) (hn i hi))
    _ = _ := by
      have fac (i : ι) : bound i * (2*(p:ℝ)*energy (f i)*energy (w i)) =
          (2*(p:ℝ))*(bound i*energy (f i)*energy (w i)) := by ring
      simp only [fac, ←mul_sum, B]
      ring

private theorem mean_combo {ι : Type*} (I : Finset ι) (w : ι → ZMod p → ℂ) (c : ι → ℂ) :
    mean (fun x => ∑ i ∈ I, c i * w i x) = ∑ i ∈ I, c i * mean (w i) := by
  unfold mean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,mul_div_assoc]

private theorem bilinear {ι : Type*} (I : Finset ι) (f w : ι → ZMod p → ℂ)
    (c d : ι → ℂ) (v : FieldPair p) :
    probe (fun x => (∑ i ∈ I, c i * f i x) - mean (fun q => ∑ i ∈ I, c i*f i q))
      (fun x => ∑ j ∈ I, d j * w j x) v =
    ∑ z ∈ I ×ˢ I, (c z.1 * d z.2) * probe (fun x => f z.1 x - mean (f z.1)) (w z.2) v := by
  rw [mean_combo,sum_product]
  unfold probe
  have expand (x : ZMod p) : (∑ j ∈ I, d j * w j x) *
      ((∑ i ∈ I, c i*f i (v.1*x+v.2)) - ∑ i ∈ I, c i*mean (f i)) =
      ∑ i ∈ I, ∑ j ∈ I, (c i*d j)*(w j x*(f i (v.1*x+v.2)-mean (f i))) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_sum]

/-- The variance of the translated multiplicative overlaps of a modulated
source. The coefficient sum is raised to the fourth power irrespective of
the number of summands used for the mask. -/
theorem quadrature {ι : Type*} (I : Finset ι) (f : ι → ZMod p → ℂ) (c : ι → ZMod p → ℂ)
    (b : ι → ℝ) (s : ℝ) (h : ∀ i ∈ I, ∀ t, ‖c i t‖ ≤ b i)
    (he : ∀ i ∈ I, energy (f i) ≤ s) :
    let F (t x : ZMod p) := ∑ i ∈ I, c i t * f i x
    (∑ u : ZMod p, ∑ t : ZMod p, ‖probe (fun x => F t x - mean (F t)) (F t)
      (u,(u-1)*t)‖^2) ≤ 2*(p:ℝ)*s^2*(∑ i ∈ I, b i)^4 := by
  classical
  dsimp only
  let J := I ×ˢ I
  let B (z : ι × ι) := b z.1 * b z.2
  have nn (i : ι) (hi : i ∈ I) : 0 ≤ b i := (norm_nonneg _).trans (h i hi 0)
  have bn (z : ι × ι) (hz : z ∈ J) : 0 ≤ B z :=
    mul_nonneg (nn _ (mem_product.mp hz).1) (nn _ (mem_product.mp hz).2)
  have bsum : (∑ z ∈ J, B z) = (∑ i ∈ I, b i)^2 := by
    simp [J,B,sum_product,←mul_sum,←sum_mul,pow_two]
  have cabs (z : ι × ι) (hz : z ∈ J) (t : ZMod p) :
      ‖c z.1 t*c z.2 t‖ ≤ B z := by
    rw [norm_mul]
    exact mul_le_mul (h _ (mem_product.mp hz).1 _) (h _ (mem_product.mp hz).2 _)
      (norm_nonneg _) (nn _ (mem_product.mp hz).1)
  have bound := mix J (fun z => f z.1) (fun z => f z.2)
    (fun z t => c z.1 t*c z.2 t) B cabs
  simp_rw [bilinear]
  apply bound.trans
  have term (z : ι × ι) (hz : z ∈ J) : B z * energy (f z.1) * energy (f z.2) ≤ B z * s^2 := by
    rw [mul_assoc,pow_two]
    apply mul_le_mul_of_nonneg_left _ (bn z hz)
    have en (i : ι) : 0 ≤ energy (f i) := sum_nonneg (fun _ _ => sq_nonneg _)
    exact mul_le_mul (he _ (mem_product.mp hz).1) (he _ (mem_product.mp hz).2)
      (en _) ((en _).trans (he _ (mem_product.mp hz).1))
  have total := sum_le_sum term
  rw [←sum_mul,bsum] at total
  rw [bsum]
  apply (mul_le_mul_of_nonneg_left total (by positivity)).trans
  exact le_of_eq (by ring)

/-- The translate of S inside the prescribed mask U. -/
def guarded (S U : Finset (ZMod p)) (t : ZMod p) := U.filter (fun x => x-t ∈ S)

private theorem self_probe (B : Finset (ZMod p)) (u t : ZMod p) :
    let F (x : ZMod p) := indicator B (x+t)
    probe (fun x => F x - mean F) F (u,(u-1)*t) =
      (((Erdos142ShapeSpectrum.overlap B u 0:ℝ) - density B*B.card : ℝ) : ℂ) := by
  let F (x : ZMod p) := indicator B (x+t)
  have eq := Equiv.sum_comp (Equiv.addRight t) (indicator B)
  simp only [Equiv.coe_addRight] at eq
  have m : mean F = (density B:ℂ) := by
    dsimp [mean,F]
    rw [eq]
    simp [indicator,density]
  change probe (fun x => F x - mean F) F _ = _
  rw [m]
  have e (x : ZMod p) : u*x+(u-1)*t+t=u*(x+t) := by ring
  simp only [probe,F,e]
  have tr := Equiv.sum_comp (Equiv.addRight t)
    (fun x : ZMod p => indicator B x*(indicator B (u*x)-(density B:ℂ)))
  simp only [Equiv.coe_addRight] at tr
  rw [tr]
  simp only [Erdos142ShapeSpectrum.overlap,add_zero,indicator,ite_mul,one_mul,zero_mul,
    ←sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

/-- Simultaneous fluctuation over all translations and multipliers for a
hard mask with an additive-character expansion. The unrestricted source S
may be chosen independently of the mask's Fourier coefficients. -/
theorem masked (S U : Finset (ZMod p)) (I : Finset (ZMod p)) (a : ZMod p → ℂ)
    (expansion : ∀ x, indicator U x = ∑ i ∈ I, a i * ZMod.stdAddChar (i*x)) :
    (∑ u : ZMod p, ∑ t : ZMod p,
      ((Erdos142ShapeSpectrum.overlap (guarded S U t) u 0:ℝ) -
        density (guarded S U t)*(guarded S U t).card)^2) ≤
      2 * (p:ℝ) * (S.card:ℝ)^2 * (∑ i ∈ I, ‖a i‖)^4 := by
  let f (i x : ZMod p) := indicator S x * ZMod.stdAddChar (i*x)
  let c (i t : ZMod p) := a i * ZMod.stdAddChar (i*t)
  have h (i : ZMod p) (_ : i ∈ I) (t : ZMod p) : ‖c i t‖ ≤ ‖a i‖ := by
    simp only [c,norm_mul,AddChar.norm_apply,mul_one,le_refl]
  have he (i : ZMod p) (_ : i ∈ I) : energy (f i) ≤ S.card := by
    simpa only [energy,f,norm_mul,AddChar.norm_apply,mul_one] using (energy_indicator S).le
  have eq (t x : ZMod p) : (∑ i ∈ I, c i t*f i x) = indicator (guarded S U t) (x+t) := by
    have id : indicator (guarded S U t) (x+t) = indicator S x*indicator U (x+t) := by
      by_cases hs : x ∈ S <;> by_cases hu : x+t ∈ U <;> simp [guarded,indicator,hs,hu]
    rw [id,expansion,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [f,c,mul_add,AddChar.map_add_eq_mul]
    ring
  have b := quadrature I f c (fun i => ‖a i‖) S.card h he
  dsimp only at b
  simp_rw [eq] at b
  simpa only [self_probe, Complex.norm_real, Real.norm_eq_abs,sq_abs] using b

end Erdos142MultiplicativeOverlap
