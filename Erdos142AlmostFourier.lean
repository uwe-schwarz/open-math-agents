import Erdos142AlmostPeriods
import Erdos142BohrSpectral

/-! Fourier refinement of a set of almost periods by averaging shifts from one fixed basepoint. -/

noncomputable section
namespace Erdos142AlmostFourier
open Finset ZMod Erdos142FourierPairs Erdos142Bohr Erdos142BohrSpectral Erdos142AlmostPeriods
variable {P : ℕ} [NeZero P]

def hat (f : ZMod P → ℝ) := dft (fun x => (f x : ℂ))

theorem hat_average (H : Finset (ZMod P)) (f : ZMod P → ℝ) (k : ZMod P) :
    hat (average H f) k = mean H k * hat f k := by
  have e : (fun x => (average H f x : ℂ)) =
      fun x => (H.card : ℂ)⁻¹ * conv (indicator H) (fun y => (f y : ℂ)) x := by
    funext x
    simp [average, conv, indicator, ite_mul, ← sum_filter, div_eq_inv_mul]
  rw [hat,e, dft_const_mul]
  simp only [dft_conv,mean,hat,mul_assoc]

theorem hat_ind (S : Finset (ZMod P)) : hat (ind S) = dft (indicator S) := by
  unfold hat
  congr 1
  funext x
  by_cases hx : x∈S <;> simp [indicator,ind,hx]

theorem hat_avg (L A : Finset (ZMod P)) (k : ZMod P) :
    hat (avg L A) k = mean A k * dft (indicator L) k := by
  have h : avg L A = average A (ind L) := by funext x; exact avg_eq .. 
  rw [h,hat_average,hat_ind]

/-- The broad averaging set controls the total absolute Fourier mass. -/
theorem fourier_mass (Y Z L : Finset (ZMod P)) (hY : Y.Nonempty) :
    ∑ k, ‖hat (average Y (avg L Z)) k‖ ≤
      (P:ℝ) * (1+(L.card:ℝ)/Y.card) := by
  have pos : 0<(Y.card:ℝ) := by exact_mod_cast hY.card_pos
  have hle : ∑ k, ‖hat (average Y (avg L Z)) k‖ ≤
      (Y.card:ℝ)⁻¹ * ∑ k, (‖dft (indicator Y) k‖^2 + ‖dft (indicator L) k‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [hat_average,hat_avg,norm_mul,norm_mul,mean,norm_mul,norm_inv,Complex.norm_natCast,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ‖dft (indicator Y) k‖ * ‖dft (indicator L) k‖ := by
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (mean_norm_le Z k)
      _ ≤ _ := by nlinarith [sq_nonneg (‖dft (indicator Y) k‖-‖dft (indicator L) k‖),
                              sq_nonneg ‖dft (indicator Y) k‖,sq_nonneg ‖dft (indicator L) k‖]
  rw [sum_add_distrib,←energy,←energy,energy_dft,energy_dft,energy_indicator,energy_indicator] at hle
  apply hle.trans
  apply le_of_eq
  field_simp

def walk (X : Finset (ZMod P)) (b : ZMod P) (f : ZMod P → ℝ) : ℕ → ZMod P → ℝ
  | 0 => f
  | n+1 => fun t => average X (walk X b f n) (t+b)

theorem walk_transform (X : Finset (ZMod P)) (b : ZMod P) (f : ZMod P → ℝ) (n : ℕ) (k : ZMod P) :
    ‖hat (walk X b f n) k‖ = ‖mean X k‖^n * ‖hat f k‖ := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h := norm_dft_translate (fun t => (average X (walk X b f n) t : ℂ)) (-b) k
    simp only [sub_neg_eq_add] at h
    change ‖dft (fun t => (average X (walk X b f n) (t+b) : ℂ)) k‖ = _
    rw [h]
    change ‖hat (average X (walk X b f n)) k‖ = _
    rw [hat_average,norm_mul,ih,pow_succ]
    ring

theorem walk_close {X : Finset (ZMod P)} {b : ZMod P} (hb : b∈X) (f : ZMod P → ℝ)
    {e : ℝ} (h : ∀ u∈X, ∀ v∈X, ∀ t, |f (t+u-v)-f t|≤e) (n : ℕ) (t : ZMod P) :
    |walk X b f n t-f t| ≤ n*e := by
  have pos : 0<(X.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
  induction n generalizing t with
  | zero => simp [walk]
  | succ n ih =>
    have hsub : walk X b f (n+1) t-f t =
        (∑ x∈X, (walk X b f n (t+b-x)-f t)) / X.card := by
      simp [walk,average,sum_sub_distrib,nsmul_eq_mul,sub_div,pos.ne']
    rw [hsub,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _x∈X, ((n:ℝ)*e+e) := by
        apply sum_le_sum
        intro x hx
        exact (abs_sub_le _ (f (t+b-x)) _).trans (add_le_add (ih _) (h b hb x hx t))
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- Fourier inversion bounds a translate difference by its weighted Fourier mass. -/
theorem translate_le (f : ZMod P → ℝ) (t z : ZMod P) :
    (P:ℝ)*|f (t+z)-f t| ≤ ∑ k, ‖hat f k‖*‖stdAddChar (k*z)-1‖ := by
  have inv (s : ZMod P) : (P:ℂ)*(f s:ℂ) = ∑ k, stdAddChar (k*s)*hat f k := by
    have v := congrFun (dft_dft (fun x => (f x : ℂ))) (-s)
    simpa [hat,dft_apply,smul_eq_mul] using v.symm
  have e : (P:ℂ)*((f (t+z):ℂ)-(f t:ℂ)) =
      ∑ k, stdAddChar (k*t) * hat f k * (stdAddChar (k*z)-1) := by
    rw [mul_sub,inv,inv,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [mul_add,AddChar.map_add_eq_mul]
    ring
  have he := congrArg norm e
  rw [norm_mul,Complex.norm_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  rw [he]
  simpa [norm_mul,AddChar.norm_apply] using norm_sum_le univ
    (fun k => stdAddChar (k*t)*hat f k*(stdAddChar (k*z)-1))

/-- Translates of the iterated average have variation controlled by the absolute Fourier mass. -/
theorem walk_variation (X : Finset (ZMod P)) (b : ZMod P) (f : ZMod P → ℝ)
    {ν T : ℝ} (hν : 0≤ν) (hm : ∑ k, ‖hat f k‖ ≤ (P:ℝ)*T) (n : ℕ) (t z : ZMod P)
    (hz : ∀ k, (1:ℝ)/2≤‖mean X k‖ → ‖stdAddChar (k*z)-1‖≤ν) :
    |walk X b f n (t+z)-walk X b f n t| ≤ (ν+2*((1:ℝ)/2)^n)*T := by
  let g := walk X b f n
  have tr := translate_le g t z
  have main : (P:ℝ)*|g (t+z)-g t| ≤ (ν+2*((1:ℝ)/2)^n)*((P:ℝ)*T) := by
    apply tr.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [show g=walk X b f n by rfl,walk_transform]
    have lo : ‖mean X k‖^n≤1 := pow_le_one₀ (norm_nonneg _) (mean_norm_le X k)
    have loc : ‖mean X k‖^n*‖stdAddChar (k*z)-1‖ ≤ ν+2*((1:ℝ)/2)^n := by
      by_cases a : (1:ℝ)/2≤‖mean X k‖
      · have u := mul_le_mul lo (hz k a) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
        linarith [show (0:ℝ)≤((1:ℝ)/2)^n by positivity]
      · have u := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge a) n
        have ph : ‖stdAddChar (k*z)-1‖≤2 := (norm_sub_le ..).trans (by norm_num [AddChar.norm_apply])
        have a' := mul_le_mul u ph (norm_nonneg _) (by positivity)
        linarith only [a',hν]
    calc
      _ = (‖mean X k‖^n * ‖stdAddChar (k*z)-1‖)*‖hat f k‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right loc (norm_nonneg _)
  have pos : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  rw [mul_left_comm _ (P:ℝ)] at main
  have mid := le_of_mul_le_mul_left main pos
  exact mid

/-- All shifts annihilating the half-large spectrum are genuine uniform almost periods. -/
theorem spectrum_period {X : Finset (ZMod P)} (hX : X.Nonempty) (f : ZMod P → ℝ)
    {e ν T : ℝ} (hν : 0≤ν) (he : ∀ u∈X, ∀ v∈X, ∀ t, |f (t+u-v)-f t|≤e)
    (hm : ∑ k, ‖hat f k‖ ≤ (P:ℝ)*T) (n : ℕ) (t z : ZMod P)
    (hz : ∀ k, (1:ℝ)/2≤‖mean X k‖ → ‖stdAddChar (k*z)-1‖≤ν) :
    |f (t+z)-f t| ≤ 2*n*e + (ν+2*((1:ℝ)/2)^n)*T := by
  obtain ⟨b,hb⟩ := hX
  let g := walk X b f n
  have mid := walk_variation X b f hν hm n t z hz
  have h1 := walk_close hb f he n (t+z)
  have h2 := walk_close hb f he n t
  rw [abs_sub_comm] at h1
  exact (abs_sub_le _ (g (t+z)) _).trans (by
    have step := abs_sub_le (g (t+z)) (g t) (f t)
    dsimp [g] at *
    linarith)

end Erdos142AlmostFourier
