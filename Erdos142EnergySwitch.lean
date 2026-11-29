import Erdos142AlmostFourier
import Erdos142SiftShift
import Erdos142SiftIncrement

/-! Switching from a popular-difference indicator to the autocorrelation before Fourier refinement. -/

noncomputable section
namespace Erdos142EnergySwitch
open Finset ZMod Erdos142AlmostPeriods Erdos142AlmostFourier Erdos142Bohr
open Erdos142BohrSpectral Erdos142FourierPairs Erdos142Sifting Erdos142SiftShift
open Erdos142Unbalancing
open scoped Pointwise
variable {P : ℕ} [NeZero P]

def count (A : Finset (ZMod P)) (t : ZMod P) : ℝ := diffCount A t

theorem count_mass (A : Finset (ZMod P)) :
    ∑ k, ‖hat (count A) k‖ = (P:ℝ)*A.card := by
  have eq : count A=corr (ind A) (ind A) := funext fun x => (autocorr_indicator A x).symm
  have h (k) : ‖hat (count A) k‖ = ‖dft (indicator A) k‖^2 := by
    rw [eq,hat,dft_autocorr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖hat (ind A) k‖^2=_
    rw [hat_ind]
  simp only [h]
  change energy (dft (indicator A)) = _
  rw [energy_dft,energy_indicator]

theorem pair_mass (A Y Z : Finset (ZMod P)) :
    ∑ k, ‖hat (average Y (average Z (count A))) k‖ ≤ (P:ℝ)*A.card := by
  rw [←count_mass]
  apply sum_le_sum
  intro k _
  simp only [hat_average,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (mean_norm_le Y k)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mean_norm_le Z k))

theorem avg_mono_fun (H : Finset (ZMod P)) {f g : ZMod P → ℝ} (h : ∀x,f x≤g x) (t) :
    average H f t ≤ average H g t :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

theorem avg_const {H : Finset (ZMod P)} (hH : H.Nonempty) (a : ℝ) (t) :
    average H (fun _ => a) t=a := by
  simp [average,nsmul_eq_mul, hH.card_pos.ne',mul_div_cancel_left₀]

theorem avg_scalar (H : Finset (ZMod P)) (a : ℝ) (f : ZMod P → ℝ) (t) :
    average H (fun z => a*f z) t=a*average H f t := by
  simp only [average,←mul_sum,mul_div_assoc]

theorem avg_comm (H J : Finset (ZMod P)) (f : ZMod P → ℝ) (t) :
    average H (average J f) t=average J (average H f) t := by
  simp only [average,←sum_div,div_div]
  rw [mul_comm (J.card:ℝ),sum_comm]
  congr 1
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  congr 1
  abel

theorem avg_walk (C X : Finset (ZMod P)) (b : ZMod P) (f : ZMod P → ℝ) (n) (t) :
    average C (walk X b f n) t = walk X b (average C f) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change average C (fun z => average X (walk X b f n) (z+b)) t = _
    have e : average C (fun z => average X (walk X b f n) (z+b)) t =
        average C (average X (walk X b f n)) (t+b) := by
      simp only [average,show ∀ c : ZMod P,t-c+b=t+b-c by intro c; abel]
    rw [e,avg_comm]
    rw [funext ih]; rfl

theorem walk_le (X : Finset (ZMod P)) (b : ZMod P) {f g : ZMod P → ℝ} (h : ∀x,f x≤g x)
    (n) (t) : walk X b f n t ≤ walk X b g n t := by
  induction n generalizing t with
  | zero => exact h t
  | succ n ih => exact avg_mono_fun X ih _

theorem walk_scalar (X : Finset (ZMod P)) (b : ZMod P) (a : ℝ) (f : ZMod P → ℝ) (n) (t) :
    walk X b (fun z => a*f z) n t = a*walk X b f n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change average X (walk X b (fun z => a*f z) n) (t+b) = _
    rw [funext ih,avg_scalar]; rfl

theorem walk_const {X : Finset (ZMod P)} (hX : X.Nonempty) (b : ZMod P) (a : ℝ) (n) (t) :
    walk X b (fun _ => a) n t = a := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change average X (walk X b (fun _ => a) n) (t+b) = _
    rw [funext ih,avg_const hX]

theorem avg_count (C A : Finset (ZMod P)) (t : ZMod P) :
    average C (count A) t = ∑ a∈A, avg A C (a+t) := by
  have ct (u : ZMod P) : count A u = ∑ a∈A, ind A (a+u) := by
    calc
      _ = ∑ a∈A, if a+u∈A then (1:ℝ) else 0 := (Finset.sum_boole _ _).symm
      _ = _ := by apply sum_congr rfl; intro a _; by_cases k : a+u∈A <;> simp [ind,k]
  simp only [average,ct,avg_eq,←sum_div]
  rw [sum_comm]
  simp only [add_sub_assoc]

/-- An average of a smoothed difference count at the origin is bounded by the best density. -/
theorem payoff (A M Z C X : Finset (ZMod P)) (hM : M.Nonempty) (hZ : Z.Nonempty)
    (hX : X.Nonempty) (b : ZMod P) (n : ℕ) :
    ∃ y, average C (walk X b (average M (average Z (count A))) n) 0 ≤
      (A.card:ℝ)*avg A C y := by
  obtain ⟨y,_,maximal⟩ := (univ : Finset (ZMod P)).exists_max_image (avg A C) univ_nonempty
  let K := (A.card:ℝ)*avg A C y
  have h (t) : average C (count A) t ≤ K := by
    rw [avg_count]
    simpa [K,nsmul_eq_mul] using sum_le_sum (s:=A) (fun a _ => maximal (a+t) (mem_univ _))
  have h' (t) : average C (average M (average Z (count A))) t ≤ K := by
    rw [avg_comm]
    have eq : average C (average Z (count A)) = average Z (average C (count A)) :=
      funext (avg_comm C Z _)
    rw [eq]
    apply (avg_mono_fun M (fun z => (avg_mono_fun Z h z).trans_eq (avg_const hZ K z)) t).trans_eq
    exact avg_const hM K t
  refine ⟨y,?_⟩
  rw [avg_walk]
  exact (walk_le X b h' n 0).trans_eq (walk_const hX b K n 0)

/-- Almost-periods of a bounded indicator give a density increment via the smaller
Fourier mass of its autocorrelation majorant. -/
theorem switched_at_zero (A M Z L X C : Finset (ZMod P)) (hA : A.Nonempty)
    (hM : M.Nonempty) (hZ : Z.Nonempty) (b : ZMod P) (hb : b∈X) (hC : C.Nonempty)
    {T δ e ν : ℝ} (hT : 0≤T) (hν : 0≤ν) (n : ℕ)
    (high : ∀ d∈L,T≤count A d) (hit : 1-δ≤average M (avg L Z) 0)
    (near : |walk X b (average M (avg L Z)) n 0-average M (avg L Z) 0|≤n*e)
    (phase : ∀z∈C,∀k, (1:ℝ)/2≤‖mean X k‖ → ‖stdAddChar (k*(-z))-1‖≤ν) :
    ∀ U : ℝ, (∑k, ‖hat (average M (average Z (count A))) k‖)≤(P:ℝ)*U →
    ∃ y, ((1-δ-n*e)*T-(ν+2*((1:ℝ)/2)^n)*U)/A.card ≤ avg A C y := by
  intro U mass
  let f := average M (avg L Z)
  let g := average M (average Z (count A))
  have q (d) : T*ind L d≤count A d := by
    by_cases hd : d∈L
    · simpa [ind,hd] using high d hd
    · simp [ind,hd,count]
  have lefg (t) : T*f t ≤ g t := by
    have e' : avg L Z = average Z (ind L) := funext fun z => avg_eq .. 
    dsimp [f,g]
    rw [e',←avg_scalar]
    exact avg_mono_fun M (fun z => (avg_scalar Z T (ind L) z).symm ▸ avg_mono_fun Z q z) t
  change |walk X b f n 0-f 0|≤n*e at near
  have zero : (1-δ-n*e)*T ≤ walk X b g n 0 := by
    have h := walk_le X b lefg n 0
    rw [walk_scalar] at h
    change 1-δ≤f 0 at hit
    have a := (abs_le.mp near).1
    have u : 1-δ-(n:ℝ)*e≤walk X b f n 0 := by linarith only [a,hit]
    rw [mul_comm (1-δ-(n:ℝ)*e)]
    exact (mul_le_mul_of_nonneg_left u hT).trans h
  let loss := ν+2*((1:ℝ)/2)^n
  have allz (z) (hz:z∈C) : (1-δ-n*e)*T-loss*U ≤ walk X b g n (-z) := by
    have h := walk_variation X b g hν mass n 0 (-z) (phase z hz)
    rw [zero_add,abs_le] at h
    dsimp [loss]
    linarith only [zero,h.1]
  have av : (1-δ-n*e)*T-loss*U ≤ average C (walk X b g n) 0 := by
    have hc : 0<(C.card:ℝ) := by exact_mod_cast hC.card_pos
    rw [average,le_div_iff₀ hc]
    have u := sum_le_sum (s:=C) (f:=fun _ => (1-δ-n*e)*T-loss*U) allz
    simp only [sum_const,nsmul_eq_mul] at u
    rw [mul_comm _ (C.card:ℝ)]
    simpa only [zero_sub] using u
  obtain ⟨y,hy⟩ := payoff A M Z C X hM hZ ⟨b,hb⟩ b n
  have total := av.trans hy
  have ap : 0<(A.card:ℝ) := by exact_mod_cast hA.card_pos
  refine ⟨y,?_⟩
  apply (div_le_iff₀ ap).mpr
  simpa only [mul_comm (A.card:ℝ)] using total

theorem switched_mass (A M Z L X C : Finset (ZMod P)) (hA : A.Nonempty)
    (hM : M.Nonempty) (hZ : Z.Nonempty) (hX : X.Nonempty) (hC : C.Nonempty)
    {T δ e ν : ℝ} (hT : 0≤T) (hν : 0≤ν) (n : ℕ)
    (high : ∀ d∈L,T≤count A d) (hit : 1-δ≤average M (avg L Z) 0)
    (almost : ∀u∈X,∀v∈X,∀t, |average M (avg L Z) (t+u-v)-average M (avg L Z) t|≤e)
    (phase : ∀z∈C,∀k, (1:ℝ)/2≤‖mean X k‖ → ‖stdAddChar (k*(-z))-1‖≤ν) :
    ∀ U : ℝ, (∑k, ‖hat (average M (average Z (count A))) k‖)≤(P:ℝ)*U →
    ∃ y, ((1-δ-n*e)*T-(ν+2*((1:ℝ)/2)^n)*U)/A.card ≤ avg A C y := by
  obtain ⟨b,hb⟩ := hX
  exact switched_at_zero A M Z L X C hA hM hZ b hb hC hT hν n high hit
    (walk_close hb _ almost n 0) phase

/-- Using the mass of the unsmoothed autocorrelation gives a walk length
linear in the initial logarithmic density deficit. -/
theorem switched_increment (A M Z L X C : Finset (ZMod P)) (hA : A.Nonempty)
    (hM : M.Nonempty) (hZ : Z.Nonempty) (hX : X.Nonempty) (hC : C.Nonempty)
    {T δ e ν : ℝ} (hT : 0≤T) (hν : 0≤ν) (n : ℕ)
    (high : ∀ d∈L,T≤count A d) (hit : 1-δ≤average M (avg L Z) 0)
    (almost : ∀u∈X,∀v∈X,∀t, |average M (avg L Z) (t+u-v)-average M (avg L Z) t|≤e)
    (phase : ∀z∈C,∀k, (1:ℝ)/2≤‖mean X k‖ → ‖stdAddChar (k*(-z))-1‖≤ν) :
    ∃ y, (1-δ-n*e)*T/A.card-(ν+2*((1:ℝ)/2)^n) ≤ avg A C y := by
  obtain ⟨y,hy⟩ := switched_mass A M Z L X C hA hM hZ hX hC hT hν n high hit almost phase
    A.card (pair_mass A M Z)
  have ap : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_pos.ne'
  rw [sub_div,mul_div_cancel_right₀ _ ap] at hy
  exact ⟨y,hy⟩

end Erdos142EnergySwitch
