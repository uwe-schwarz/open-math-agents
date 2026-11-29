import Erdos142RealLayers

/-! Signed logarithmic powers in optimal-scale packing estimates. -/
namespace Erdos142SignedScale

open Finset Real Filter
open Erdos142RealLayers (ScaleWith Transfer)

abbrev Scale (P : Finset ℕ → Prop) (m : ℕ) (I w : ℝ) : Prop :=
  ScaleWith P m (fun t => t^I) w

/-- Each tag contributes one power of the continuous dimension, including
when the terminal slab supplies a negative power. -/
theorem lift {P Q : Finset ℕ → Prop} {m J H : ℕ} {I B w : ℝ} (hm : 0 < m)
    (hB : 1 < B) (h : Transfer P Q B H J) (inner : Scale Q m I w) :
    Scale P (m+1) ((J:ℝ)+I) (2*log B*w) := by
  have nonneg : ∀ᶠ t : ℝ in atTop, 0 ≤ t^I := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using rpow_nonneg ht I
  have hh := Erdos142RealLayers.lift_with hm hB h inner nonneg
  intro u v D hu hv hD hcost
  obtain ⟨C,hC,hrec⟩ := hh u v D hu hv hD hcost
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hrec] with t ht rec
  have ht' : 0 < t := by linarith
  simpa only [rpow_add ht',rpow_natCast] using rec

theorem endpoint {P : Finset ℕ → Prop} {m : ℕ} {I w : ℝ} (hm : 0 < m) (hw : 0 < w)
    (s : Scale P m I w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((m:ℝ)⁻¹)
      ∃ A : Finset ℕ, A⊆range N ∧ P A ∧
        (N:ℝ) ≤ C*t^I*exp ((m:ℝ)*w^((m:ℝ)⁻¹)*t)*A.card :=
  Erdos142RealLayers.endpoint_with (g:=fun t : ℝ => t^I) hm hw s

/-- Finite terminal packing with an independent-coordinate slab gain. -/
def Slab (P : Finset ℕ → Prop) (B : ℝ) : Prop :=
  ∃ F : ℝ, 0 < F ∧ ∀ᶠ b : ℕ in atTop, ∀ n N : ℕ, 0 < n → n^2 ≤ b →
    0 < N → N ≤ b^n → ∃ A : Finset ℕ, A ⊆ range N ∧ P A ∧
      F*(N:ℝ)*min 1 (sqrt n/(b:ℝ)^2) ≤ B^n*A.card

/-- At every real scale the terminal dimension contributes the inverse
square-root of the scale to the loss, including at smaller integer inputs. -/
theorem terminal {P : Finset ℕ → Prop} {B : ℝ} (hB : 1 < B) (h : Slab P B) :
    Scale P 2 (-(1/2:ℝ)) (2*log B) := by
  intro u v D hu hv hD hcost
  obtain ⟨F,hF,htransfer⟩ := h
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp htransfer
  let a := v/log B
  let p := v/2
  have hl := log_pos hB
  have ha : 0<a := div_pos hv hl
  have hp : 0<p := by dsimp [p]; positivity
  have hav : a*log B=v := div_mul_cancel₀ _ hl.ne'
  have hap : a*p=u := by
    dsimp [a,p]
    field_simp
    linarith
  let C := 16*B/(F*sqrt a)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Erdos142RealLayers.layer_parameters (m:=1) (by decide) ha hp hD b₀]
    with t ht params N hN hsize
  have ht' : 0<t := by linarith
  obtain ⟨n,b,hn,hn',large,sq,fit,hbu⟩ := params N (by simpa [hap] using hsize)
  have hn0 : 0 < (n:ℝ) := (mul_pos ha ht').trans_le hn
  have hnNat : 0 < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnNat
  have hsq : (n:ℝ)^2 ≤ b := by exact_mod_cast sq
  have hb1 : (1:ℝ) ≤ b := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hb : 0 < (b:ℝ) := by linarith
  have hsqrtn : sqrt n ≤ (n:ℝ) := by
    have hs := sq_sqrt hn0.le
    have hs1 : 1 ≤ sqrt n := by simpa using sqrt_le_sqrt hn1
    nlinarith
  have hrat : sqrt n/(b:ℝ)^2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hb)]
    nlinarith [sq_nonneg ((n:ℝ)-1),sq_nonneg ((b:ℝ)-1)]
  obtain ⟨A,hA,hP,hfin⟩ := hb₀ b large n N hnNat sq hN fit
  rw [min_eq_right hrat, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hb)] at hfin
  have hs : sqrt a*sqrt t ≤ sqrt n := by
    rw [← sqrt_mul ha.le]
    exact sqrt_le_sqrt hn
  have hhigh : B^n ≤ B*exp (v*t) := calc
    _ = exp ((n:ℝ)*log B) := by rw [exp_nat_mul,exp_log (by linarith)]
    _ ≤ exp ((a*t+1)*log B) := by gcongr
    _ = _ := by
      rw [show (a*t+1)*log B=log B+v*t by rw [← hav]; ring,exp_add,exp_log (by linarith)]
  have hexp : (exp (p*t))^2=exp (v*t) := by
    rw [←exp_nat_mul]
    congr 1
    dsimp [p]
    ring
  have hb2 : (b:ℝ)^2 ≤ 16*exp (v*t) := calc
    _ ≤ (4*exp (p*t))^2 := by gcongr; simpa using hbu
    _ = _ := by rw [mul_pow,hexp]; ring
  have hnum : F*(N:ℝ)*(sqrt a*sqrt t) ≤ 16*B*exp (2*v*t)*A.card := calc
    _ ≤ F*(N:ℝ)*sqrt n := by gcongr
    _ ≤ (B^n*A.card)*(b:ℝ)^2 := hfin
    _ ≤ ((B*exp (v*t))*A.card)*(16*exp (v*t)) := by gcongr
    _ = _ := by rw [show 2*v*t=v*t+v*t by ring,exp_add]; ring
  refine ⟨A,hA,hP,?_⟩
  change (N:ℝ) ≤ C*t^(-(1/2:ℝ))*exp ((2:ℝ)*v*t)*A.card
  rw [rpow_neg ht'.le, ← sqrt_eq_rpow]
  calc
    (N:ℝ) = (F*(N:ℝ)*(sqrt a*sqrt t))/(F*sqrt a*sqrt t) := by field_simp
    _ ≤ (16*B*exp (2*v*t)*A.card)/(F*sqrt a*sqrt t) := by gcongr
    _ = _ := by dsimp [C]; ring

/-- Conversion from the equivalent inverse-density-power normalization. -/
theorem slab_of_inv {P : Finset ℕ → Prop} {B F : ℝ} (hB : 0 < B) (hF : 0 < F)
    (h : ∀ᶠ b : ℕ in atTop, ∀ n N : ℕ, 0 < n → n^2 ≤ b → 0 < N → N ≤ b^n →
      ∃ A : Finset ℕ, A ⊆ range N ∧ P A ∧
        F*(N:ℝ)*(B⁻¹)^n*min 1 (sqrt n/(b:ℝ)^2) ≤ A.card) : Slab P B := by
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with b hb n N hn hs hN hfit
  obtain ⟨A,hA,hP,hfin⟩ := hb n N hn hs hN hfit
  refine ⟨A,hA,hP,?_⟩
  rw [inv_pow] at hfin
  simpa [mul_assoc,mul_comm,mul_left_comm,hB.ne'] using
    mul_le_mul_of_nonneg_left hfin (pow_nonneg hB.le n)

end Erdos142SignedScale
