import Erdos142RealLayers
import Erdos142QuadraticPacking
import Erdos142MaskedResult

/-! Two successive Chinese-remainder constructions, followed by an integer
quartic layer. The outer and middle density factors are both nonintegral. -/

namespace Erdos142QuadraticResult

open Real Filter Finset MeasureTheory Erdos142General Erdos142Synchronizer
  Erdos142RealLayers Erdos142FlexibleRadix Erdos142MultiAsymptotic

/-- The density of the two-fold synchronized mask as a function of the second cut. -/
theorem two_fold_density {h : ℝ} (h0 : 0≤h) (h1 : h≤1/3) :
    volume.real (mask 2 (1/3) h)=2/3-h/2 := by
  rw [mask_density_exact 2 (by decide) (by norm_num) h0]
  norm_num [sum_range_succ]
  grind

theorem two_fold_finite {k : ℕ} (hk : 5≤k) {h B : ℝ} (hh : 4/(3*((k:ℝ)-1)) ≤ h)
    (h0 : 0≤h) (h1 : h≤1/3) (hB : 0≤B) (hvol : 1≤B*(2/3-h/2)) :
    ∀ᶠ b : ℕ in atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*B^n*r k N := by
  apply Erdos142SyncPacking.eventually_sync (Q:=2) (M:=2) (by omega) (by decide)
    (by omega) (by decide) (by intro q hq he; interval_cases q <;> decide)
    (1/3) h B (by norm_num) _ hB (by rwa [two_fold_density h0 h1])
  have e : (k:ℝ)-1≠0 := by
    have h5 : (5:ℝ)≤k := by exact_mod_cast hk
    linarith
  convert hh using 1
  field_simp
  ring

theorem synchronized_transfer {k : ℕ} (hk : 0<k) {B : ℝ}
    (hfin : ∀ᶠ b : ℕ in atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*B^n*r k N) :
    Transfer (APFree k) (Admits k 2 0) B 4 0 := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [hfin] with b hb n N hn _ hfit
  refine ⟨4*n*b^2+1,Nat.zero_lt_succ _,le_rfl,?_⟩
  intro S hsub hS
  obtain ⟨A,hA,hP,hsize⟩ := r_spec hk N
  exact ⟨A,hA,hP,by simpa only [hsize,pow_zero,mul_one] using hb n N hn hfit S hsub hS⟩

theorem quadratic_transfer {k : ℕ} (hk : 11≤k) :
    Transfer (Admits k 2 0) (Admits k 4 0) (3000/751) 100 0 := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [Erdos142QuadraticPacking.eventually_quadratic hk] with b hb n N hn _ hfit
  exact ⟨_,Nat.zero_lt_succ _,le_rfl,by simpa only [pow_zero,mul_one] using hb n N hn hfit⟩

/-- Applicable to any synchronized outer factor B at length at least eleven.
An ordinary quartic layer uses radix sixteen before the terminal singleton. -/
theorem two_masks {k : ℕ} (hk : 11≤k) {B : ℝ} (hB : 1<B)
    (outer : Transfer (APFree k) (Admits k 2 0) B 4 0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((4:ℝ)⁻¹)
      (N:ℝ)≤C*t*exp (4*(8*log B*log (3000/751)*log 16)^((4:ℝ)⁻¹)*t)*r k N := by
  have step := packing_step (k:=k) (D:=4) (a:=0) (s:=0) (by decide) (by decide)
    (by simpa [samples] using (show 9≤k by omega))
  have he : radix 4 0=16 := by rw [radix_plain 4 (by decide)]; decide
  rw [he] at step
  have last := lift (by decide : 0<1) (by norm_num : (1:ℝ)<(16:ℕ))
    (integer_transfer (by decide) step) (singleton_scale (admits_singleton _ _ _))
  have middle := lift (by decide) (by norm_num : (1:ℝ)<3000/751) (quadratic_transfer hk) last
  have full := lift (by decide) hB outer middle
  have hB' := log_pos hB
  have hmid : 0<log (3000/751) := log_pos (by norm_num)
  have hlast : 0<log (16:ℕ) := log_pos (by norm_num)
  have hpos : 0< 2*log B*(2*log (3000/751)*(2*log (16:ℕ)*1)) :=
    by positivity
  obtain ⟨C,hC,hs⟩ := endpoint (by decide) hpos full
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,eventually_ge_atTop (1:ℕ)] with N hN hNpos
  obtain ⟨A,hA,hP,hsize⟩ := hN
  have hnum : (A.card:ℝ)≤r k N := by exact_mod_cast le_r hA hP
  let t := (log N)^((4:ℝ)⁻¹)
  have ht : 0≤t := rpow_nonneg (log_nonneg (by exact_mod_cast hNpos)) _
  have hw : 2*log B*(2*log (3000/751)*(2*log 16*1))=8*log B*log (3000/751)*log 16 := by ring
  change (N:ℝ) ≤ C*t^1*exp ((4:ℝ)*(2*log B*(2*log (3000/751)*(2*log 16*1)))^((4:ℝ)⁻¹)*t)*A.card at hsize
  rw [pow_one,hw] at hsize
  exact hsize.trans (mul_le_mul_of_nonneg_left hnum (by positivity))

theorem eleven_endpoint {k : ℕ} (hk : 11≤k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((4:ℝ)⁻¹)
      (N:ℝ)≤C*t*exp (4*(8*log (5/3)*log (3000/751)*log 16)^((4:ℝ)⁻¹)*t)*r k N := by
  apply two_masks hk (by norm_num)
  apply synchronized_transfer (by omega)
  apply two_fold_finite (by omega) (h:=2/15) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh : (11:ℝ) ≤ k := by exact_mod_cast hk
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

end Erdos142QuadraticResult
