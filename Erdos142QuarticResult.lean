import Erdos142QuarticGraph
import Erdos142QuarticParameters
import Erdos142PatternPowers
import Erdos142FoldResult

/-! Eight-term lower bounds using the finite-field parabola in the quartic energy layer. -/

noncomputable section
namespace Erdos142QuarticResult
open Real Filter Finset Erdos142FlexibleRadix Erdos142SlabResult

/-- Eight samples of a genuine quartic can be excluded by an integer set of
size at least a fixed multiple of N^s for any s below one half. -/
theorem quartic_sets {k : ℕ} (hk : 8≤k) {s : ℝ} (hs : 0 ≤ s) (hs' : s<1/2) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, 0<N → ∃ A : Finset ℕ, A⊆range N ∧
      Admits k 4 0 A ∧ (N:ℝ)^s ≤ K*A.card := by
  obtain ⟨P,prime,hp,U,sub,quad,three,count⟩ := Erdos142QuarticParameters.alphabet hs hs'
  let : Fact P.Prime := ⟨prime⟩
  obtain ⟨S,inRange,ok,card⟩ := Erdos142QuarticGraph.pack hp hk sub quad three
  have radix4 : radix 4 0=16 := by rw [radix_plain _ (by decide)]; decide
  let b := (16*P)^2
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨((radix 4 0*b:ℕ):ℝ)^s,by positivity,?_⟩
  intro N hN
  exact Erdos142PatternPowers.at_length hb inRange ok hs (by rwa [radix4,card]) hN

theorem two_layers {k : ℕ} (hk : 5≤k) {w : ℝ} (hw : 0<w)
    (base : Erdos142SignedScale.Scale (Admits k 4 0) 1 w w) :
    Bound k 3 (-w) (2*log (Erdos142FoldResult.factor k)*(2*log 4*w)) := by
  have step := packing_step (k:=k) (D:=2) (s:=0) (a:=0) (by decide) (by decide)
    (by simpa [samples] using (show 5≤k by omega))
  rw [radix_plain 2 (by decide)] at step
  change Erdos142StackCounting.Step (Admits k 2 0) (Admits k 4 0) 4 at step
  have inner := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<4)
    (Erdos142RealLayers.integer_transfer (by decide : 1<4) step) base
  have full := Erdos142SignedScale.lift (by decide) (Erdos142FoldResult.one_lt_factor k)
    (Erdos142FoldResult.transfer (by omega : 5≤k)) inner
  have wp : 0<2*log (Erdos142FoldResult.factor k)*(2*log 4*w) := by
    have := log_pos (Erdos142FoldResult.one_lt_factor k)
    have := log_pos (show (1:ℝ)<4 by norm_num)
    positivity
  apply bound_of_scale (by decide) wp
  simpa using full

/-- For each w strictly above one half the coefficient in the cubic-root
logarithmic loss is 3 times the cube root of 4w log(factor k) log 4. -/
theorem lower {k : ℕ} (hk : 8≤k) {w : ℝ} (hw : 1/2<w) (hw' : w≤1) :
    Bound k 3 (-w) (2*log (Erdos142FoldResult.factor k)*(2*log 4*w)) := by
  obtain ⟨K,hK,h⟩ := quartic_sets hk (s:=1-w) (by linarith) (by linarith)
  have base := Erdos142PatternPowers.scale_of_power (by linarith : 0≤w) hK h
  exact two_layers (by omega) (by linarith) base

theorem relax_coefficient {k m : ℕ} (hm : 0 < m) {v w C : ℝ}
    (hyp : Bound k m (-w) v) (hC : (m:ℝ)*v^((m:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((m:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r k N := by
  let L := (m:ℝ)*v^((m:ℝ)⁻¹)
  have gap : 0<C-L := sub_pos.mpr hC
  obtain ⟨c,hc,estimate⟩ := hyp
  let t := fun N : ℕ => (log N)^((m:ℝ)⁻¹)
  have tend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0<(m:ℝ)⁻¹)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have grow := (tendsto_exp_mul_div_rpow_atTop (w+1/2) (C-L) gap).comp tend
  filter_upwards [estimate,tend.eventually_gt_atTop 0,grow.eventually_ge_atTop c⁻¹]
    with N bound ht hg
  change c*N*(t N)^(-w)*exp (-(L*t N)) ≤ _ at bound
  change (N:ℝ)*(t N)^(1/2:ℝ)*exp (-C*t N) ≤ _
  change c⁻¹ ≤ exp ((C-L)*t N)/(t N)^(w+1/2:ℝ) at hg
  have cost : (t N)^(w+1/2:ℝ)≤c*exp ((C-L)*t N) := by
    have h := (le_div_iff₀ (rpow_pos_of_pos ht _)).mp hg
    simpa only [←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] using
      (mul_le_mul_of_nonneg_left h hc.le)
  have adj : (t N)^(1/2:ℝ) ≤ c*(t N)^(-w)*exp ((C-L)*t N) := by
    have h := mul_le_mul_of_nonneg_left cost (rpow_nonneg ht.le (-w))
    rw [←rpow_add ht,show -w+(w+1/2:ℝ)=1/2 by ring] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  apply le_trans _ bound
  calc
    _ ≤ (N:ℝ)*(c*(t N)^(-w)*exp ((C-L)*t N))*exp (-C*t N) := by gcongr
    _ = c*N*(t N)^(-w)*exp (-(L*t N)) := by
      rw [show -(L*t N)=(C-L)*t N+(-C*t N) by ring,exp_add]
      ring

/-- Passing to a strict limit of coefficients absorbs the power loss in the
finite alphabet estimates. -/
theorem threshold {k m : ℕ} (hm : 0 < m) (f : ℝ → ℝ)
    (cont : Continuous (fun w => (m:ℝ)*(f w)^((m:ℝ)⁻¹)))
    (bounds : ∀ w : ℝ, 1/2<w → w≤1 → Bound k m (-w) (f w))
    {C : ℝ} (hC : (m:ℝ)*(f (1/2))^((m:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((m:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r k N := by
  let L := fun w : ℝ => (m:ℝ)*(f w)^((m:ℝ)⁻¹)
  have lim : L (1/2)<C := hC
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=1/2))
    (C-L (1/2)) (by linarith)
  let ε := min (1/4:ℝ) (δ/2)
  have εpos : 0<ε := lt_min (by norm_num) (by linarith)
  have εsmall : ε≤δ/2 := min_le_right _ _
  have εone : ε≤1/4 := min_le_left _ _
  let w := (1/2:ℝ)+ε
  have hw : 1/2<w := by dsimp [w]; linarith
  have hw1 : w≤1 := by dsimp [w]; linarith
  have nd : dist w (1/2:ℝ)<δ := by
    rw [Real.dist_eq,abs_of_pos (by linarith)]
    dsimp [w]
    linarith
  have diff := near nd
  rw [Real.dist_eq,abs_lt] at diff
  have gap : 0<C-L w := by linarith [diff.2]
  exact relax_coefficient hm (bounds w hw hw1) (sub_pos.mp gap)

/-- At length eight every coefficient strictly above this limit is available. -/
theorem eight {C : ℝ}
    (hC : 3*(2*log (48/31)*log 4)^((3:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((3:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r 8 N := by
  apply threshold (k:=8) (m:=3) (by decide) (fun w => 2*log (48/31)*(2*log 4*w))
  · push_cast; fun_prop (disch := norm_num)
  · intro w hw hw'; exact lower (by decide) hw hw'
  · simpa only [Nat.cast_ofNat,show (2*log 4)*(1/2)=log 4 by ring] using hC

end Erdos142QuarticResult
