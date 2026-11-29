import Erdos142EightDegreeGraph
import Erdos142WeightedSphere
import Erdos142QuarticResult
import Erdos142LiftResult

/-! Sixteen-term lower bounds with a parabola graph at degree eight. -/

noncomputable section
namespace Erdos142DegreeEightResult
open Finset Real Filter Erdos142FlexibleRadix Erdos142SlabResult

theorem degree_eight_sets {k : ℕ} (hk : 16≤k) {s : ℝ} (hs : 0 ≤ s) (hs' : s<1/2) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, 0<N → ∃ A : Finset ℕ, A⊆range N ∧
      Admits k 8 0 A ∧ (N:ℝ)^s ≤ K*A.card := by
  have radix4 : radix 4 0=16 := by rw [radix_plain _ (by decide)]; decide
  have radix8 : radix 8 0=256 := by rw [radix_plain _ (by decide)]; decide
  obtain ⟨P,prime,hp,U,sub,⟨ordinary,convex⟩,count⟩ :=
    Erdos142QuarticParameters.general (Good:=fun U => Admits 16 4 0 U ∧
      Erdos142WeightedSphere.WeightedFree 5 U) 256 256 64 16 (10^7) (by decide) (by decide)
      (fun n b hb => by
        simpa only [radix4] using (Erdos142WeightedSphere.alphabet (k:=16) (D:=4) (J:=5)
          (by decide) (by decide) (by rw [radix4]; decide) n b hb)) hs hs'
  let : Fact P.Prime := ⟨prime⟩
  obtain ⟨S,inRange,ok,card⟩ := Erdos142EightDegreeGraph.sixteen hp hk sub ordinary convex
  let b := (256*P)^2
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨((radix 8 0*b:ℕ):ℝ)^s,by positivity,fun N hN => ?_⟩
  exact Erdos142PatternPowers.at_length hb inRange ok hs (by rwa [radix8,card]) hN

def weight (w : ℝ) : ℝ := 2*log (700/503)*(2*log (3000/751)*(2*log 16*w))

theorem lower {k : ℕ} (hk : 16≤k) {w : ℝ} (hw : 1/2<w) (hw' : w≤1) :
    Bound k 4 (-w) (weight w) := by
  obtain ⟨K,hK,h⟩ := degree_eight_sets hk (s:=1-w) (by linarith) (by linarith)
  have base := Erdos142PatternPowers.scale_of_power (by linarith : 0≤w) hK h
  have step := packing_step (k:=k) (D:=4) (s:=0) (a:=0) (by decide) (by decide)
    (by simpa [samples] using (show 9≤k by omega))
  rw [radix_plain 4 (by decide)] at step
  change Erdos142StackCounting.Step (Admits k 4 0) (Admits k 8 0) 16 at step
  have deg4 := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<16)
    (Erdos142RealLayers.integer_transfer (by decide : 1<16) step) base
  have deg2 := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<3000/751)
    (Erdos142QuadraticResult.quadratic_transfer (by omega : 11≤k)) deg4
  have full := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<700/503)
    (Erdos142LiftResult.band_transfer hk) deg2
  have wp : 0<weight w := by
    have := log_pos (by norm_num : (1:ℝ)<700/503)
    have := log_pos (by norm_num : (1:ℝ)<3000/751)
    have := log_pos (by norm_num : (1:ℝ)<16)
    have : 0<w := by linarith
    unfold weight
    positivity
  apply bound_of_scale (by decide) wp
  simpa [weight] using full

theorem sixteen {C : ℝ}
    (hC : 4*(4*log (700/503)*log (3000/751)*log 16)^((4:ℝ)⁻¹)<C) :
    ∀ᶠ N : ℕ in atTop, let t := (log N)^((4:ℝ)⁻¹)
      (N:ℝ)*t^(1/2:ℝ)*exp (-C*t) ≤ Erdos142General.r 16 N := by
  apply Erdos142QuarticResult.threshold (k:=16) (m:=4) (by decide) weight
  · unfold weight; push_cast; fun_prop (disch := norm_num)
  · intro w hw hw'; exact lower (by decide) hw hw'
  · convert hC using 1; norm_num [weight]; ring_nf

end Erdos142DegreeEightResult
