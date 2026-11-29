import Erdos142FlatPeriods
import Erdos142WideGeometry
import Erdos142KMAdaptive

/-! Fixed-rank-cost increment with a fixed regularity collar, using a pair with
controlled self-energies on translates of a common Bohr set. -/

noncomputable section
namespace Erdos142KMStepSix
open Finset Erdos142Bohr Erdos142BohrGeometry Erdos142BohrStep Erdos142BohrUnits
open Erdos142EnergyPump Erdos142SiftIncrement
variable {P : ℕ} [Fact P.Prime]

private theorem scales {r D H : ℝ} (hr : 0≤r) (d1 : 1≤D) (h1 : 1≤H) :
    let s : ℝ := 1/(10^8*D)
    r/(10^1000*D^16) ≤ r*s^4/4 ∧
    r/(D^17*10^1000*H^4) ≤ r*s^4 ∧
    r/(D^17*10^1000*H^4) ≤ (r*s^3)/(10^50*D^2*H^4) := by
  dsimp only
  have dp : 0<D := zero_lt_one.trans_le d1
  have hp : 0<H := zero_lt_one.trans_le h1
  have p (m n : ℕ) (hm : m≤n) : D^m≤D^n := pow_le_pow_right₀ d1 hm
  have hp4 := one_le_pow₀ (n:=4) h1
  constructor
  · have u : 4*(10:ℝ)^32*D^4≤10^1000*D^16 :=
      mul_le_mul ((show 4*(10:ℝ)^32≤10^33 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))) (p _ _ (by decide)) (by positivity) (by positivity)
    have v := div_le_div_of_nonneg_left hr (by positivity : 0<4*(10:ℝ)^32*D^4) u
    exact v.trans_eq (by field_simp)
  constructor
  · have u : (10:ℝ)^32*D^4≤10^1000*D^17*H^4 :=
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide)) (p _ _ (by decide)) (by positivity) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hp4)
    have v : r/(D^17*10^1000*H^4) ≤ r/((10:ℝ)^32*D^4) :=
      div_le_div_of_nonneg_left hr (by positivity) (by simpa only [mul_comm (D^17) (10^1000:ℝ)] using u)
    exact v.trans_eq (by field_simp)
  · have u : (10:ℝ)^74*D^5*H^4≤10^1000*D^17*H^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide)) (p _ _ (by decide)) (by positivity)
        (by positivity)) (by positivity)
    have v : r/(D^17*10^1000*H^4) ≤ r/((10:ℝ)^74*D^5*H^4) :=
      div_le_div_of_nonneg_left hr (by positivity) (by simpa only [mul_comm (D^17) (10^1000:ℝ)] using u)
    exact v.trans_eq (by field_simp)

set_option maxHeartbeats 1000000 in
theorem increment (hp : 2<P) (A : Finset (ZMod P)) (free : ThreeAPFree (A : Set (ZMod P)))
    (h : ℕ) (hh : 1≤h) :
    Erdos142KMAdaptive.FixedStep A h (fun Γ r=> Regular Γ r (1/10000)) 1000 := by
  intro Γ r x α hr hr1 ha ha1 reg hs
  let a : ℝ := (1/2:ℝ)^h
  have ap : 0<a := by dsimp [a]; positivity
  change a≤α at ha
  have pα := ap.trans_le ha
  let d : ℝ := (Γ.card:ℝ)+1
  let H : ℝ := (h:ℝ)+1
  have d1 : 1≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) Γ.card]
  have h1 : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℝ) h]
  obtain ⟨cut,early,late⟩ := scales hr.le d1 h1
  rcases Erdos142WideGeometry.prepare hp A free a ap Γ r x α hr hr1 ha ha1 reg hs (10^5) le_rfl with
    sm | ⟨b,y,lo,hi,rb,gy⟩ | ⟨D⟩
  · left
    apply le_trans _ sm
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) cut _
  · right
    refine ⟨Γ,b,y,Nat.le_add_right ..,early.trans lo,hi,rb,?_⟩
    linarith only [gy,pα]
  obtain ⟨D⟩ := D
  let Δ := negDoubleFreq Γ
  let B := bohr Δ D.c
  let j := Erdos142WideGeometry.initialExponent h
  let σ₀ : ℝ := (33/32)*(D.β*D.core.card)
  have cp : 0<(D.core.card:ℝ) := by exact_mod_cast D.core_ne.card_pos
  have q : a≤(33/32)*D.β := by linarith only [ha,D.β_lo,pα]
  have base : a*D.core.card≤σ₀ := by
    dsimp [σ₀]
    simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) D.core.card)
  obtain ⟨E⟩ := D.pump hh ha
  obtain ⟨⟨u,hu⟩,v,hv⟩ := E.boxes
  let J := j+(E.n+1)*exponentCost h
  let T := (1-1/128)*E.σ
  let L := levelSet D.core E.Y E.Z T
  have bJ : J≤10^5*(h+1)^2 := by
    have k := Nat.mul_le_mul_right (exponentCost h) (Nat.add_le_add_right E.steps 1)
    dsimp only [J,j,exponentCost,Erdos142WideGeometry.initialExponent] at k ⊢
    nlinarith only [k]
  have σbase : σ₀≤E.σ := (le_mul_of_one_le_left ((mul_pos ap cp).le.trans base)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans E.peak
  have σpos : 0<E.σ := (mul_pos ap cp).trans_le (base.trans σbase)
  have ysize : (1/2:ℝ)^J*B.card≤E.Y.card := by
    simpa only [J,hu,card_image_of_injective _ (add_left_injective u)] using E.lowerY
  have zsize : (1/2:ℝ)^J*B.card≤E.Z.card := by
    simpa only [J,hv,card_image_of_injective _ (add_left_injective v)] using E.lowerZ
  obtain ⟨Λ,b,y,rk,lo,hi,rb,gy⟩ := Erdos142FlatPeriods.gain D.core Δ E.Y E.Z L u v J h
    D.c_pos (D.c_hi.trans hr1) D.c_reg bJ D.core_ne E.yne E.zne
    (hu ▸ E.ysub) (hv ▸ E.zsub) ysize zsize (T:=T) (by dsimp [T]; positivity)
    (fun _ hmem => (levelSet_high hmem).le) E.hit
    (by dsimp [T]; linarith only [E.selfY,σpos]) (by dsimp [T]; linarith only [E.selfZ,σpos])
  have rkΔ : Δ.card=Γ.card := negDouble_freq_card hp Γ
  rw [rkΔ] at rk lo
  right
  have rankConst : (10:ℕ)^40≤10^1000 := Nat.pow_le_pow_right (by decide) (by decide)
  refine ⟨Λ,b,D.center+y,rk.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rankConst) _),
    late.trans ((div_le_div_of_nonneg_right D.c_lo (by positivity)).trans lo),hi,rb,?_⟩
  apply le_trans _ (gy.trans (D.lift (bohr Λ b) y))
  dsimp [T]
  rw [le_div_iff₀ cp]
  dsimp [σ₀] at σbase
  nlinarith only [σbase,mul_le_mul_of_nonneg_right D.β_lo cp.le,mul_pos pα cp]

end Erdos142KMStepSix
