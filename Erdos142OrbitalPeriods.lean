import Erdos142OrbitSpectrum
import Erdos142FourierPairs

/-! Spectral concentration from one almost-period of a multiplicatively
invariant function. Counting measure is used throughout. -/
noncomputable section
namespace Erdos142OrbitalPeriods
open Finset Real ZMod Erdos142OrbitSpectrum Erdos142FourierPairs
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def phase (t ξ : ZMod p) : ℂ := stdAddChar (-(ξ*t))

def arc (S : Finset (ZMod p)) (t : ZMod p) : Finset (ZMod p) :=
  univ.filter (fun ξ => (∑s∈S,‖phase (s*t) ξ-1‖^2)≤(S.card:ℝ))

def defect (f : ZMod p→ℂ) (t : ZMod p) : ℝ := energy (fun x => f (x-t)-f x)

private theorem phase_sq (t ξ : ZMod p) : ‖phase t ξ-1‖^2=2-2*(phase t ξ).re := by
  have e : Complex.normSq (phase t ξ)=1 := by rw [Complex.normSq_eq_norm_sq]; simp [phase,AddChar.norm_apply]
  rw [Complex.sq_norm,Complex.normSq_sub,e]
  simp
  ring

/-- The exceptional frequencies occupy at most exp(−|S|/8) of the field. -/
theorem arc_size (S : Finset (ZMod p)) {t : ZMod p} (tn : t≠0)
    (ds : AddDissociated (↑S : Set (ZMod p))) :
    ((arc S t).card:ℝ)≤p*exp (-(S.card:ℝ)/8) := by
  let E := arc S t
  have ep : E.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [phase]⟩⟩
  have er : (0:ℝ)<E.card := by exact_mod_cast ep.card_pos
  have cardR : (E.card:ℝ)≠0 := er.ne'
  have cR (s : ZMod p) : (∑x∈E,(phase (s*t) x).re)=
      (E.card:ℝ)*(cyclicCoefficient E (s*t)).re := by
    rw [←Complex.re_sum,cyclicCoefficient,←Complex.ofReal_natCast,Complex.div_ofReal_re]
    dsimp only [phase]
    field_simp; simp [mul_comm,mul_left_comm]
  have each (x) (hx : x∈E) : (S.card:ℝ)/2≤∑s∈S,(phase (s*t) x).re := by
    have bound := (mem_filter.mp hx).2
    simp only [phase_sq,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at bound
    linarith
  have total := sum_le_sum (s:=E) (fun x hx => each x hx)
  rw [sum_comm] at total
  simp only [cR,←mul_sum,sum_const,nsmul_eq_mul] at total
  have mean := (mul_le_mul_iff_right₀ er).mp total
  have norm (z : ℂ) : z.re≤‖z‖^2+1/4 := by
    nlinarith [Complex.sq_norm_sub_sq_re z,sq_nonneg (z.re-1/2),sq_nonneg z.im]
  have cap := sum_le_sum (s:=S) (fun s _ => norm (cyclicCoefficient E (s*t)))
  rw [sum_add_distrib] at cap
  simp only [sum_const,nsmul_eq_mul] at cap
  have ent := cyclic E S ep ds tn
  have lg : (S.card:ℝ)/8≤log ((p:ℝ)/E.card) := by linarith
  have po : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have out := exp_le_exp.mpr lg
  rw [exp_log (div_pos po er)] at out
  have prod := (le_div_iff₀ er).mp out
  change (E.card:ℝ)≤_
  rw [show -(S.card:ℝ)/8=-((S.card:ℝ)/8) by ring,exp_neg,←div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using prod)

private theorem defect_frequency (f : ZMod p→ℂ) (t : ZMod p) :
    (∑ξ:ZMod p,‖phase t ξ-1‖^2*‖dft f ξ‖^2)=p*defect f t := by
  have shift (k : ZMod p) : dft (fun x => f (x-t)) k=phase t k*dft f k := by
    simp only [phase,dft_apply,smul_eq_mul,mul_sum]
    rw [←Equiv.sum_comp (Equiv.addRight t) (fun x : ZMod p => stdAddChar (-(x*k))*f (x-t))]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,neg_add,AddChar.map_add_eq_mul]
    rw [mul_comm k t]; ring
  have dif (k : ZMod p) : dft (fun x => f (x-t)-f x) k=(phase t k-1)*dft f k := by
    change dft ((fun x=>f (x-t))-f) k=_
    rw [map_sub,Pi.sub_apply,shift]; ring
  have eq := energy_dft (fun x => f (x-t)-f x)
  simpa only [energy,dif,norm_mul,mul_pow,defect] using eq

/-- All frequencies outside the same exceptional set carry at most p times the
mean squared translation error across the dissociated directions. -/
theorem concentration (S : Finset (ZMod p)) (sn : S.Nonempty) (f : ZMod p→ℂ) (t : ZMod p)
    {U : ℝ} (error : ∀s∈S,defect f (s*t)≤U) :
    (∑ξ∈(univ\arc S t),‖dft f ξ‖^2)≤p*U := by
  have sr : (0:ℝ)<S.card := by exact_mod_cast sn.card_pos
  apply (mul_le_mul_iff_right₀ sr).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ξ∈(univ\arc S t),(∑s∈S,‖phase (s*t) ξ-1‖^2)*‖dft f ξ‖^2 := by
      apply sum_le_sum
      intro ξ hξ
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      by_contra! low
      exact (mem_sdiff.mp hξ).2 (mem_filter.mpr ⟨mem_univ _,low.le⟩)
    _ ≤ ∑ξ:ZMod p,(∑s∈S,‖phase (s*t) ξ-1‖^2)*‖dft f ξ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = ∑s∈S,(p:ℝ)*defect f (s*t) := by simp_rw [sum_mul]; rw [sum_comm]; simp only [defect_frequency]
    _ ≤ ∑_s∈S,(p:ℝ)*U := sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (error s hs) (Nat.cast_nonneg p))
    _ = _ := by simp

/-- A multiplier preserving f also preserves its squared translation error. -/
theorem defect_invariant (f : ZMod p→ℂ) {s : ZMod p} (sp : s≠0) (stable : ∀x,f (s*x)=f x)
    (t : ZMod p) : defect f (s*t)=defect f t := by
  dsimp only [defect,energy]
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ s sp) (fun x : ZMod p => ‖f (x-s*t)-f x‖^2)]
  simp only [Equiv.mulLeft₀_apply,←mul_sub,stable]

/-- A single almost-period controls the Fourier energy outside exponentially
few frequencies when all the chosen multipliers preserve f. -/
theorem one_period (S : Finset (ZMod p)) (sn : S.Nonempty)
    (ds : AddDissociated (↑S : Set (ZMod p))) (f : ZMod p→ℂ)
    (units : ∀s∈S,s≠0) (stable : ∀s∈S,∀x,f (s*x)=f x) {t : ZMod p} (tn : t≠0) :
    ∃E : Finset (ZMod p), (E.card:ℝ)≤p*exp (-(S.card:ℝ)/8) ∧
      (∑ξ∈(univ\E),‖dft f ξ‖^2)≤p*defect f t := by
  exact ⟨arc S t,arc_size S tn ds,concentration S sn f t (fun s hs =>
    (defect_invariant f (units s hs) (stable s hs) t).le)⟩

end Erdos142OrbitalPeriods
