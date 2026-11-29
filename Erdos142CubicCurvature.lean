import Erdos142ScaleCurvature

/-! # A cubic condition on successive doubling losses

The Behrend window permits a square-root total loss. A one-step decrease
strictly slower than the corresponding cubic recurrence cannot sustain a
positive initial loss. A vanishing additive error is allowed.
-/

noncomputable section
namespace Erdos142CubicCurvature

open Finset Filter Real Erdos142General Erdos142General.Periodic
open scoped Topology Asymptotics

private theorem loss_le_one {k n : ℕ} (hk : 2≤k) (hn : 0<n) : doublingLoss k n≤1 := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have ident : 2*density k (2*n)=(r k (2*n):ℝ)/n := by
    unfold density
    push_cast
    field_simp
  have le : density k n≤2*density k (2*n) := by
    rw [ident]
    apply div_le_div_of_nonneg_right _ np.le
    exact_mod_cast r_mono k (show n≤2*n by omega)
  have h := log_le_log (density_pos hk hn) le
  rw [log_mul (by norm_num : (2:ℝ)≠0) (density_pos hk (by omega)).ne'] at h
  unfold doublingLoss
  linarith [log_two_lt_d9]

private theorem cubic_mono {c x y : ℝ} (hc : 0≤c) (hc' : 3*c≤1)
    (hx : 0≤x) (xy : x≤y) (hy : y≤1) : x-c*x^3≤y-c*y^3 := by
  have yp := hx.trans xy
  have xl := xy.trans hy
  have hxx := mul_le_mul xl xl hx (by norm_num : (0:ℝ)≤1)
  have hxy := mul_le_mul xl hy yp (by norm_num : (0:ℝ)≤1)
  have hyy := mul_le_mul hy hy yp (by norm_num : (0:ℝ)≤1)
  have bound : c*(x^2+x*y+y^2)≤1 := by
    have := mul_le_mul_of_nonneg_left (show x^2+x*y+y^2≤3 by nlinarith) hc
    linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr bound)]

private theorem barrier_step {b t d : ℝ} (bp : 0<b) (tp : 0<t)
    (fit : 2*d*b^2*(t+1)≤t) :
    b/sqrt (t+1) ≤ b/sqrt t - d*(b/sqrt t)^3 := by
  let X := sqrt t
  let Y := sqrt (t+1)
  have xp : 0<X := sqrt_pos.mpr tp
  have yp : 0<Y := sqrt_pos.mpr (by linarith)
  have xx : X^2=t := sq_sqrt tp.le
  have yy : Y^2=t+1 := sq_sqrt (by linarith)
  have first : 1≤2*Y*(Y-X) := by nlinarith only [xx,yy,sq_nonneg (Y-X)]
  have lower : 2*Y*(d*b^2*Y)≤2*Y*(t*(Y-X)) := by
    nlinarith only [mul_le_mul_of_nonneg_left first tp.le,
      show 2*d*b^2*Y^2≤t by rwa [yy]]
  have small := (mul_le_mul_iff_right₀ (show 0<2*Y by positivity)).mp lower
  change b/Y ≤ b/X-d*(b/X)^3
  field_simp
  rw [←xx] at small
  nlinarith only [small]

private theorem barrier_sum (b A : ℝ) (bp : 0<b) (ap : 0<A) (J : ℕ) :
    2*b*(sqrt (A+J)-sqrt A) ≤ ∑ j∈range J, b/sqrt (A+j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    push_cast
    have tp : 0<A+J := by positivity
    have xp := sqrt_pos.mpr tp
    have xx := sq_sqrt tp.le
    have yy := sq_sqrt (by positivity : 0≤A+(J:ℝ)+1)
    have one : 2*sqrt (A+J)*(sqrt (A+J+1)-sqrt (A+J))≤1 := by
      nlinarith only [xx,yy,sq_nonneg (sqrt (A+J+1)-sqrt (A+J))]
    have term : 2*b*(sqrt (A+J+1)-sqrt (A+J))≤b/sqrt (A+J) := by
      apply (le_div_iff₀ xp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left one bp.le]
    rw [←add_assoc]
    linarith

/-- The comparison profile b / sqrt(A+j) gives a contradiction on a
sufficiently long but fixed window. -/
private theorem eventual_small {k : ℕ} (hk : 3≤k) {c d b : ℝ} (cn : 0≤c)
    (csmall : 3*c≤1) (cd : c<d) (bp : 0<b) (db : 2*d*b^2<1)
    (bs : 2*sqrt (log 2)<b)
    (steps : ∀δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,
      doublingLoss k n≤doublingLoss k (2*n)+c*(doublingLoss k n)^3+δ)
    {ε : ℝ} (ep : 0<ε) : ∀ᶠ n : ℕ in atTop, doublingLoss k n<ε := by
  let w := 2*d*b^2
  have wn : 0≤w := by dsimp [w]; positivity [cn.trans cd.le]
  have wp : 0<1-w := sub_pos.mpr db
  let A := 1+w/(1-w)+(b/ε)^2
  have frac := div_nonneg wn wp.le
  have ap : 0<A := by dsimp [A]; positivity
  have rootA := sqrt_pos.mpr ap
  have Aeq := sq_sqrt ap.le
  have initial : b/sqrt A≤ε := by
    have el : (b/ε)^2≤A := by dsimp [A]; linarith
    have br : b/ε≤sqrt A := by nlinarith only [el,Aeq,rootA.le,div_pos bp ep]
    have := (div_le_iff₀ ep).mp br
    exact (div_le_iff₀ rootA).mpr (by linarith)
  have denom : 0<2*b-4*sqrt (log 2) := by linarith
  let cutoff := (log 2+2*b*sqrt A)/(2*b-4*sqrt (log 2))
  obtain ⟨J,jlarge⟩ := exists_nat_gt (cutoff^2)
  have jc : cutoff<sqrt (J:ℝ) := by
    have js := sq_sqrt (by positivity : 0≤(J:ℝ))
    nlinarith only [jlarge,js,sqrt_nonneg (J:ℝ),sq_nonneg (cutoff-sqrt (J:ℝ))]
  have contradictWindow : log 2+4*sqrt ((J:ℝ)*log 2)<2*b*(sqrt (A+J)-sqrt A) := by
    have scale := (div_lt_iff₀ denom).mp jc
    have monot := sqrt_le_sqrt (show (J:ℝ)≤A+J by linarith)
    rw [sqrt_mul (by positivity : 0≤(J:ℝ))]
    nlinarith only [scale,mul_le_mul_of_nonneg_left monot bp.le]
  let z (j : ℕ) := b/sqrt (A+j)
  have zp (j : ℕ) : 0<z j := div_pos bp (sqrt_pos.mpr (by positivity))
  have zd {i j : ℕ} (ij : i≤j) : z j ≤ z i := by
    apply div_le_div_of_nonneg_left bp.le (sqrt_pos.mpr (by positivity))
    exact sqrt_le_sqrt (by linarith only [show (i:ℝ)≤j by exact_mod_cast ij])
  have barrierRec (j : ℕ) : z (j+1)≤z j-d*(z j)^3 := by
    have l : w/(1-w)≤A+j := by dsimp [A]; nlinarith only [sq_nonneg (b/ε),Nat.cast_nonneg (α:=ℝ) j]
    have fit := (div_le_iff₀ wp).mp l
    simpa only [z,Nat.cast_add,Nat.cast_one,←add_assoc] using
      barrier_step (d:=d) bp (show 0<A+(j:ℝ) by positivity)
        (show 2*d*b^2*(A+j+1)≤A+j by change w*(A+j+1)≤A+j; nlinarith only [fit])
  let δ := (d-c)*(z J)^3
  have dp : 0<δ := mul_pos (sub_pos.mpr cd) (pow_pos (zp J) _)
  have all (i : Fin J) : ∀ᶠ n : ℕ in atTop,
      doublingLoss k (2^i.val*n)≤doublingLoss k (2^(i.val+1)*n)+c*(doublingLoss k (2^i.val*n))^3+δ := by
    have go : Tendsto (fun n : ℕ=>2^i.val*n) atTop atTop := by
      exact tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n (by positivity : 0<2^i.val)) tendsto_id
    simpa only [pow_succ',Nat.mul_assoc] using go.eventually (steps δ dp)
  filter_upwards [Filter.eventually_all.mpr all,eventually_ge_atTop 1] with n all hn
  by_contra! bad
  have compare (i : ℕ) (hi : i≤J) : z i≤doublingLoss k (2^i*n) := by
    induction i with
    | zero => simpa [z] using initial.trans bad
    | succ i ih =>
      have le := ih (by omega)
      have mt := cubic_mono cn csmall (zp i).le le (loss_le_one (by omega) (by positivity))
      have next := all (⟨i,by omega⟩ : Fin J)
      have err := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zp J).le (zd (by omega : i≤J)) 3)
        (sub_nonneg.mpr cd.le)
      dsimp [δ] at next
      nlinarith only [mt,barrierRec i,next,err]
  have total := (barrier_sum b A bp ap J).trans (sum_le_sum (fun i hi=>compare i (mem_range.mp hi).le))
  exact (not_lt_of_ge (total.trans (sum_doublingLoss hk hn J))) contradictWindow

/-- The independently defined periodic asymptotic follows if the logarithmic
doubling loss decreases by at most c times its cube, with an additive o(1)
and any c strictly below 1/(8 log 2). -/
theorem canonical_of_cubic {k : ℕ} (hk : 3≤k) {c : ℝ} (cn : 0≤c)
    (small : 8*log 2*c<1)
    (steps : ∀δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,
      doublingLoss k n≤doublingLoss k (2*n)+c*(doublingLoss k n)^3+δ) :
    (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n) := by
  let cap := 1/(8*log 2)
  have lp : 0<log 2 := log_pos (by norm_num)
  have cp : c<cap := (lt_div_iff₀ (by positivity : 0<8*log 2)).mpr (by linarith)
  obtain ⟨d,cd,dc⟩ := exists_between cp
  obtain ⟨D,dD,Dc⟩ := exists_between dc
  have Dp : 0<D := cn.trans_lt (cd.trans dD)
  let b := sqrt (1/(2*D))
  have bp : 0<b := sqrt_pos.mpr (by positivity)
  have bb : b^2=1/(2*D) := sq_sqrt (by positivity)
  have eq : 2*D*b^2=1 := by rw [bb]; field_simp
  have above : 2*sqrt (log 2)<b := by
    have h := (lt_div_iff₀ (by positivity : 0<8*log 2)).mp Dc
    have r := sq_sqrt lp.le
    by_contra fail
    have hf := le_of_not_gt fail
    have both := mul_le_mul hf hf bp.le (by positivity)
    have bsmall : b^2≤4*log 2 := by nlinarith only [r,both]
    nlinarith only [eq,h,mul_le_mul_of_nonneg_left bsmall Dp.le]
  have csmall : 3*c≤1 := by nlinarith only [small,cn,mul_le_mul_of_nonneg_right log_two_gt_d9.le cn]
  apply (Erdos142ScaleCurvature.canonical_iff hk).mpr
  intro ε ep
  have event := eventual_small hk cn csmall cd bp
    (show 2*d*b^2<1 by nlinarith only [eq,mul_lt_mul_of_pos_right dD (sq_pos_of_pos bp)]) above steps ep
  filter_upwards [event,eventually_ge_atTop 1] with n small hn
  have nz := doublingLoss_nonneg (k:=k) (n:=2*n) (by omega) (by omega)
  linarith

/-- The condition also follows from the canonical equivalent. -/
theorem canonical_iff_cubic {k : ℕ} (hk : 3≤k) {c : ℝ} (cn : 0≤c)
    (small : 8*log 2*c<1) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
    ∀δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,
      doublingLoss k n≤doublingLoss k (2*n)+c*(doublingLoss k n)^3+δ := by
  refine ⟨?_,canonical_of_cubic hk cn small⟩
  intro equiv δ dp
  filter_upwards [(Erdos142ScaleCurvature.canonical_iff hk).mp equiv δ dp,
    eventually_ge_atTop 1] with n step hn
  have pos := mul_nonneg cn (pow_nonneg (doublingLoss_nonneg (k:=k) (n:=n) (by omega) hn) 3)
  linarith

end Erdos142CubicCurvature
