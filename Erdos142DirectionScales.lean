import Erdos142DirectionTests
import Erdos142KMResultSix
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sparse lists of common differences cannot approximate the unrestricted
Roth number at every interval length. -/
namespace Erdos142DirectionScales
open Finset Filter Real Erdos142General Erdos142DirectionTests
open scoped Topology

/-- Number of permitted direction tests, in terms of a subunit exponent. -/
noncomputable def budget (a : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ)*exp (-(log N)^a)⌋₊

private lemma positive_cap {n : ℕ} (hn : 0<n) : 0<r 3 n := by
  have hr : 0<(n:ℝ)*exp (-4*√(log n)) := mul_pos (by exact_mod_cast hn) (exp_pos _)
  have pos := hr.trans_le (Behrend.roth_lower_bound (N:=n))
  rw [Erdos142BohrUpper.r_three_eq_roth]
  exact_mod_cast pos

private lemma potential_drop {x y b : ℝ} (hx : 0<x) (hy : 0≤y)
    (hb : 0<b) (hb1 : b≤1) (drop : y+x^(1-b)≤x) : y^b+b≤x^b := by
  have am := geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hb1) hy hx.le
    (show b+(1-b)=1 by ring)
  apply le_of_mul_le_mul_right (a:=x^(1-b)) _ (rpow_pos_of_pos hx _)
  rw [add_mul,←rpow_add hx,show b+(1-b)=1 by ring,rpow_one]
  nlinarith only [am,mul_le_mul_of_nonneg_left drop hb.le]

private lemma budget_laws {n : ℕ} {b : ℝ} (hb : 0<b) (hx : 1≤log (n:ℝ)) (hn : 0<n) :
    0<budget (1-b) n ∧ budget (1-b) n<n ∧ log (budget (1-b) n:ℝ)+(log n)^(1-b)≤log n := by
  let x := log (n:ℝ)
  have hxpos : 0<x := by dsimp [x]; linarith
  have xsmall : x^(1-b)≤x := (rpow_le_rpow_of_exponent_le hx (by linarith : 1-b≤1)).trans_eq (rpow_one _)
  have e : (n:ℝ)*exp (-x^(1-b))=exp (x-x^(1-b)) := by
    rw [show x-x^(1-b)=x+ -(x^(1-b)) by ring,Real.exp_add,show exp x=(n:ℝ) from exp_log (by exact_mod_cast hn)]
  have one : 1≤(n:ℝ)*exp (-x^(1-b)) := by rw [e]; exact one_le_exp (sub_nonneg.mpr xsmall)
  have pos : 0<budget (1-b) n := Nat.floor_pos.mpr one
  have low : ((budget (1-b) n:ℕ):ℝ)≤(n:ℝ)*exp (-x^(1-b)) := Nat.floor_le (by positivity)
  have small : ((budget (1-b) n:ℕ):ℝ)<n := low.trans_lt
    (mul_lt_of_lt_one_right (by exact_mod_cast hn) (exp_lt_one_iff.mpr (neg_lt_zero.mpr (rpow_pos_of_pos hxpos _))))
  have loglow := log_le_log (by exact_mod_cast pos) low
  rw [e,log_exp] at loglow
  exact ⟨pos,by exact_mod_cast small,by change log (budget (1-b) n:ℝ)+x^(1-b)≤x; linarith⟩

private lemma sixth_dominates (b C : ℝ) (hb : 0<b) (hsmall : b<1/6) (hC : 0<C) :
    ∀ᶠ x : ℝ in atTop, C*(1+x^b)<(x/(1+log x))^((6:ℝ)⁻¹) := by
  let q := (b+1/6)/2
  have above : b<q := by dsimp [q]; linarith
  have below : q<1/6 := by dsimp [q]; linarith
  have gap : 0<1-6*q := by linarith
  have logs := (isLittleO_log_rpow_atTop gap).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),logs,(tendsto_rpow_atTop gap).eventually
    (eventually_ge_atTop (2:ℝ)),(tendsto_rpow_atTop (sub_pos.mpr above)).eventually
    (eventually_gt_atTop (2*C))] with x hx hlog big larger
  have pos : 0<x := by linarith
  have lp := log_nonneg hx
  simp only [Real.norm_eq_abs,abs_of_nonneg lp,abs_of_nonneg (rpow_nonneg pos.le _)] at hlog
  have den : 1+log x≤x^(1-6*q) := by linarith
  have expbd : x^(6*q)≤x/(1+log x) := by
    apply (le_div_iff₀ (by linarith)).mpr
    calc _ ≤ x^(6*q)*x^(1-6*q) := mul_le_mul_of_nonneg_left den (rpow_nonneg pos.le _)
         _ = x := by rw [←rpow_add pos,show 6*q+(1-6*q)=1 by ring,rpow_one]
  have compare := rpow_le_rpow (rpow_nonneg pos.le (6*q)) expbd (by norm_num : 0≤(6:ℝ)⁻¹)
  rw [←rpow_mul pos.le,show 6*q*(6:ℝ)⁻¹=q by ring] at compare
  have base := one_le_rpow hx hb.le
  calc
    _ ≤ 2*C*x^b := by nlinarith [mul_le_mul_of_nonneg_left base hC.le]
    _ < x^(q-b)*x^b := mul_lt_mul_of_pos_right larger (rpow_pos_of_pos pos _)
    _ = x^q := by rw [←rpow_add pos,sub_add_cancel]
    _ ≤ _ := compare

private noncomputable def W (n : ℕ) : ℝ := log ((n:ℝ)/r 3 n)

set_option maxRecDepth 8192 in
private lemma jump_frequently {b : ℝ} (hb : 0<b) (hsmall : b<1/6) (C : ℕ) (hc : 0<C) :
    ∃ᶠ n : ℕ in atTop, C*budget (1-b) n*r 3 n < n*r 3 (budget (1-b) n) := by
  by_contra no
  obtain ⟨threshold,event⟩ := eventually_atTop.mp (not_frequently.mp no)
  have logtop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨begin,wb⟩ := eventually_atTop.mp (logtop.eventually (eventually_ge_atTop 1))
  let T := max threshold begin+1
  have tpos : (0:ℝ)<T := by exact_mod_cast (show 0<T by dsimp [T]; omega)
  have tc : 0<(C:ℝ) := by exact_mod_cast hc
  let M := 1+log (T:ℝ)+log (C:ℝ)/b
  have lt0 : 0≤log (T:ℝ) := log_nonneg (by exact_mod_cast (show 1≤T by dsimp [T]; omega))
  have lc : 0≤log (C:ℝ) := log_nonneg (by exact_mod_cast hc)
  have mp : 0<M := by dsimp [M]; positivity
  have mb : log (C:ℝ)≤M*b := by
    dsimp [M]
    rw [add_mul,div_mul_cancel₀ _ hb.ne']
    linarith [mul_nonneg (show 0≤1+log (T:ℝ) by linarith) hb.le]
  have bound (n : ℕ) (hn : 0<n) : W n≤M*(1+(log n)^b) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have nr := positive_cap hn
      have npos : 0<(n:ℝ) := by exact_mod_cast hn
      have rpos : 0<(r 3 n:ℝ) := by exact_mod_cast nr
      have logn := log_nonneg (by exact_mod_cast hn : 1≤(n:ℝ))
      by_cases small : n<T
      · have changeN : W n≤log (T:ℝ) := log_le_log (div_pos npos rpos)
          ((div_le_self npos.le (by exact_mod_cast nr)).trans (by exact_mod_cast small.le))
        have also : log (T:ℝ)≤M := by dsimp [M]; linarith [div_nonneg lc hb.le]
        exact changeN.trans (also.trans (by nlinarith [mul_nonneg mp.le (rpow_nonneg logn b)]))
      let m := budget (1-b) n
      have lx := wb n (by dsimp [T] at small; omega)
      obtain ⟨mpos,mlt,drop⟩ := budget_laws hb lx hn
      have mreal : (0:ℝ) < m := by exact_mod_cast mpos
      have mr := positive_cap mpos
      have mrpos : 0<(r 3 m:ℝ) := by exact_mod_cast mr
      have next : n*r 3 m≤C*m*r 3 n := Nat.le_of_not_gt (event n (by dsimp [T] at small; omega))
      have frac : (n:ℝ)/r 3 n ≤ (C:ℝ)*((m:ℝ)/r 3 m) := by
        rw [←mul_div_assoc]
        apply (div_le_div_iff₀ rpos mrpos).mpr
        exact_mod_cast next
      have lw := log_le_log (div_pos npos rpos) frac
      rw [log_mul tc.ne' (div_pos mreal mrpos).ne'] at lw
      change W n≤log (C:ℝ)+W m at lw
      have pot := potential_drop (by linarith : 0<log (n:ℝ))
        (log_nonneg (by exact_mod_cast mpos : 1≤(m:ℝ))) hb (by linarith) drop
      have sub := ih m mlt mpos
      nlinarith only [lw,sub,mb,mul_le_mul_of_nonneg_left pot mp.le]
  have compare := logtop.eventually (sixth_dominates b (M*(2*10^172)) hb hsmall (by positivity))
  obtain ⟨n,num,up,hn⟩ := (compare.and (Erdos142KMResultSix.eventually_interval.and (eventually_gt_atTop 0))).exists
  have rpos : 0<(r 3 n:ℝ) := by exact_mod_cast positive_cap hn
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have eq := log_le_log rpos up
  rw [log_mul npos.ne' (exp_pos _).ne',log_exp] at eq
  have lb := bound n hn
  rw [W,log_div npos.ne' rpos.ne'] at lb
  let K : ℝ := 2*10^172
  let U := (log (n:ℝ)/(1+log (log n)))^((6:ℝ)⁻¹)
  let V := 1+(log (n:ℝ))^b
  change M*K*V<U at num
  change log (r 3 n:ℝ)≤log (n:ℝ)+(-U)/K at eq
  change log (n:ℝ)-log (r 3 n:ℝ)≤M*V at lb
  rw [neg_div] at eq
  have bd : U/K≤M*V := by linarith only [lb,eq]
  rw [mul_right_comm M K V] at num
  have kpos : (0:ℝ)<K := mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (by norm_num : (0:ℝ)<10) 172)
  exact num.not_ge ((div_le_iff₀ kpos).mp bd)

/-- For every constant factor and every positive η below 1/6, infinitely
many lengths defeat every list of at most N exp(−(log N)^(5/6+η)) differences. -/
theorem unrestricted_obstruction {η : ℝ} (hη : 0<η) (he : η<1/6) (C : ℕ) :
    ∃ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D.card≤budget (5/6+η) N →
      ∃ A⊆range N, FreeAt 3 D A ∧ C*r 3 N<A.card := by
  let b := 1/6-η
  have hb : 0<b := sub_pos.mpr he
  have small : b<1/6 := by dsimp [b]; linarith
  have ex : 1-b=5/6+η := by dsimp [b]; ring
  have top := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  apply (jump_frequently hb small (4*(C+1)) (by omega)).and_eventually
    (top.and (eventually_gt_atTop 0)) |>.mono
  rintro N ⟨jump,big,nonzero⟩ D size
  have pos := (budget_laws hb big nonzero).1
  rw [←ex] at size
  obtain ⟨A,fit,free,lower⟩ := avoid_steps (by decide : 3≤3) pos D size N
  refine ⟨A,fit,free,?_⟩
  by_contra! no
  have upper := Nat.mul_le_mul_left (4*budget (1-b) N) no
  nlinarith only [jump,lower,upper,Nat.zero_le (budget (1-b) N*r 3 N)]

/-- Along one strictly increasing sequence the multiplicative overestimate
diverges for every admissible choice of the direction lists. -/
theorem unbounded_subsequence {η : ℝ} (hη : 0<η) (he : η<1/6) :
    ∃ N : ℕ→ℕ, StrictMono N ∧ ∀ j : ℕ, ∀ D : Finset ℕ, D.card≤budget (5/6+η) (N j) →
      ∃ A⊆range (N j), FreeAt 3 D A ∧ j*r 3 (N j)<A.card := by
  classical
  have choices (j limit : ℕ) := frequently_atTop.mp (unrestricted_obstruction hη he j) limit
  choose pick large spec using choices
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0 0) (fun i prev => pick (i+1) (prev+1))
  refine ⟨N,strictMono_nat_of_lt_succ (fun i => large (i+1) (N i+1)),?_⟩
  intro j
  cases j with
  | zero => exact spec 0 0
  | succ j => exact spec (j+1) (N j+1)

end Erdos142DirectionScales
