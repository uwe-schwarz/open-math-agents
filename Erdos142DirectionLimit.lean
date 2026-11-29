import Erdos142DirectionScales

/-! Difference-list obstruction at the logarithmically corrected endpoint. -/
namespace Erdos142DirectionLimit
open Finset Filter Real Erdos142General Erdos142DirectionTests
open scoped Topology

/-- Width removed on the logarithmic scale. -/
noncomputable def width (ζ t : ℝ) := t^(5/6:ℝ)*(1+log t)^(1/6+ζ)
private noncomputable def potential (t : ℝ) := (t/(1+log t))^((6:ℝ)⁻¹)

/-- A list of this length omits a factor `exp((log N)^(5/6) *
(1+log log N)^(1/6+ζ))` of the available directions. -/
noncomputable def budget (ζ : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ)*exp (-width ζ (log N))⌋₊

/-- The logarithmic width grows sublinearly. -/
theorem width_le {ζ ε : ℝ} (hz : 0<ζ) (he : 0<ε) : ∀ᶠ t : ℝ in atTop, width ζ t≤ε*t := by
  let a := 1/6+ζ
  have ha : 0<a := by dsimp [a]; linarith
  have c : (0:ℝ)<ε/2^a := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ)<1/6)).bound c] with t ht hl lim
  simp only [norm_eq_abs,abs_of_nonneg (rpow_nonneg (by linarith : 0≤log t) _),
    abs_of_nonneg (rpow_nonneg ht.le _)] at lim
  have sm := rpow_le_rpow (by linarith : 0≤1+log t) (by linarith : 1+log t≤2*log t) ha.le
  rw [mul_rpow (by norm_num) (by linarith)] at sm
  have lh := mul_le_mul_of_nonneg_left lim (show 0≤(2:ℝ)^a by positivity)
  have eq : (2:ℝ)^a*(ε/2^a*t^(1/6:ℝ))=ε*t^(1/6:ℝ) := by field_simp
  rw [eq] at lh
  change t^(5/6:ℝ)*(1+log t)^a≤ε*t
  calc _ ≤ t^(5/6:ℝ)*(ε*t^(1/6:ℝ)) := mul_le_mul_of_nonneg_left (sm.trans lh) (rpow_nonneg ht.le _)
       _ = ε*(t^(5/6:ℝ)*t^(1/6:ℝ)) := by ring
       _ = ε*t := by rw [←rpow_add ht]; norm_num

private lemma width_small {ζ : ℝ} (hz : 0<ζ) : ∀ᶠ t : ℝ in atTop, width ζ t≤t/2 := by
  simpa only [one_div,inv_mul_eq_div] using width_le hz (by norm_num : (0:ℝ)<1/2)

theorem budget_laws {ζ : ℝ} (hz : 0<ζ) : ∀ᶠ n : ℕ in atTop,
    0<budget ζ n ∧ budget ζ n<n ∧ 1≤log (log (budget ζ n:ℝ)) ∧
    log (budget ζ n:ℝ)+width ζ (log n)≤log n := by
  let t (n : ℕ) := log (n:ℝ)
  have large : Tendsto t atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have half : Tendsto (fun n => t n/2) atTop atTop := large.atTop_div_const (by norm_num)
  have low : Tendsto (fun n => ⌊exp (t n/2)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp half)
  have lower : ∀ᶠ n : ℕ in atTop, ⌊exp (t n/2)⌋₊≤budget ζ n := by
    filter_upwards [large.eventually (width_small hz),eventually_gt_atTop 0] with n h hn
    apply Nat.floor_mono
    change exp (t n/2)≤(n:ℝ)*exp (-width ζ (t n))
    rw [←exp_log (show (0:ℝ)<n by exact_mod_cast hn),←exp_add]
    apply exp_le_exp.mpr
    change t n/2≤t n+ -width ζ (t n)
    linarith
  have mtop := tendsto_atTop_mono' atTop lower low
  have ltop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp mtop)
  filter_upwards [mtop.eventually_gt_atTop 0, large.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ltop).eventually_ge_atTop 1,eventually_gt_atTop 0] with n hm ht hl hn
  have hpos : 0<width ζ (t n) := by
    unfold width
    exact mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith [log_nonneg ht]) _)
  have hi : (budget ζ n:ℝ)≤(n:ℝ)*exp (-width ζ (t n)) := Nat.floor_le (by positivity)
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have strict := hi.trans_lt (mul_lt_of_lt_one_right hnr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)))
  have lh := log_le_log (show (0:ℝ)<budget ζ n by exact_mod_cast hm) hi
  rw [log_mul hnr.ne' (exp_pos _).ne',log_exp] at lh
  exact ⟨hm,by exact_mod_cast strict,hl,by change log (budget ζ n:ℝ)+width ζ (t n)≤t n; dsimp [t] at *; linarith⟩

private lemma drop {s t ζ : ℝ} (hs : 0<s) (hs1 : 1≤log s) (hst : s≤t)
    (step : s+width ζ t≤t) : (1+log t)^ζ/12 ≤ potential t-potential s := by
  let A := 1+log t
  let B := 1+log s
  have ht := hs.trans_le hst
  have hlog := log_le_log hs hst
  have ap : 0<A := by dsimp [A]; linarith
  have bp : 0<B := by dsimp [B]; linarith
  have logratio := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at logratio
  have changeLog := mul_le_mul_of_nonneg_right logratio hs.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hs.ne',one_mul] at changeLog
  have den : (t-s)/(2*A) ≤ t/A - s/B := by
    field_simp [ap.ne',bp.ne']
    dsimp [A,B]
    nlinarith only [changeLog,mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hs1)]
  have am := geom_mean_le_arith_mean2_weighted (show (0:ℝ)≤(6:ℝ)⁻¹ by norm_num)
    (show (0:ℝ)≤5/6 by norm_num) (div_pos hs bp).le (div_pos ht ap).le (by norm_num)
  have id : (t/A)^((6:ℝ)⁻¹)*(t/A)^(5/6:ℝ)=t/A := by rw [←rpow_add (div_pos ht ap)]; norm_num
  have goal' : A^ζ/12*(t/A)^(5/6:ℝ)≤((t/A)^((6:ℝ)⁻¹)-(s/B)^((6:ℝ)⁻¹))*(t/A)^(5/6:ℝ) := by
    have width_id : A^ζ/12*(t/A)^(5/6:ℝ)=width ζ t/(12*A) := by
      change A^ζ/12*(t/A)^(5/6:ℝ)=t^(5/6:ℝ)*A^(1/6+ζ)/(12*A)
      rw [div_rpow ht.le ap.le]
      field_simp [ap.ne',(rpow_pos_of_pos ap (5/6:ℝ)).ne']
      ring_nf
      rw [←rpow_add_one ap.ne',←rpow_add ap]
      ring_nf
    rw [width_id,sub_mul,id]
    have d := (div_le_div_iff_of_pos_right (by linarith : 0<12*A)).mpr (show width ζ t≤t-s by linarith)
    have d' : (t-s)/(12*A)=(t-s)/(2*A)/6 := by ring
    rw [d'] at d
    linarith only [d,den,am]
  exact le_of_mul_le_mul_right goal' (rpow_pos_of_pos (div_pos ht ap) _)

private lemma potential_large : Tendsto potential atTop atTop := by
  have lower := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).atTop_div_const
    (by norm_num : (0:ℝ)<3))
  apply tendsto_atTop_mono' atTop _ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<(6:ℝ)⁻¹)).comp lower)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have tp : 0<t := by linarith
  have pos : 0<1+log t := by linarith only [log_nonneg ht]
  have logb := log_le_rpow_div tp.le (by norm_num : (0:ℝ)<1/2)
  have one := one_le_rpow ht (by norm_num : (0:ℝ)≤1/2)
  have prod : t^(1/2:ℝ)*t^(1/2:ℝ)=t := by rw [←rpow_add tp]; norm_num
  apply rpow_le_rpow (by positivity : 0≤t^(1/2:ℝ)/3) _ (by norm_num)
  apply (le_div_iff₀ pos).mpr
  nlinarith only [mul_le_mul_of_nonneg_left logb (rpow_nonneg tp.le (1/2:ℝ)),prod,
    mul_le_mul_of_nonneg_left one (rpow_nonneg tp.le (1/2:ℝ))]

private noncomputable def K : ℝ := 2*10^172
set_option maxRecDepth 8192 in
private lemma Kpos : 0<K := mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (by norm_num : (0:ℝ)<10) 172)

set_option maxRecDepth 8192 in
theorem density_jump {ζ : ℝ} (hz : 0<ζ) (C : ℕ) (hc : 0<C) :
    ∃ᶠ n : ℕ in atTop, C*budget ζ n*r 3 n < n*r 3 (budget ζ n) := by
  by_contra no
  have logtop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ltop := tendsto_log_atTop.comp logtop
  have gains := (tendsto_rpow_atTop hz).comp (tendsto_const_nhds.add_atTop (C:=1) ltop)
  obtain ⟨start,work⟩ := eventually_atTop.mp ((budget_laws hz).and ((not_frequently.mp no).and
    ((gains.eventually_ge_atTop (24*K*log (C:ℝ))).and (logtop.eventually_ge_atTop 1))))
  let T := start+1
  have cpos : (0:ℝ)<C := by exact_mod_cast hc
  let P (n : ℕ) := max 0 (potential (log n))
  let W (n : ℕ) := log ((n:ℝ)/r 3 n)
  have bound (n : ℕ) (hn : 0<n) : W n≤log (T:ℝ)+P n/(2*K) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have npos : (0:ℝ)<n := by exact_mod_cast hn
      have rp : (0:ℝ)<r 3 n := by exact_mod_cast Periodic.r_pos (by decide : 2≤3) hn
      by_cases small : n<T
      · have low : W n≤log (T:ℝ) := log_le_log (div_pos npos rp)
          ((div_le_self npos.le (by exact_mod_cast Periodic.r_pos (by decide : 2≤3) hn)).trans
            (by exact_mod_cast small.le))
        exact low.trans (le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by linarith only [Kpos])))
      let m := budget ζ n
      obtain ⟨⟨hm,hmn,ls,wd⟩,bad,ample,lt⟩ := work n (by dsimp [T] at small; omega)
      have mpos : (0:ℝ) < m := by exact_mod_cast hm
      have rm : (0:ℝ)<r 3 m := by exact_mod_cast Periodic.r_pos (by decide : 2≤3) hm
      have sm : 0<log (m:ℝ) := by
        by_contra! nh
        have lower : 0≤log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
        rw [show log (budget ζ n:ℝ)=0 from le_antisymm nh lower,log_zero] at ls
        norm_num at ls
      have d := drop sm ls (log_le_log mpos (by exact_mod_cast hmn.le)) wd
      change 24*K*log (C:ℝ)≤(1+log (log n))^ζ at ample
      change (1+log (log n))^ζ/12≤potential (log n)-potential (log m) at d
      have frac : (n:ℝ)/r 3 n≤(C:ℝ)*((m:ℝ)/r 3 m) := by
        rw [←mul_div_assoc]
        apply (div_le_div_iff₀ rp rm).mpr
        exact_mod_cast Nat.le_of_not_gt bad
      have lw := log_le_log (div_pos npos rp) frac
      rw [log_mul cpos.ne' (div_pos mpos rm).ne'] at lw
      change W n≤log (C:ℝ)+W m at lw
      have main := ih m hmn hm
      have mp : 0≤potential (log (m:ℝ)) := rpow_nonneg (div_nonneg sm.le (by linarith only [ls])) _
      have pp : 0≤potential (log (n:ℝ)) := rpow_nonneg (div_nonneg (by linarith only [lt])
        (by linarith only [log_nonneg lt])) _
      simp only [P,max_eq_right mp,max_eq_right pp] at main ⊢
      have divd : log (C:ℝ)≤(potential (log n)-potential (log m))/(2*K) :=
        (le_div_iff₀ (by linarith only [Kpos])).mpr (by linarith only [ample,d])
      rw [sub_div] at divd
      linarith only [main,lw,divd]
  obtain ⟨n,ub,high,hn⟩ := (Erdos142KMResultSix.eventually_interval.and
    (((potential_large.comp logtop).eventually_gt_atTop (2*K*log (T:ℝ))).and (eventually_gt_atTop 0))).exists
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have rp : (0:ℝ)<r 3 n := by exact_mod_cast Periodic.r_pos (by decide : 2≤3) hn
  have din := log_le_log rp ub
  rw [log_mul nr.ne' (exp_pos _).ne',log_exp] at din
  change log (r 3 n:ℝ)≤log n + -(potential (log n))/K at din
  rw [neg_div] at din
  have wb := bound n hn
  have hT := log_nonneg (show 1≤(T:ℝ) by exact_mod_cast (show 1≤T by dsimp [T]; omega))
  change 2*K*log (T:ℝ)<potential (log n) at high
  have norm : 0≤potential (log (n:ℝ)) := (mul_nonneg (by linarith only [Kpos]) hT).trans high.le
  simp only [W,P,max_eq_right norm,log_div nr.ne' rp.ne'] at wb
  have quotient : potential (log n)/(2*K)≤log (T:ℝ) := by
    rw [show potential (log n)/(2*K)=potential (log n)/K/2 by ring] at wb ⊢
    linarith only [wb,din]
  exact high.not_ge (by simpa only [mul_comm (log (T:ℝ)) (2*K)] using
    (div_le_iff₀ (show 0<2*K by linarith only [Kpos])).mp quotient)

/-- For every positive ζ the indicated list size gives unbounded overestimates
of the unrestricted Roth number on a single increasing sequence of interval lengths. -/
theorem unbounded_subsequence {ζ : ℝ} (hz : 0<ζ) :
    ∃ N : ℕ→ℕ, StrictMono N ∧ ∀ j : ℕ, ∀ D : Finset ℕ, D.card≤budget ζ (N j) →
      ∃ A⊆range (N j), FreeAt 3 D A ∧ j*r 3 (N j)<A.card := by
  classical
  have choices (j limit : ℕ) :=
    frequently_atTop.mp ((density_jump hz (4*(j+1)) (by omega)).and_eventually (budget_laws hz)) limit
  choose pick large spec using choices
  let N : ℕ→ℕ := Nat.rec (motive:=fun _ => ℕ) (pick 0 0) (fun i prev => pick (i+1) (prev+1))
  refine ⟨N,strictMono_nat_of_lt_succ (fun i => large (i+1) (N i+1)),?_⟩
  intro j D size
  have sp : 4*(j+1)*budget ζ (N j)*r 3 (N j)<N j*r 3 (budget ζ (N j)) ∧ 0<budget ζ (N j) := by
    cases j with
    | zero => exact ⟨(spec 0 0).1,(spec 0 0).2.1⟩
    | succ j => exact ⟨(spec (j+1) (N j+1)).1,(spec (j+1) (N j+1)).2.1⟩
  obtain ⟨A,fit,free,lower⟩ := avoid_steps (by decide : 3≤3) sp.2 D size (N j)
  refine ⟨A,fit,free,?_⟩
  by_contra! no
  have upper := Nat.mul_le_mul_left (4*budget ζ (N j)) no
  nlinarith only [sp.1,lower,upper,Nat.zero_le (budget ζ (N j)*r 3 (N j))]

end Erdos142DirectionLimit
