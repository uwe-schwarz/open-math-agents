import Erdos142ScaleCurvature
import Erdos142SumsetModel
import Erdos142FoldResult

/-! A padded product of two unrestricted integer caps transfers the actual
short-scale density, including the Rankin exponent, to every dyadic window. -/
noncomputable section
namespace Erdos142RankinWindow
open Finset Filter Real Erdos142General Erdos142General.Periodic
open scoped Classical Asymptotics

/-- In the interval of length ((2t−1)(2n−1)+1)/2 one can use every pair
from independent optimal sets of widths t and n. -/
theorem product {k n t : ℕ} (hk : 2≤k) (hn : 0<n) (ht : 0<t) :
    r k t * r k n ≤ r k ((2*t-1)*(n-1)+t) := by
  classical
  obtain ⟨A,af,ac,az⟩ := r_spec (by omega : 0<k) t
  obtain ⟨B,bf,bc,bz⟩ := r_spec (by omega : 0<k) n
  let p := 2*t-1
  have pp : 0<p := by dsimp [p]; omega
  let pack (z : ℕ×ℕ) := p*z.2+z.1
  let S := (A×ˢB).image pack
  have low {u} (hu : u∈A) : u<t := mem_range.mp (af hu)
  have fit : S⊆range (p*(n-1)+t) := by
    intro z hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨au,bv⟩ := mem_product.mp huv
    have vlt := mem_range.mp (bf bv)
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left p (by omega)) (low au))
  have inj : Set.InjOn pack (↑(A×ˢB)) := by
    rintro ⟨u,v⟩ huv ⟨w,y⟩ hwy e
    have ul := low (mem_product.mp huv).1
    have wl := low (mem_product.mp hwy).1
    have eq : u=w := by
      have m := congrArg (·%p) e
      simpa only [pack,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (show u<p by dsimp [p]; omega),
        Nat.mod_eq_of_lt (show w<p by dsimp [p]; omega)] using m
    subst w
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp (Nat.add_right_cancel e))
  have cap : APFree k S := by
    intro a d row
    have select (i : ℕ) : ∃z : ℕ×ℕ,i<k → z∈A×ˢB ∧ pack z=a+i*d := by
      by_cases hi : i<k
      · obtain ⟨z,hz,e⟩ := mem_image.mp (row i hi); exact ⟨z,fun _=>⟨hz,e⟩⟩
      · exact ⟨(0,0),fun e=>False.elim (hi e)⟩
    choose z hz using select
    let x (i : ℕ) := (z i).1
    let y (i : ℕ) := (z i).2
    have ax (i) (hi:i<k) : x i∈A := (mem_product.mp (hz i hi).1).1
    have by' (i) (hi:i<k) : y i∈B := (mem_product.mp (hz i hi).1).2
    have line (i) (hi:i<k) : p*y i+x i=a+i*d := (hz i hi).2
    have both (i) (hi:i+2<k) : x i+x (i+2)=2*x (i+1) ∧ y i+y (i+2)=2*y (i+1) := by
      have a0 := line i (by omega)
      have a1 := line (i+1) (by omega)
      have a2 := line (i+2) hi
      have e : p*(y i+y (i+2))+(x i+x (i+2))=p*(2*y (i+1))+2*x (i+1) := by
        linear_combination a0+a2-2*a1
      have lo0 := low (ax i (by omega))
      have lo1 := low (ax (i+1) (by omega))
      have lo2 := low (ax (i+2) hi)
      have ex := congrArg (·%p) e
      simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt
        (show x i+x (i+2)<p by dsimp [p]; omega),
        Nat.mod_eq_of_lt (show 2*x (i+1)<p by dsimp [p]; omega)] at ex
      rw [ex] at e
      exact ⟨ex,Nat.eq_of_mul_eq_mul_left pp (Nat.add_right_cancel e)⟩
    have ex := Erdos142SumsetModel.first_equal hk ac x ax (fun i hi=>(both i hi).1)
    have ey := Erdos142SumsetModel.first_equal hk bc y by' (fun i hi=>(both i hi).2)
    have l := line 0 (by omega)
    have r := line 1 (by omega)
    rw [ex,ey] at l
    omega
  simpa only [S,card_image_of_injOn inj,card_product,az,bz] using le_r fit cap

/-- The total logarithmic doubling loss is controlled by the true cap
density at a length depending only on the number of doublings. -/
theorem sum_le_density {k n : ℕ} (hk : 2≤k) (hn : 0<n) (J : ℕ) :
    (∑i∈range (J+1),doublingLoss k (2^i*n)) ≤ log 2 - log (density k (2^J)) := by
  let t := 2^J
  have tp : 0<t := by dsimp [t]; positivity
  have pack : r k t*r k n≤r k (2*t*n) := (product hk hn tp).trans (r_mono k (by
    have a := Nat.mul_le_mul_right (n-1) (show 2*t-1≤2*t by omega)
    have b : 2*t*(n-1)+2*t=2*t*n := by
      rw [←Nat.mul_succ,show (n-1).succ=n by omega]
    omega))
  have dp := density_pos (k:=k) hk tp
  have dn := density_pos (k:=k) hk hn
  have dense : density k t * density k n/2 ≤ density k (2*t*n) := by
    unfold density
    push_cast
    have tpos : 0<(t:ℝ) := by exact_mod_cast tp
    have npos : 0<(n:ℝ) := by exact_mod_cast hn
    field_simp
    nlinarith only [show (r k t:ℝ)*r k n≤r k (2*t*n) by exact_mod_cast pack]
  have compare := log_le_log (by positivity : 0<density k t*density k n/2) dense
  rw [log_div (mul_ne_zero dp.ne' dn.ne') (by norm_num),log_mul dp.ne' dn.ne'] at compare
  have telescope (j:ℕ) : (∑i∈range j,doublingLoss k (2^i*n))=
      log (density k n)-log (density k (2^j*n)) := by
    induction j with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih]; simp only [doublingLoss,pow_succ',Nat.mul_assoc]; ring
  rw [telescope,pow_succ']
  change log (density k n)-log (density k (2*t*n)) ≤ log 2-log (density k t)
  linarith

/-- Transfer the full prefactor and exponent of an interval lower bound
to a finite sum of doubling losses, uniformly in the starting length. -/
theorem of_rankin_bound {k m : ℕ} {w : ℝ} (hk : 2≤k)
    (bound : Erdos142SlabResult.Bound k m (1/2) w) :
    ∃K : ℝ,∀ᶠ J : ℕ in atTop,∀n : ℕ,0<n →
      let t := ((J:ℝ)*log 2)^((m:ℝ)⁻¹)
      (∑i∈range (J+1),doublingLoss k (2^i*n)) ≤
        K-(1/2)*log t+(m:ℝ)*w^((m:ℝ)⁻¹)*t := by
  obtain ⟨c,cp,low⟩ := bound
  refine ⟨log 2-log c,?_⟩
  have grows : Tendsto (fun J : ℕ=>(2:ℕ)^J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [grows.eventually low,eventually_ge_atTop (1:ℕ)] with J large jp
  intro n hn
  let U : ℕ := 2^J
  let t := ((J:ℝ)*log 2)^((m:ℝ)⁻¹)
  have Up : 0<(U:ℝ) := by dsimp [U]; positivity
  have ld : log (U:ℝ)=(J:ℝ)*log 2 := by dsimp [U]; push_cast; rw [log_pow]
  have tp : 0<t := by
    dsimp [t]; apply rpow_pos_of_pos
    exact mul_pos (by exact_mod_cast jp : 0<(J:ℝ)) (log_pos (by norm_num))
  let b := (m:ℝ)*w^((m:ℝ)⁻¹)*t
  change c*(U:ℝ)*((log (U:ℝ))^((m:ℝ)⁻¹))^(1/2:ℝ)*
    exp (-((m:ℝ)*w^((m:ℝ)⁻¹)*((log (U:ℝ))^((m:ℝ)⁻¹))))≤r k U at large
  rw [ld] at large
  have dense : c*t^(1/2:ℝ)*exp (-b)≤density k U := by
    apply (le_div_iff₀ Up).mpr
    calc _ = c*(U:ℝ)*t^(1/2:ℝ)*exp (-b) := by ring
         _ ≤ _ := large
  have comp := log_le_log (by positivity : 0<c*t^(1/2:ℝ)*exp (-b)) dense
  rw [log_mul (by positivity) (exp_ne_zero _),log_mul cp.ne' (by positivity),log_rpow tp,log_exp] at comp
  have sum := sum_le_density hk hn J
  change (∑i∈range (J+1),doublingLoss k (2^i*n)) ≤ log 2-log c-1/2*log t+b
  change _≤log 2-log (density k U) at sum
  linarith

/-- At k≥5 the cumulative loss has the Rankin exponent 1/⌈log₂ k⌉, even on
windows starting at arbitrarily large integers that may depend on the width. -/
theorem rankin {k : ℕ} (hk : 5≤k) :
    let n := Nat.clog 2 k-2
    let m := n+2
    let w := 2*log (Erdos142FoldResult.factor k)*
      Erdos142MultiAsymptotic.weight (Erdos142FlexibleResult.radices (fun _=>0) 1 n)
    ∃K : ℝ,∀ᶠ J : ℕ in atTop,∀N : ℕ,0<N →
      let t := ((J:ℝ)*log 2)^((m:ℝ)⁻¹)
      (∑i∈range (J+1),doublingLoss k (2^i*N)) ≤
        K-(1/2)*log t+(m:ℝ)*w^((m:ℝ)⁻¹)*t := by
  exact of_rankin_bound (k:=k) (m:=Nat.clog 2 k-2+2) (by omega) (Erdos142FoldResult.every_length hk)

/-- On sixth-power windows the cumulative loss is at most quadratic in
the sixth root for every k≥5. -/
theorem sixth_window {k : ℕ} (hk : 5≤k) :
    ∃K : ℝ,0<K ∧ ∀ᶠ T : ℕ in atTop,∀n : ℕ,0<n →
      (∑i∈range (T^6),doublingLoss k (2^i*n)) ≤ K*(T:ℝ)^2 := by
  let w := 2*log (Erdos142FoldResult.factor 5)*
    Erdos142MultiAsymptotic.weight (Erdos142FlexibleResult.radices (fun _=>0) 1 1)
  have five : Erdos142SlabResult.Bound 5 3 (1/2) w := by
    have eq : Nat.clog 2 5=3 := by decide
    simpa only [eq,show 3-2=1 by decide,show 1+2=3 by decide,w] using
      Erdos142FoldResult.every_length (k:=5) (by decide)
  obtain ⟨c,cp,baseline⟩ := five
  have higher : Erdos142SlabResult.Bound k 3 (1/2) w := by
    refine ⟨c,cp,?_⟩
    filter_upwards [baseline] with N low
    apply low.trans
    exact_mod_cast (show r 5 N≤r k N by
      obtain ⟨A,fit,cap,card⟩ := r_spec (N:=N) (k:=5) (by decide)
      rw [←card]; exact le_r fit (fun a d row=>cap a d (fun j hj=>row j (by omega))))
  obtain ⟨C,estimate⟩ := of_rankin_bound (by omega : 2≤k) higher
  let B := (3:ℝ)*w^((3:ℝ)⁻¹)
  refine ⟨|C|+|B|+1,by positivity,?_⟩
  have grow : Tendsto (fun T : ℕ=>T^6) atTop atTop :=
    tendsto_pow_atTop (by decide : 6≠0)
  filter_upwards [grow.eventually estimate,eventually_ge_atTop (2:ℕ)] with T est two
  intro n hn
  let V : ℝ := (((T:ℝ)^6)*log 2)^((3:ℝ)⁻¹)
  have tr : (2:ℝ)≤T := by exact_mod_cast two
  have square : 1≤(T:ℝ)^2 := by nlinarith
  have lo : 1≤V := by
    dsimp only [V]
    apply one_le_rpow _ (by norm_num)
    have six : (2:ℝ)^6≤(T:ℝ)^6 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_right six (log_nonneg (by norm_num : (1:ℝ)≤2)),Real.log_two_gt_d9]
  have hi : V≤(T:ℝ)^2 := by
    calc
      V ≤ ((T:ℝ)^6)^((3:ℝ)⁻¹) := by
        apply rpow_le_rpow (by positivity) _ (by norm_num)
        exact mul_le_of_le_one_right (by positivity) (Real.log_two_lt_d9.le.trans (by norm_num))
      _ = (T:ℝ)^2 := by
        rw [←rpow_natCast (T:ℝ) 6,←rpow_mul (Nat.cast_nonneg T)]
        norm_num
  have shrink := sum_range_succ (fun i=>doublingLoss k (2^i*n)) (T^6)
  have start := est n hn
  change _ ≤ C-1/2*log _+B*_ at start
  push_cast at start
  change _ ≤ C-1/2*log V+B*V at start
  have loss := doublingLoss_nonneg (k:=k) (n:=2^(T^6)*n) (by omega) (by positivity)
  have linear : B*V ≤ |B| * (T:ℝ)^2 := mul_le_mul (le_abs_self _) hi (zero_le_one.trans lo) (abs_nonneg _)
  have intercept := mul_le_mul_of_nonneg_left square (abs_nonneg C)
  nlinarith only [start,shrink,loss,log_nonneg lo,linear,intercept,le_abs_self C,square]

/-- For five or more terms, a bounded increase of the reciprocal squared
loss across a doubling, tested at any fixed positive loss, would force
the periodic asymptotic equivalent. The bound C can be arbitrarily large. -/
theorem canonical_iff_inverse_square {k : ℕ} (hk : 5≤k) {C : ℝ} (cp : 0<C) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
      ∀s : ℝ, 1 ≤ s → ∀ᶠ n : ℕ in atTop,
        (sqrt s)⁻¹ ≤ doublingLoss k n → (sqrt (s+C))⁻¹ ≤ doublingLoss k (2*n) := by
  constructor
  · intro canonical s sp
    have sq := sqrt_pos.mpr (zero_lt_one.trans_le sp)
    have bigger := sqrt_lt_sqrt (zero_le_one.trans sp) (by linarith : s<s+C)
    have gap : 0<(sqrt s)⁻¹-(sqrt (s+C))⁻¹ := sub_pos.mpr ((inv_lt_inv₀ (sq.trans bigger) sq).mpr bigger)
    have drops := (Erdos142ScaleCurvature.canonical_iff (by omega : 3≤k)).mp canonical _ gap
    filter_upwards [drops] with n bound threshold
    linarith
  · intro steps
    apply (Erdos142ScaleCurvature.canonical_iff (by omega : 3≤k)).mpr
    intro ε ep
    let s := 1+(ε⁻¹)^2
    have sp : 1 ≤ s := by dsimp only [s]; linarith [sq_nonneg ε⁻¹]
    have sq := sqrt_pos.mpr (zero_lt_one.trans_le sp)
    have initial : (sqrt s)⁻¹≤ε := by
      have cmp : ε⁻¹ ≤ sqrt s := by
        apply (le_sqrt (by positivity) (zero_le_one.trans sp)).mpr
        dsimp only [s]; linarith
      simpa only [inv_inv] using (inv_le_inv₀ sq (inv_pos.mpr ep)).mpr cmp
    obtain ⟨K,kp,windows⟩ := sixth_window hk
    let W := sqrt (s+C)
    have wp : 0<W := sqrt_pos.mpr (by linarith)
    obtain ⟨T,upper,size,pos⟩ := (windows.and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (K*W)).and
        (eventually_ge_atTop (1:ℕ)))).exists
    let J := T^6
    have tr : (1:ℝ)≤T := by exact_mod_cast pos
    have jp : (1:ℝ)≤J := by dsimp [J]; exact_mod_cast (one_le_pow₀ pos : 1≤T^6)
    have level (i : ℕ) : 1 ≤ s+C*i := by
      have := mul_nonneg cp.le (Nat.cast_nonneg i); linarith
    have all (i : Fin J) : ∀ᶠ n : ℕ in atTop,
        (sqrt (s+C*i.val))⁻¹≤doublingLoss k (2^i.val*n) →
        (sqrt (s+C*(i.val+1)))⁻¹≤doublingLoss k (2^(i.val+1)*n) := by
      have go : Tendsto (fun n : ℕ=>2^i.val*n) atTop atTop :=
        tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n (by positivity : 0<2^i.val)) tendsto_id
      have rule := go.eventually (steps _ (level i))
      convert rule using 1
      ext n
      rw [pow_succ',Nat.mul_assoc,show s+C*(i.val+1)=s+C*i.val+C by ring]
    filter_upwards [Filter.eventually_all.mpr all,eventually_ge_atTop (1:ℕ)] with n rules hn
    have small : doublingLoss k n≤ε := by
      by_contra! bad
      have seq (i : ℕ) (hi : i≤J) : (sqrt (s+C*i))⁻¹≤doublingLoss k (2^i*n) := by
        induction i with
        | zero => simpa using initial.trans bad.le
        | succ i ih => simpa only [Nat.cast_add,Nat.cast_one] using rules ⟨i,by omega⟩ (ih (by omega))
      have each (i) (hi : i∈range J) : (sqrt (s+C*J))⁻¹≤doublingLoss k (2^i*n) := by
        have le := (mem_range.mp hi).le
        apply le_trans _ (seq i le)
        apply (inv_le_inv₀ (sqrt_pos.mpr (zero_lt_one.trans_le (level J)))
          (sqrt_pos.mpr (zero_lt_one.trans_le (level i)))).mpr
        apply sqrt_le_sqrt
        gcongr
      have lower := sum_le_sum each
      rw [sum_const,card_range,nsmul_eq_mul] at lower
      have estimate := upper n hn
      have load := lower.trans estimate
      have cap : sqrt (s+C*J)≤W*(T:ℝ)^3 := by
        apply sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        have eq : W^2=s+C := sq_sqrt (by linarith)
        have jcast : (J:ℝ)=(T:ℝ)^6 := by dsimp [J]; push_cast; rfl
        have slack := mul_le_mul_of_nonneg_left jp (zero_le_one.trans sp)
        rw [mul_pow,eq,←pow_mul,show 3*2=6 by decide,←jcast]
        nlinarith
      have bound := (div_le_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le (level J)))).mp
        (show (J:ℝ)/sqrt (s+C*J)≤K*(T:ℝ)^2 by simpa only [div_eq_mul_inv] using load)
      have extra := mul_le_mul_of_nonneg_left cap (show 0≤K*(T:ℝ)^2 by positivity)
      have large := mul_lt_mul_of_pos_right size (show 0<(T:ℝ)^5 by positivity)
      dsimp only [J] at bound extra
      push_cast at bound extra
      nlinarith only [bound,extra,large]
    have nonneg := doublingLoss_nonneg (k:=k) (n:=2*n) (by omega) (by omega)
    linarith

end Erdos142RankinWindow
