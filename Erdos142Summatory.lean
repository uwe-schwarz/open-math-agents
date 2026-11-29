import Erdos142PeriodicWindows
import Erdos142GeneralGrowth

/-! The ordinary summatory extremum detects every fixed relative doubling
loss. The comparison is quantitative and uses all integer lengths. -/
noncomputable section
namespace Erdos142Summatory
open Finset Filter Real Erdos142General
open scoped Topology Asymptotics

def mass (k N : ℕ) : ℝ := ∑ i ∈ range N, (r k (i+1):ℝ)
def loss (k n : ℕ) : ℝ := 2*(r k n:ℝ)-r k (2*n)
def total (k N : ℕ) : ℝ := ∑ i ∈ range N, loss k (i+1)

private theorem loss_pos {k : ℕ} (hk : 0<k) (n : ℕ) : 0≤loss k n := by
  unfold loss
  have b : r k (2*n) ≤ 2*r k n := by simpa only [two_mul] using r_add_le k n n hk
  exact sub_nonneg.mpr (by exact_mod_cast b)

private lemma sum_step (k n : ℕ) : mass k (n+1)=mass k n+r k (n+1) := sum_range_succ ..
private lemma total_step (k n : ℕ) : total k (n+1)=total k n+loss k (n+1) := sum_range_succ ..

/-- Pairing the even and odd terms compares the summatory doubling deficit
to twice the sum of all individual deficits, with only one endpoint error. -/
theorem pair (k N : ℕ) :
    2*total k N≤4*mass k N-mass k (2*N) ∧
    4*mass k N-mass k (2*N)≤2*total k N+r k (2*N) := by
  induction N with
  | zero => simp [total,mass]
  | succ N ih =>
    have m₁ : (r k (2*N):ℝ)≤r k (2*N+1) := by exact_mod_cast r_mono k (Nat.le_succ _)
    have m₂ : (r k (2*N+1):ℝ)≤r k (2*N+2) := by exact_mod_cast r_mono k (Nat.le_succ _)
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_step k (2*N+1),sum_step k (2*N),sum_step k N,total_step,loss]
    rw [show 2*(N+1)=2*N+2 by omega]
    constructor <;> linarith [ih.1,ih.2]

private theorem mass_upper (k N : ℕ) : mass k N≤N*r k N := by
  unfold mass
  calc
    _ ≤ ∑ _j∈range N,(r k N:ℝ) := sum_le_sum (fun i hi => by
      exact_mod_cast r_mono k (show i+1≤N from mem_range.mp hi))
    _ = _ := by simp

theorem mass_lower {k : ℕ} (hk : 0<k) (N : ℕ) : (N:ℝ)*r k N≤2*mass k N := by
  have symm := sum_range_reflect (fun i => (r k (i+1):ℝ)) N
  have cmp : (∑ _i∈range N,(r k N:ℝ)) ≤
      ∑ i∈range N,((r k (i+1):ℝ)+r k (N-1-i+1)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have eq : i+1+(N-1-i+1)=N+1 := by omega
    have bound := r_add_le k (i+1) (N-1-i+1) hk
    rw [eq] at bound
    exact_mod_cast (r_mono k (Nat.le_succ N)).trans bound
  rw [sum_add_distrib,symm] at cmp
  simpa [mass,two_mul] using cmp

private theorem persists {k N m : ℕ} (hk : 0<k) (hm : m≤N) :
    (m:ℝ)*loss k N≤total k N+2*m*r k m := by
  let F := fun i => loss k (i+1)
  have left : 0≤∑ i∈range (N-m),F i := sum_nonneg (fun _ _ => loss_pos hk _)
  have whole := sum_range_add F (N-m) m
  rw [Nat.sub_add_cancel hm] at whole
  have localLoss : ∀ i<m, loss k N-2*r k m≤F (N-m+i) := by
    intro i hi
    let n := N-m+i+1
    have le : n≤N := by dsimp [n]; omega
    have add := r_add_le k n (N-n) hk
    rw [Nat.add_sub_of_le le] at add
    have small := r_mono k (show N-n≤m by dsimp [n]; omega)
    have mono := r_mono k (Nat.mul_le_mul_left 2 le)
    change loss k N-2*r k m≤loss k n
    unfold loss
    have h₁ : (r k N:ℝ)≤r k n+r k (N-n) := by exact_mod_cast add
    have h₂ : (r k (N-n):ℝ)≤r k m := by exact_mod_cast small
    have h₃ : (r k (2*n):ℝ)≤r k (2*N) := by exact_mod_cast mono
    linarith
  have sum := sum_le_sum (s:=range m) (fun i hi => localLoss i (mem_range.mp hi))
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  change (m:ℝ)*loss k N≤(∑i∈range N,F i)+_
  linarith

/-- A large loss at a single scale forces a large summatory deficit. -/
theorem finite {k m N : ℕ} (hk : 0<k) (hm : m≤N) :
    2*m*loss k N ≤ 4*m*r k m + (4*mass k N-mass k (2*N)) := by
  linarith only [persists hk hm,(pair k N).1]

/-- Relative size of an extremum inside a triadic subinterval. -/
theorem small_scale {k N : ℕ} (hk : 3≤k) (j : ℕ) :
    2^j*r k (N/3^j)≤r k N := by
  have pack (m : ℕ) : ∀s : ℕ, 2^s*r k m ≤ r k (3^s*m) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^s*m))
  exact (pack _ j).trans (r_mono k (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self N (3^j)))

/-- The single-scale deficit, relative to r(N), tends to zero exactly
when the deficit of the ordinary summatory maximum is little-o of its mass. -/
theorem flat_iff {k : ℕ} (hk : 3≤k) :
    (∀ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, loss k n≤ε*r k n) ↔
    (∀ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, 4*mass k n-mass k (2*n)≤ε*mass k n) := by
  have mass_ge (N : ℕ) : (N:ℝ)≤mass k N := by
    calc
      _ = ∑ _i∈range N,(1:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => by
        exact_mod_cast (Periodic.r_pos (k:=k) (by omega) (Nat.zero_lt_succ i)))
  constructor
  · intro flat ε ep
    obtain ⟨T,small⟩ := eventually_atTop.mp (flat (ε/8) (by positivity))
    filter_upwards [eventually_ge_atTop T,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8*total k T/ε),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8/ε)] with N nT big many
    let M := mass k N
    have pos : 0≤M := (Nat.cast_nonneg N).trans (mass_ge N)
    have base : 8*total k T ≤ ε*M := by
      have less := (div_le_iff₀ ep).mp big
      nlinarith only [less,mul_le_mul_of_nonneg_left (mass_ge N) ep.le]
    have tail (i : ℕ) : loss k (T+i+1)≤ε/8*r k (T+i+1) := small _ (by omega)
    have sum := sum_le_sum (s:=range (N-T)) (fun i _ => tail i)
    rw [←mul_sum] at sum
    have decomp (f : ℕ→ℝ) := sum_range_add f T (N-T)
    have eqn := decomp (fun i => loss k (i+1))
    have eqm := decomp (fun i => (r k (i+1):ℝ))
    rw [Nat.add_sub_cancel' nT] at eqn eqm
    have tailsmall : (∑i∈range (N-T),(r k (T+i+1):ℝ))≤M := by
      change _≤∑i∈range N,(r k (i+1):ℝ)
      rw [eqm]
      exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have totalBound : total k N≤total k T+ε/8*M := by
      change (∑i∈range N,loss k (i+1))≤_
      rw [eqn]
      exact add_le_add (le_refl _) (sum.trans (mul_le_mul_of_nonneg_left tailsmall (by positivity)))
    have edge : (r k (2*N):ℝ)≤ε*M/2 := by
      have dl := loss_pos (k:=k) (by omega) N
      unfold loss at dl
      have nbig := (div_le_iff₀ ep).mp many
      have up := mul_le_mul_of_nonneg_right nbig (Nat.cast_nonneg (r k N): (0:ℝ)≤r k N)
      have ml := mul_le_mul_of_nonneg_left (mass_lower (k:=k) (by omega) N) ep.le
      change ε*((N:ℝ)*r k N)≤ε*(2*M) at ml
      nlinarith only [dl,up,ml]
    have upper := (pair k N).2
    change 4*M- mass k (2*N)≤ε*M
    linarith only [upper,totalBound,base,edge]
  · intro flat ε ep
    obtain ⟨j,size⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).eventually_ge_atTop
      (4/ε)).exists
    let b := 3^j
    have bp : 0<b := by dsimp [b]; positivity
    have br : (0:ℝ)<b := by exact_mod_cast bp
    let η := ε/(2*b)
    have eta : 0<η := by dsimp [η]; positivity
    filter_upwards [flat η eta,eventually_ge_atTop b] with N good hn
    let m := N/b
    have lm : m≤N := Nat.div_le_self .. 
    have mp : 0<m := (Nat.le_div_iff_mul_le bp).mpr (by simpa using hn)
    have cover : N≤2*b*m := by
      have mod := Nat.mod_add_div N b
      have less := Nat.mod_lt N bp
      have big := Nat.le_mul_of_pos_right b mp
      change N%b+b*m=N at mod
      rw [Nat.mul_assoc]; omega
    have gm := good.trans (mul_le_mul_of_nonneg_left (mass_upper k N) eta.le)
    have en : η*N≤ε*m := by
      dsimp [η]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have realcov : (N:ℝ)≤2*b*m := by exact_mod_cast cover
      nlinarith only [mul_le_mul_of_nonneg_left realcov ep.le]
    have gs : 4*mass k N-mass k (2*N)≤ε*m*r k N := by
      apply gm.trans
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right en (Nat.cast_nonneg _)
    have pack : (2:ℝ)^j*r k m≤r k N := by exact_mod_cast small_scale (N:=N) hk j
    have large := (div_le_iff₀ ep).mp size
    have sm : 4*(r k m:ℝ)≤ε*r k N := by
      nlinarith only [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (r k m)),mul_le_mul_of_nonneg_left pack ep.le]
    have bound := finite (k:=k) (by omega) lm
    have mr : (0:ℝ)<m := by exact_mod_cast mp
    have mul : (m:ℝ)*loss k N≤m*(ε*r k N) := by
      nlinarith only [bound,gs,mul_le_mul_of_nonneg_left sm mr.le]
    exact (mul_le_mul_iff_right₀ mr).mp mul

private theorem ratio_iff (f g : ℕ→ℝ) {c : ℝ} (cp : 0<c)
    (pos : ∀n, 0<n → 0<f n) (upper : ∀n, g n≤c*f n) :
    Tendsto (fun n => g n/(c*f n)) atTop (𝓝 1) ↔
      ∀ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, c*f n-g n≤ε*f n := by
  have distance_eq (n : ℕ) (hn : 0<n) : dist (g n/(c*f n)) 1 = (c*f n-g n)/(c*f n) := by
    have d := mul_pos cp (pos n hn)
    rw [Real.dist_eq,div_sub_one d.ne',abs_div,abs_of_nonpos (sub_nonpos.mpr (upper n)),abs_of_pos d]
    ring
  constructor
  · intro h ε he
    filter_upwards [Metric.tendsto_nhds.mp h (ε/c) (div_pos he cp),eventually_gt_atTop 0] with n h hn
    rw [distance_eq n hn,div_lt_iff₀ (mul_pos cp (pos n hn))] at h
    simpa only [←mul_assoc,div_mul_cancel₀ _ cp.ne'] using h.le
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h (ε*c/2) (by positivity),eventually_gt_atTop 0] with n low hn
    rw [distance_eq n hn,div_lt_iff₀ (mul_pos cp (pos n hn))]
    exact low.trans_lt (by nlinarith only [mul_pos (mul_pos he cp) (pos n hn)])

/-- The ratio for the scalar summatory function is sufficient, on its own,
to recover the unrestricted pointwise doubling ratio. -/
theorem doubling_iff_mass {k : ℕ} (hk : 3≤k) :
    Tendsto (fun n : ℕ => (r k (2*n):ℝ)/(2*r k n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => mass k (2*n)/(4*mass k n)) atTop (𝓝 1) := by
  have rp (n : ℕ) (hn : 0<n) : (0:ℝ)<r k n := by exact_mod_cast Periodic.r_pos (k:=k) (by omega) hn
  have z (n : ℕ) := loss_pos (k:=k) (by omega) n
  have upper (n : ℕ) : (r k (2*n):ℝ)≤2*r k n := sub_nonneg.mp (z n)
  have mp (n : ℕ) (hn : 0<n) : 0<mass k n := by
    have lt := mul_pos (by exact_mod_cast hn : (0:ℝ)<n) (rp n hn)
    linarith only [lt,mass_lower (k:=k) (by omega) n]
  have sm (n : ℕ) : mass k (2*n)≤4*mass k n := by
    have p : 0≤total k n := sum_nonneg (fun i _ => z (i+1))
    linarith only [p,(pair k n).1]
  exact (ratio_iff _ _ (by norm_num : (0:ℝ)<2) rp upper).trans ((flat_iff hk).trans
    (ratio_iff _ _ (by norm_num : (0:ℝ)<4) mp sm).symm)

/-- Pointwise validity of the periodic estimator follows from the integrated
doubling criterion, and conversely forces that criterion. -/
theorem periodic_iff_mass {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*Periodic.rho k n)) ↔
    Tendsto (fun n : ℕ => mass k (2*n)/(4*mass k n)) atTop (𝓝 1) :=
  (Periodic.canonical_iff_doubling hk).trans (doubling_iff_mass hk)

end Erdos142Summatory
