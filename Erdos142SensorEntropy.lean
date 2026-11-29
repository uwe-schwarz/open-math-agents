import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-! A common one-coordinate collision among independent uniform sensors
requires an entropy deficit. Coordinates under the restricted law may be
arbitrarily dependent. -/
noncomputable section
namespace Erdos142SensorEntropy
open Finset Real
open scoped Classical

/-- A law on bin vectors dominated by `exp D` times independent uniform
bins, with identical one-coordinate marginals. -/
structure Law (d b : ℕ) (D : ℝ) where
  joint : (Fin d → Fin b) → ℝ
  marginal : Fin b → ℝ
  nonneg : ∀ w, 0 ≤ joint w
  total : ∑ w, joint w = 1
  flat : ∀ w, joint w ≤ exp D / (b:ℝ)^d
  mnonneg : ∀ j, 0 ≤ marginal j
  mtotal : ∑ j, marginal j = 1
  project : ∀ i : Fin d, ∀ T : Finset (Fin b),
    ∑ w, joint w * (if w i ∈ T then 1 else 0) = ∑ j∈T, marginal j

variable {d b : ℕ} {D : ℝ}

/-- Push a finite nonnegative weight through a map. -/
def push {Ω ι : Type*} [Fintype Ω] (μ : Ω→ℝ) (f : Ω→ι) (j : ι) : ℝ :=
  ∑x,if f x=j then μ x else 0

theorem push_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω→ℝ) (f : Ω→ι) (v : ι→ℝ) :
    ∑j,push μ f j*v j = ∑x,μ x*v (f x) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

/-- Form the joint bin law by pushing forward an arbitrary sample. The
domination hypothesis is the upper bound on the measure of each word cell. -/
def of_rows {Ω : Type*} [Fintype Ω] (dp : 0<d) (μ : Ω→ℝ)
    (nonneg : ∀x,0≤μ x) (total : ∑x,μ x=1) (coord : Fin d→Ω→Fin b) (p : Fin b→ℝ)
    (rows : ∀i,push μ (coord i)=p)
    (bound : ∀w,push μ (fun x i=>coord i x) w≤exp D/(b:ℝ)^d) : Law d b D where
  joint := push μ (fun x i=>coord i x)
  marginal := p
  nonneg w := sum_nonneg (fun x _ => by split <;> simp [nonneg])
  total := by simpa [total] using push_sum μ (fun x i=>coord i x) (fun _ => 1)
  flat := bound
  mnonneg j := by
    rw [←rows ⟨0,dp⟩]
    exact sum_nonneg (fun x _ => by split <;> simp [nonneg])
  mtotal := by
    rw [←rows ⟨0,dp⟩]
    simpa [total] using push_sum μ (coord ⟨0,dp⟩) (fun _=>1)
  project i T := by
    rw [push_sum,←rows i]
    have m := push_sum μ (coord i) (fun j => if j∈T then 1 else 0)
    simpa [mul_ite] using m.symm

/-- Equal one-coordinate distributions and a witness covering each input pair
force an elevated collision probability. The permitted bin offsets can be any
bounded family of permutations. -/
theorem cover_collision {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω→ℝ) (nonneg : ∀ x,0≤μ x) (total : ∑x,μ x=1)
    (coord : Fin d→Ω→Fin b) (p : Fin b→ℝ)
    (rows : ∀i,push μ (coord i)=p) (offset : E→Equiv.Perm (Fin b))
    (cover : ∀ x y : Ω, ∃i : Fin d, ∃a : E, coord i y = offset a (coord i x)) :
    1 ≤ (d:ℝ)*Fintype.card E*∑j,p j^2 := by
  let test (i : Fin d) (a : E) (x y : Ω) : ℝ :=
    if coord i y=offset a (coord i x) then 1 else 0
  have covered (x y : Ω) : 1 ≤ ∑r : Fin d × E, test r.1 r.2 x y := by
    obtain ⟨i,a,hi⟩ := cover x y
    exact (show (1:ℝ)=test i a x y by simp [test,hi]).trans_le
      (single_le_sum (s:=univ) (f:=fun r : Fin d × E =>test r.1 r.2 x y)
        (fun _ _=>by dsimp [test];split <;> norm_num) (mem_univ (i,a)))
  have each (i : Fin d) (a : E) : ∑x,μ x*(∑y,μ y*test i a x y) ≤ ∑j,p j^2 := by
    have inner (x : Ω) : ∑y,μ y*test i a x y=p (offset a (coord i x)) := by
      rw [←rows i]
      simp [push,test,mul_ite]
      apply sum_congr rfl
      intro y _
      split_ifs <;> rfl
    simp_rw [inner]
    rw [←push_sum μ (coord i) (fun j=>p (offset a j)),rows]
    have est := sum_le_sum (s:=univ) (fun j _ =>
      show 2*(p j*p (offset a j))≤p j^2+p (offset a j)^2 by nlinarith [sq_nonneg (p j-p (offset a j))])
    rw [sum_add_distrib,←mul_sum] at est
    have eq := Equiv.sum_comp (offset a) (fun j => p j^2)
    rw [eq] at est
    linarith
  have combine (x y : Ω) := mul_le_mul_of_nonneg_left (covered x y) (nonneg y)
  have out (x : Ω) := sum_le_sum (s:=univ) (fun y _=>combine x y)
  simp only [mul_one,total,mul_sum] at out
  have global := sum_le_sum (s:=univ) (fun x _=>mul_le_mul_of_nonneg_left (out x) (nonneg x))
  simp only [mul_one,total,mul_sum] at global
  calc
    1 ≤ ∑x,∑y,∑r : Fin d × E,μ x*(μ y*test r.1 r.2 x y) := global
    _ = ∑r : Fin d × E, ∑x,μ x*(∑y,μ y*test r.1 r.2 x y) := by
      simp only [mul_sum]
      calc
        _ = ∑x,∑r : Fin d × E,∑y,μ x*(μ y*test r.1 r.2 x y) := by
          apply sum_congr rfl
          intro x _
          rw [sum_comm]
        _ = _ := sum_comm
    _ ≤ ∑_r : Fin d × E,∑j,p j^2 := sum_le_sum (fun _ _=>each _ _)
    _ = _ := by simp

/-- The entropy expense of a set of unusually heavy marginal atoms. -/
theorem heavy_bins (P : Law d b D) (bp : 0<b) (T : Finset (Fin b)) {z : ℝ} (zp : 0<z)
    (heavy : ∀ j∈T, z≤P.marginal j) :
    (d:ℝ)*(∑j∈T,P.marginal j)*(log ((b:ℝ)*z) - 1) ≤ D := by
  let t := (b:ℝ)*z
  let v (j : Fin b) : ℝ := 1+t*(if j∈T then 1 else 0)
  let weight (w : Fin d → Fin b) := ∑i,log (1+t)*(if w i∈T then 1 else 0)
  let μ := ∑j∈T,P.marginal j
  have bpos : (0:ℝ)<b := by exact_mod_cast bp
  have tp : 0<t := mul_pos bpos zp
  have μ0 : 0≤μ := sum_nonneg (fun j _ => P.mnonneg j)
  have mass : (T.card:ℝ)*z ≤ μ := by
    simpa [μ] using (sum_le_sum heavy : (∑_j∈T,z) ≤ _)
  have mean : ∑w,P.joint w*weight w=(d:ℝ)*μ*log (1+t) := by
    simp only [weight,mul_sum]
    rw [sum_comm]
    have row (i : Fin d) :
        ∑w,P.joint w*(log (1+t)*(if w i∈T then 1 else 0)) = μ*log (1+t) := by
      dsimp only [μ]
      rw [←P.project i T,sum_mul]
      apply sum_congr rfl
      intro w _
      ring
    simp_rw [row]
    simp [mul_assoc]
  have jensen : exp ((d:ℝ)*μ*log (1+t)) ≤ ∑w,P.joint w*exp (weight w) := by
    rw [←mean]
    exact convexOn_exp.map_sum_le (fun w _ => P.nonneg w) P.total
      (fun w _ => Set.mem_univ (weight w))
  have ew (w : Fin d → Fin b) : exp (weight w)=∏i,v (w i) := by
    dsimp only [weight]
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro i _
    by_cases mem : w i∈T <;> simp [v,mem,Real.exp_log (by linarith : 0<1+t)]
  have sv : ∑j,v j=(b:ℝ)+t*T.card := by
    simp [v,sum_add_distrib,mul_comm]
  have mgf : ∑w,P.joint w*exp (weight w) ≤ exp D*((1+μ)^d) := by
    calc
      _ ≤ ∑w,(exp D/(b:ℝ)^d)*exp (weight w) := sum_le_sum (fun w _ =>
        mul_le_mul_of_nonneg_right (P.flat w) (exp_pos _).le)
      _ = exp D * (((b:ℝ)+t*T.card)/b)^d := by
        simp_rw [ew]
        rw [←mul_sum,←Fintype.sum_pow,sv,div_pow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        apply pow_le_pow_left₀ (by positivity)
        apply (div_le_iff₀ bpos).mpr
        dsimp [t]
        nlinarith [mul_le_mul_of_nonneg_left mass bpos.le]
  have A : (d:ℝ)*μ*log (1+t)≤D+d*μ := by
    apply Real.exp_le_exp.mp
    apply (jensen.trans mgf).trans
    rw [exp_add,show (d:ℝ)*μ=d • μ by simp,Real.exp_nsmul]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp μ]) _
  have lt := Real.log_le_log tp (by linarith : t≤1+t)
  change (d:ℝ)*μ*(log t-1)≤D
  nlinarith [mul_le_mul_of_nonneg_left lt (show 0≤(d:ℝ)*μ by positivity)]

/-- A large collision probability forces substantial mass in high or medium
probability bins. -/
theorem collision_split {ι : Type*} [Fintype ι] (p : ι→ℝ) (hp : ∀ i,0≤p i)
    (one : ∑i,p i=1) {l u : ℝ} (lp : 0<l) (up : 0<u)
    (collision : 4*l≤∑i,(p i)^2) :
    Real.sqrt l ≤ ∑i∈univ.filter (fun i => u≤p i),p i ∨
      l/u ≤ ∑i∈univ.filter (fun i => l≤p i),p i := by
  let heavy := univ.filter (fun i => u≤p i)
  let medium := univ.filter (fun i => l≤p i)
  let H := ∑i∈heavy,p i
  let M := ∑i∈medium,p i
  change Real.sqrt l ≤ H ∨ l/u ≤ M
  have point (i : ι) : (p i)^2 ≤ l*p i+
      (if i∈medium then u*p i else 0)+(if i∈heavy then (p i)^2 else 0) := by
    by_cases hi : u≤p i
    · simp only [heavy,mem_filter,mem_univ,true_and,ite_eq_left hi]
      split_ifs <;> nlinarith [mul_nonneg lp.le (hp i),mul_nonneg up.le (hp i)]
    · by_cases mi : l≤p i
      · simp [medium,heavy,hi,mi]
        nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hi) (hp i),
          mul_nonneg lp.le (hp i)]
      · simp [medium,heavy,hi,mi]
        nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge mi) (hp i)]
  have all := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,←sum_filter,←mul_sum,one,mul_one] at all
  simp only [filter_mem_eq_inter,univ_inter] at all
  have sq : ∑i∈heavy,(p i)^2 ≤ H^2 := sum_sq_le_sq_sum_of_nonneg (fun i _ => hp i)
  have H0 : 0≤H := sum_nonneg (fun i _ => hp i)
  change _ ≤ l+u*M+(∑i∈heavy,(p i)^2) at all
  by_contra! no
  have x := Real.sq_sqrt lp.le
  have y := mul_self_lt_mul_self H0 no.1
  have z := (lt_div_iff₀ up).mp no.2
  nlinarith

/-- Parameterized collision bound, with no independence assumption on the
conditioned restricted coordinates. -/
theorem collision_cost (P : Law d b D) (bp : 0<b) {l u : ℝ} (lp : 0<l) (up : 0<u)
    (low : 1≤log ((b:ℝ)*l)) (high : 1≤log ((b:ℝ)*u))
    (collision : 4*l≤∑i,P.marginal i^2) :
    min ((d:ℝ)*Real.sqrt l*(log ((b:ℝ)*u)-1))
      ((d:ℝ)*(l/u)*(log ((b:ℝ)*l)-1)) ≤ D := by
  obtain hit|hit := collision_split P.marginal P.mnonneg P.mtotal lp up collision
  · apply min_le_of_left_le
    apply le_trans _ (heavy_bins P bp (univ.filter (fun i => u≤P.marginal i)) up (fun i hi => (mem_filter.mp hi).2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hit (Nat.cast_nonneg d)) (sub_nonneg.mpr high)
  · apply min_le_of_right_le
    apply le_trans _ (heavy_bins P bp (univ.filter (fun i => l≤P.marginal i)) lp (fun i hi => (mem_filter.mp hi).2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hit (Nat.cast_nonneg d)) (sub_nonneg.mpr low)

/-- With reciprocal collision at most `n^4` and at least a constant times
`n^4` bins, the loss per coordinate is at least `log n / (4*n²)`. -/
theorem fourth_root_cost (P : Law d b D) {n : ℝ} (hn : 1≤n)
    (bins : 4*exp 2*n^4 ≤ (b:ℝ)) (collision : 1/n^4 ≤ ∑i,P.marginal i^2) :
    (d:ℝ)*log n/(4*n^2) ≤ D := by
  have np : 0<n := by linarith
  have n2 : 0<n^2 := by positivity
  have n3 : 0<n^3 := by positivity
  have n4 : 0<n^4 := by positivity
  have bp : 0<b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) bins)
  let l := 1/(4*n^4)
  let u := 1/n^3
  have lp : 0<l := by dsimp [l]; positivity
  have up : 0<u := by dsimp [u]; positivity
  have bl : exp 2≤(b:ℝ)*l := by
    dsimp [l]
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith
  have bu : exp 2*n≤(b:ℝ)*u := by
    dsimp [u]
    rw [←mul_div_assoc,mul_one,le_div_iff₀ n3]
    nlinarith only [bins, mul_pos (exp_pos 2) n4]
  have logl : 2≤log ((b:ℝ)*l) := by simpa using Real.log_le_log (exp_pos 2) bl
  have logu : 2+log n≤log ((b:ℝ)*u) := by
    simpa [Real.log_mul (exp_pos 2).ne' np.ne'] using
      Real.log_le_log (mul_pos (exp_pos 2) np) bu
  have log0 := Real.log_nonneg hn
  have four : 4*l=1/n^4 := by dsimp [l]; ring
  have cost := collision_cost P bp lp up (by linarith) (by linarith)
    (four.trans_le collision)
  have eq : Real.sqrt l = 1/(2*n^2) := by
    apply (Real.sqrt_eq_iff_eq_sq lp.le (by positivity)).mpr
    dsimp [l]
    ring
  have ratio : l/u=1/(4*n) := by dsimp [l,u]; field_simp
  rw [eq,ratio] at cost
  have ds : 0≤(d:ℝ) := Nat.cast_nonneg _
  have nz4 : 0<4*n^2 := by positivity
  refine (le_min ?_ ?_).trans cost
  · apply (div_le_iff₀ nz4).mpr
    rw [show (d:ℝ)*(1/(2*n^2))*(log ((b:ℝ)*u)-1)*(4*n^2)=2*d*(log ((b:ℝ)*u)-1) by
      field_simp; ring]
    nlinarith [mul_nonneg ds log0,mul_le_mul_of_nonneg_left logu ds]
  · apply (div_le_iff₀ nz4).mpr
    rw [show (d:ℝ)*(1/(4*n))*(log ((b:ℝ)*l)-1)*(4*n^2)=d*n*(log ((b:ℝ)*l)-1) by
      field_simp]
    have one := mul_le_mul_of_nonneg_left (show 1≤log ((b:ℝ)*l)-1 by linarith)
      (mul_nonneg ds np.le)
    have logn := mul_le_mul_of_nonneg_left (show log n≤n by linarith [Real.log_le_sub_one_of_pos np]) ds
    linarith

/-- The complete finite bound for a guarded difference certificate. There
may be more covering rows than jointly controlled rows: `pick` selects the
latter, so one cyclotomic dependence can be dropped. -/
theorem guarded_difference_cost {Ω E : Type*} [Fintype Ω] [Fintype E] {h : ℕ}
    (dp : 0<d) (μ : Ω→ℝ) (nonneg : ∀x,0≤μ x) (total : ∑x,μ x=1)
    (coord : Fin h→Ω→Fin b) (p : Fin b→ℝ) (rows : ∀i,push μ (coord i)=p)
    (offset : E→Equiv.Perm (Fin b))
    (cover : ∀ x y : Ω, ∃i : Fin h, ∃a : E, coord i y=offset a (coord i x))
    (pick : Fin d→Fin h)
    (words : ∀w,push μ (fun x i=>coord (pick i) x) w ≤ exp D/(b:ℝ)^d)
    {n : ℝ} (hn : 1≤n) (size : (h:ℝ)*Fintype.card E≤n^4)
    (bins : 4*exp 2*n^4 ≤ (b:ℝ)) : (d:ℝ)*log n/(4*n^2) ≤ D := by
  let P := of_rows dp μ nonneg total (fun i=>coord (pick i)) p (fun i=>rows _) words
  apply fourth_root_cost P hn bins
  have hit := cover_collision μ nonneg total coord p rows offset cover
  have pos : 0<n^4 := by positivity
  apply (div_le_iff₀ pos).mpr
  change 1≤(∑j,p j^2)*n^4
  nlinarith only [hit,mul_le_mul_of_nonneg_right size
    (sum_nonneg (s:=univ) (fun j _=>sq_nonneg (p j)))]

end Erdos142SensorEntropy
