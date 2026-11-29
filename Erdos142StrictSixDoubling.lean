import Erdos142LongDoubling
import Erdos142SubThreshold
import Mathlib.NumberTheory.Real.GoldenRatio

/-! # A uniform margin above the golden ratio

An almost sharp doubling at scale 3n bounds the error at scale n.
The resulting upper bound over a long triadic chain is incompatible
with the finite progression-free pilot provided by the sphere construction.
-/

noncomputable section
namespace Erdos142StrictSixDoubling
open Erdos142General Filter

private def c : ℝ := (1+Real.sqrt 5)/2

private theorem facts : 0<c ∧ 1≤c ∧ c<13/8 ∧ c*(c-1)=1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have nn := Real.sqrt_nonneg 5
  dsimp [c]
  constructor
  · positivity
  constructor
  · nlinarith
  constructor <;> nlinarith

private def loss (k N : ℕ) : ℝ := r k (2*N)-c*r k N

private theorem nonneg {k : ℕ} (hk : 6≤k) (N : ℕ) : 0≤loss k N :=
  sub_nonneg.mpr (Erdos142LongDoubling.golden hk N)

private theorem triad {k : ℕ} (hk : 6≤k) (N : ℕ) :
    (r k (3*N):ℝ) ≤ (c+1)*r k N+loss k N ∧ loss k N ≤ 4*loss k (3*N) := by
  have split : (r k (3*N):ℝ) ≤ r k N+r k (2*N) := by
    exact_mod_cast (show r k (3*N)≤_ from by
      simpa only [show N+2*N=3*N by omega] using r_add_le k N (2*N) (by omega))
  have join : (r k (3*N):ℝ)+r k (2*N)≤r k (2*(3*N)) := by
    have h := Erdos142LongDoubling.six_step hk (3*N)
    rw [show 3*N-3*N/3=2*N by omega] at h
    exact_mod_cast h
  constructor
  · unfold loss
    linarith
  · have d := nonneg hk N
    have cf := facts.2.2.2
    have cb := facts.2.2.1
    have multi := mul_le_mul_of_nonneg_left split (sub_nonneg.mpr facts.2.1)
    have drift : (2-c)*loss k N ≤ loss k (3*N) := by
      unfold loss
      have eq : (2-c)*c=c-1 := by nlinarith only [cf]
      rw [mul_sub,←mul_assoc,eq]
      nlinarith only [multi,join]
    nlinarith only [drift,mul_nonneg (show 0≤7/4-c by linarith) d]

private theorem chain {k : ℕ} (hk : 6≤k) (j : ℕ) :
    ∃ K : ℝ, 0≤K ∧ ∀n : ℕ,
      (r k (3^j*n):ℝ) ≤ (c+1)^j*r k n+K*loss k (3^j*n) := by
  induction j with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ j ih =>
    obtain ⟨K,Kp,hK⟩ := ih
    let L := (c+1)*K+1
    have Lp : 0≤L := by dsimp [L]; have := facts.1; positivity
    refine ⟨4*L,by positivity,?_⟩
    intro n
    rw [pow_succ' (3:ℕ),Nat.mul_assoc,pow_succ' (c+1)]
    have t := triad hk (3^j*n)
    have h := mul_le_mul_of_nonneg_left (hK n) (by have := facts.1; positivity : 0≤c+1)
    have z := mul_le_mul_of_nonneg_left t.2 Lp
    dsimp [L] at z ⊢
    nlinarith only [t.1,h,z]

private theorem amplify {k : ℕ} (hk : 6≤k) :
    ∃ j Q : ℕ, (c+1)^j < (Q:ℝ) ∧ ∀ n : ℕ, Q*r k n ≤ r k (3^j*n) := by
  obtain ⟨t,m,tp,mp,fit,ab⟩ := Erdos142SubThreshold.pilot_exists (d:=2) (by decide)
  norm_num only at fit ab
  have pilot : ∀n : ℕ, 9^t*r k n≤r k (11^t*n) := by
    intro n
    have count : 9^t≤rothNumberNat m := by
      have e : 9^t=3^(2*t) := by rw [pow_mul]; norm_num
      omega
    exact (Nat.mul_le_mul_right _ count).trans ((Erdos142SubThreshold.pilot_lift (by omega) mp n).trans
      (r_mono k (Nat.mul_le_mul_right n fit)))
  have rep (s n : ℕ) : (9^s)^t*r k n≤r k ((11^s)^t*n) := by
    induction s with
    | zero => simp
    | succ s ih =>
      simp only [pow_succ',Nat.mul_pow,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (pilot _)
  refine ⟨11*t,(9^5)^t,?_,?_⟩
  · have small : (c+1)^11 < ((9^5:ℕ):ℝ) := by
      have cp : 0≤c+1 := by have := facts.1; positivity
      have hi : c+1≤21/8 := by linarith [facts.2.2.1]
      exact (pow_le_pow_left₀ cp hi 11).trans_lt (by norm_num)
    rw [pow_mul]
    push_cast
    exact pow_lt_pow_left₀ small (by have := facts.1; positivity) tp.ne'
  · intro n
    have fit' : (11^5)^t≤3^(11*t) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (rep 5 n).trans (r_mono k (Nat.mul_le_mul_right n fit'))

/-- Fixed k has a strictly positive uniform relative gain above the
golden ratio at every sufficiently large integer length. -/
theorem eventually_above_golden {k : ℕ} (hk : 6≤k) :
    ∃ z : ℝ, (1+Real.sqrt 5)/2<z ∧ ∀ᶠ N : ℕ in atTop, z*r k N≤r k (2*N) := by
  obtain ⟨j,Q,more,pack⟩ := amplify hk
  obtain ⟨K,Kp,top⟩ := chain hk j
  have cp := facts.1
  have qp : 0<(Q:ℝ) := lt_trans (by positivity) more
  let e := (1-(c+1)^j/Q)/(K+1)
  have ep : 0<e := div_pos (sub_pos.mpr ((div_lt_one qp).mpr more)) (by positivity)
  have lift (n : ℕ) : (c+e)*r k (3^j*n) ≤ r k (2*(3^j*n)) := by
    have hq : (Q:ℝ)*r k n≤r k (3^j*n) := by exact_mod_cast pack n
    have hn : (r k n:ℝ)≤(r k (3^j*n):ℝ)/Q := (le_div_iff₀ qp).mpr (by linarith)
    have up := mul_le_mul_of_nonneg_left hn (by positivity : 0≤(c+1)^j)
    have non := nonneg hk (3^j*n)
    have h : (1-(c+1)^j/Q)*(r k (3^j*n):ℝ) ≤ (K+1)*loss k (3^j*n) := by
      simp only [div_eq_mul_inv] at up ⊢
      nlinarith only [top n,up,non]
    have le : e*(r k (3^j*n):ℝ)≤loss k (3^j*n) := by
      dsimp [e]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold loss at le
    linarith
  let L := 3^j
  have lp : 0<L := pow_pos (by decide) _
  let z := c+e/2
  have zp : 0<z := by dsimp [z]; positivity
  refine ⟨z,by change c<z; dsimp [z]; linarith,?_⟩
  obtain ⟨H,far⟩ := exists_nat_gt (2*((c+e)*(r k L:ℝ))/e)
  filter_upwards [(r_tendsto k (by omega)).eventually (eventually_ge_atTop H)] with N hN
  have far' : 2*((c+e)*(r k L:ℝ)) ≤ (r k N:ℝ)*e :=
    le_of_lt ((div_lt_iff₀ ep).mp (far.trans_le (by exact_mod_cast hN)))
  have a := r_add_le k (L*(N/L)) (N%L) (by omega)
  rw [Nat.div_add_mod] at a
  have s : (r k N:ℝ)≤r k (L*(N/L))+r k L := by
    exact_mod_cast a.trans (Nat.add_le_add_left (r_mono k (Nat.mod_lt N lp).le) _)
  have zfit : 2*(L*(N/L))≤2*N := Nat.mul_le_mul_left 2 (Nat.mul_div_le N L)
  have castfit : (r k (2*(L*(N/L))):ℝ)≤r k (2*N) := by exact_mod_cast r_mono k zfit
  have b := (lift (N/L)).trans castfit
  change (c+e)*r k (L*(N/L))≤r k (2*N) at b
  have w := mul_le_mul_of_nonneg_left s (show 0≤c+e by positivity)
  dsimp [z]
  nlinarith only [far',b,w]

private theorem strict_at {k : ℕ} (hk : 6≤k) (N : ℕ) :
    ∃ z : ℝ, c<z ∧ z*r k N≤r k (2*N) := by
  by_cases empty : r k N=0
  · exact ⟨c+1,by linarith,by simp [empty]⟩
  have pos : 0<(r k N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
  let z : ℝ := (r k (2*N):ℝ)/r k N
  have le : c≤z := (le_div_iff₀ pos).mpr (Erdos142LongDoubling.golden hk N)
  have ne : c≠z := by
    have h := Real.goldenRatio_irrational.ne_rational (r k (2*N):ℤ) (r k N:ℤ)
    simpa only [Int.cast_natCast,Real.goldenRatio,c,z] using h
  exact ⟨z,lt_of_le_of_ne le ne,(div_mul_cancel₀ _ pos.ne').le⟩

/-- The same constant works simultaneously for every interval and every
progression length at least six. -/
theorem uniform : ∃ z : ℝ, (1+Real.sqrt 5)/2<z ∧ ∀ k≥6, ∀ N : ℕ,
    z*r k N≤r k (2*N) := by
  obtain ⟨t,ct,ev⟩ := eventually_above_golden (le_refl 6)
  obtain ⟨L,hl⟩ := eventually_atTop.mp ev
  have initial (l : ℕ) : ∃z : ℝ, c<z ∧ ∀n<l, z*r 6 n≤r 6 (2*n) := by
    induction l with
    | zero => exact ⟨c+1,by linarith,by simp⟩
    | succ l ih =>
      obtain ⟨v,cv,old⟩ := ih
      obtain ⟨w,cw,new⟩ := strict_at (le_refl 6) l
      refine ⟨min v w,lt_min cv cw,?_⟩
      intro n hn
      rcases Nat.lt_or_ge n l with h|h
      · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (old n h)
      · obtain rfl : n=l := by omega
        exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans new
  obtain ⟨v,cv,lo⟩ := initial L
  have fiveThird : c<5/3 := by linarith [facts.2.2.1]
  refine ⟨min (min v t) (5/3),lt_min (lt_min cv ct) fiveThird,?_⟩
  intro k hk N
  by_cases small : k=6
  · subst k
    have first : min v t*r 6 N≤r 6 (2*N) := by
      rcases Nat.lt_or_ge N L with n|n
      · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (lo N n)
      · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans (hl N n)
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans first
  · have g := Erdos142PrimeDilation.smaller_dilation (p:=7) (by decide) (show 7≤k by omega) 2 N
    norm_num at g
    have real : 5*(r k N:ℝ)≤3*r k (2*N) := by exact_mod_cast (show 5*r k N≤3*r k (2*N) by omega)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans (by linarith)

end Erdos142StrictSixDoubling
