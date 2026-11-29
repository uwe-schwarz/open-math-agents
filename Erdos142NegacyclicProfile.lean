import Erdos142DyadicOrbit
import Erdos142OrbitProfile
import Erdos142LogDensity
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! At every length, the shorter-word estimate of the logarithmic density
deficit selects the half-order and the modulus of a negacyclic model. -/
noncomputable section
namespace Erdos142NegacyclicProfile
open Finset Filter Real Erdos142General Erdos142General.Periodic Erdos142General.Folds Erdos142LogDensity
open scoped Topology Asymptotics

def parameter (k N : ℕ) := Nat.nthRoot 12 ⌊estimate k N⌋₊
def halfOrder (k N : ℕ) := (parameter k N)^15
def radix (k N : ℕ) := Nat.nthRoot (halfOrder k N) (N-1)
def modulus (k N : ℕ) := (radix k N)^(halfOrder k N)+1

private theorem actual_eq {k N : ℕ} (hk : 2≤k) (hn : 0<N) :
    actual k N=log (N:ℝ)-log (r k N:ℝ) := by
  have rr : (0:ℝ)<r k N := by exact_mod_cast r_pos hk hn
  simp only [actual,density,log_div rr.ne' (by exact_mod_cast hn.ne' : (N:ℝ)≠0)]
  ring

theorem actual_top {k : ℕ} (hk : 3≤k) : Tendsto (actual k) atTop atTop := by
  apply tendsto_atTop.2
  intro y
  filter_upwards [eventually_gt_atTop 0,(density_tendsto_zero hk).eventually_lt_const (exp_pos (-y))]
    with N n h
  have r0 : 0 < density k N := div_pos (by exact_mod_cast r_pos (k:=k) (by omega) n)
    (by exact_mod_cast n)
  have e := log_lt_log r0 h
  rw [log_exp] at e
  dsimp only [actual]
  linarith

theorem parameter_top {k : ℕ} (hk : 3≤k) : Tendsto (parameter k) atTop atTop := by
  have top := (log_equivalent hk).symm.tendsto_atTop (actual_top hk)
  apply tendsto_atTop.2
  intro b
  filter_upwards [top.eventually_ge_atTop ((b^12:ℕ):ℝ)] with N h
  exact (Nat.le_nthRoot_iff (by decide : 12≠0)).mpr (Nat.le_floor h)

theorem profile_band {k : ℕ} (hk : 3≤k) :
    ∀ᶠ N : ℕ in atTop, (parameter k N:ℝ)^12 ≤ 2*actual k N ∧
      actual k N ≤ 8192*(parameter k N:ℝ)^12 := by
  have leq := (Asymptotics.isEquivalent_iff_tendsto_one
    ((actual_top hk).eventually_gt_atTop 0 |>.mono (fun _ h => h.ne'))).mp (log_equivalent hk)
  filter_upwards [(actual_top hk).eventually_gt_atTop 0,
    leq.eventually_lt_const (by norm_num : (1:ℝ)<2),
    leq.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    (parameter_top hk).eventually_ge_atTop 1] with N hp h₂ h₁ ht
  change estimate k N / actual k N < 2 at h₂
  change 1/2 < estimate k N / actual k N at h₁
  have v := (div_lt_iff₀ hp).mp h₂
  have u := (lt_div_iff₀ hp).mp h₁
  let t := parameter k N
  have lb : t^12≤⌊estimate k N⌋₊ := Nat.pow_nthRoot_le (Or.inl (by decide))
  have ub : ⌊estimate k N⌋₊<(t+1)^12 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have floor := Nat.floor_le (show 0≤estimate k N by linarith)
  have ceil := Nat.lt_floor_add_one (estimate k N)
  have upper : ((⌊estimate k N⌋₊:ℕ):ℝ)+1≤(2*(t:ℝ))^12 := by
    exact_mod_cast (show ⌊estimate k N⌋₊+1≤(2*t)^12 from ub.trans_le
      (Nat.pow_le_pow_left (by dsimp only [t];omega) _))
  refine ⟨(show (t:ℝ)^12≤⌊estimate k N⌋₊ by exact_mod_cast lb).trans (floor.trans v.le),?_⟩
  change _ ≤ 8192*(t:ℝ)^12
  nlinarith only [ceil,upper,u]

private theorem size_room {k : ℕ} (hk : 3≤k) :
    ∀ᶠ N : ℕ in atTop, (parameter k N)^16 ≤ radix k N := by
  filter_upwards [profile_band hk,(parameter_top hk).eventually_ge_atTop 2048,
    eventually_ge_atTop 2] with N band high hn
  let t := parameter k N
  have hi : (2048:ℕ)≤t := high
  have tp : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  have np : 0<N := by omega
  have actLE : actual k N ≤ Erdos142OrbitProfile.loss k N := by
    rw [actual_eq (by omega) np,Erdos142OrbitProfile.loss]
    have rr : (0:ℝ)<r k (N/2) := by exact_mod_cast r_pos (k:=k) (by omega) (by omega : 0<N/2)
    linarith only [log_le_log rr (by exact_mod_cast r_mono k (Nat.div_le_self N 2) :
      (r k (N/2):ℝ)≤r k N)]
  have ul := actLE.trans (Erdos142OrbitProfile.loss_upper hk hn)
  have lo : (t:ℝ)^12≤2*actual k N := band.1
  have ln := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have powbig : (16:ℝ)≤(t:ℝ)^12 := by
    have h := Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤12)
    simp only [pow_one] at h
    exact_mod_cast (show 16≤t^12 by omega)
  have fit : (t:ℝ)^12≤16*sqrt (log (N:ℝ)) := by linarith
  have sq := pow_le_pow_left₀ (by positivity : 0≤(t:ℝ)^12) fit 2
  have eq := sq_sqrt (log_nonneg (by exact_mod_cast (by omega : 1≤N) : (1:ℝ)≤N))
  have budget : (t:ℝ)^24≤256*log (N:ℝ) := by nlinarith only [sq,eq]
  have big : (8192:ℝ)≤(t:ℝ)^8 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2048) (show (2048:ℝ)≤t by exact_mod_cast hi) 8
    norm_num at this
    linarith
  have cost := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos tp) (show 0≤16*(t:ℝ)^15 by positivity)
  have le := mul_le_mul_of_nonneg_right big (by positivity : 0≤(t:ℝ)^16)
  have hlog : (t:ℝ)^15*(16*log (t:ℝ))<log (N:ℝ) := by
    nlinarith only [le,budget,cost,pow_pos tp 16]
  have pow : ((t^16)^(t^15):ℕ)<N := by
    exact_mod_cast (log_lt_log_iff (show 0<((t:ℝ)^16)^(t^15) by positivity)
      (show (0:ℝ)<N by exact_mod_cast np)).mp (by
        rw [log_pow,log_pow]; push_cast; exact_mod_cast hlog)
  change t^16≤Nat.nthRoot (t^15) (N-1)
  exact (Nat.le_nthRoot_iff (pow_ne_zero 15 (by omega : t≠0))).mpr (by omega)

/-- A rounded power sits just below N; the relative error is at most 1/t
once its radix is at least t times its exponent. -/
private theorem rounding {N t b m : ℕ} (nt : 0<N) (tp : 0<t) (mp : 0 < m)
    (eq : b=Nat.nthRoot m (N-1)) (scale : t*m≤b) :
    b^m+1≤N ∧ t*(N-(b^m+1))≤N := by
  have lower : b^m≤N-1 := eq ▸ Nat.pow_nthRoot_le (Or.inl mp.ne')
  have upper : N-1<(b+1)^m := eq ▸ Nat.lt_pow_nthRoot_add_one mp.ne' _
  have top : N≤(b+1)^m := by omega
  have precision (n : ℕ) : (b+1)^(n+1)≤b^n*(b+1)+n*(b+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := Nat.mul_le_mul_right (b+1) ih
      have f := Nat.mul_le_mul_right (b+1) (Nat.pow_le_pow_left (Nat.le_succ b) n)
      simp only [pow_succ] at e ⊢
      nlinarith only [e,f]
  let T := (b+1)^m
  have prec : T*(b+1)≤b^m*(b+1)+m*T := by simpa only [pow_succ] using precision m
  have f := Nat.mul_le_mul_left t prec
  have g := Nat.mul_le_mul_right T scale
  have large : t*T≤t*b^m+T := by
    apply Nat.le_of_mul_le_mul_right (c:=b+1)
    · nlinarith only [f,g,Nat.zero_le T]
    · omega
  have lo : b^m+1≤N := by omega
  refine ⟨lo,?_⟩
  have h : (t-1)*N≤(t-1)*T := Nat.mul_le_mul_left _ top
  have et : (t-1)+1=t := by omega
  have en := Nat.sub_add_cancel lo
  nlinarith only [large,h,et,en,congrArg (·*T) et,congrArg (·*N) et,congrArg (t*·) en]


private theorem interval_cap {k q : ℕ} [NeZero q] (hk : 3≤k)
    {A : Finset (ZMod q)} (cap : Free k A) : A.card≤r k q := by
  have fr := cap.fold_free (by omega : 2≤k) (by simp : Nat.Coprime 1 q) 0
  have fv : Folds.fold (q:=q) 1 0=ZMod.val := by funext x; simp [Folds.fold]
  rw [fv] at fr
  have sub : A.image ZMod.val⊆range q := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (ZMod.val_lt x)
  simpa only [card_image_of_injective _ (ZMod.val_injective _)] using le_r sub fr

private theorem blocks {k n : ℕ} (hk : 3≤k) : ∀ v, r k ((v+1)*n)≤(v+1)*r k n := by
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    calc
      _ = r k ((v+1)*n+n) := by rw [Nat.succ_mul]
      _ ≤ _ := (r_add_le k _ _ (by omega)).trans (Nat.add_le_add_right ih _)
      _ = (v+1+1)*r k n := (Nat.succ_mul ..).symm

/-- The radix power, its accuracy, and the relative deficit are controlled
at every sufficiently large interval length, even at exceptional density scales.
The choices of t, m, b, q are explicit functions of the shorter-word estimate. -/
theorem all_lengths {k : ℕ} (hk : 3≤k) :
    ∀ᶠ N : ℕ in atTop, let t := parameter k N
      let b := radix k N
      let q := modulus k N
      2≤b ∧ q≤N ∧ t*(N-q)≤N ∧
      ∃A : Finset (ZMod q), A.Nonempty ∧ Free k A ∧ A.image ((b:ZMod q)*·)=A ∧
        (t:ℝ)*|log ((q:ℝ)/A.card)-actual k N|≤4*actual k N := by
  obtain ⟨M,C,H,B,mp,b2,pack⟩ := Erdos142DyadicOrbit.negacyclic_packing
  filter_upwards [size_room hk,profile_band hk,
    (parameter_top hk).eventually_ge_atTop (8+B+H+(C+1)*M),eventually_ge_atTop 8]
    with N room band high hn
  let t := parameter k N
  let m := halfOrder k N
  let b := radix k N
  let q := modulus k N
  have hi : 8+B+H+(C+1)*M≤t := high
  have tp : 0<t := by omega
  have tm : t ≤ m := by simpa only [m,halfOrder,pow_one] using
    Nat.pow_le_pow_right tp (by decide : 1≤15)
  have tb : t≤b := by
    apply (le_trans _ room)
    exact (by simpa only [pow_one] using Nat.pow_le_pow_right tp (by decide : 1≤16))
  have rdp : 2≤b := by omega
  have sc : t*m≤b := by
    change t*t^15≤b
    simpa only [←pow_succ'] using room
  have cut := rounding (by omega : 0<N) tp (by omega : 0 < m) (show b=Nat.nthRoot m (N-1) from rfl) sc
  change q≤N ∧ t*(N-q)≤N at cut
  have base : N≤2*q := by
    have h := (Nat.mul_le_mul_right (N-q) (show 2≤t by omega)).trans cut.2
    omega
  have qp : 2≤q := by omega
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨d,ds,A,fr,st,stored⟩ := pack m (by omega) b (by omega) k hk
  change 2*m*r k (q/2)≤M^d*A.card at stored
  have rn : 0<r k (q/2) := r_pos (by omega) (by omega)
  have mp' : 0 < m := by omega
  have card : 0<A.card := by
    by_contra! eq
    have a : A.card=0 := by omega
    rw [a,Nat.mul_zero] at stored
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) mp') rn
    omega
  have qt : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have at' : 0<(A.card:ℝ) := by exact_mod_cast card
  have nr : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have rr : 0<(r k N:ℝ) := by exact_mod_cast r_pos (k:=k) (by omega) (by omega : 0<N)
  have Amax : A.card≤r k N := (interval_cap (q:=q) hk fr).trans (r_mono k cut.1)
  have group : r k N≤6*r k (q/2) := (r_mono k (by omega : N≤(5+1)*(q/2))).trans (blocks hk 5)
  have paid : r k N≤6*(M^d*A.card) := group.trans (Nat.mul_le_mul_left 6
    ((Nat.le_mul_of_pos_left _ (by omega : 0<2*m)).trans stored))
  have cardlog := log_le_log rr (by exact_mod_cast paid : (r k N:ℝ)≤6*((M:ℝ)^d*A.card))
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) at'.ne',log_pow] at cardlog
  have dim : d≤(C+1)*t^10 := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3≠0)).mp
    apply ds.trans
    have cf : C≤(C+1)^3 := by nlinarith only [Nat.zero_le (C^2),Nat.zero_le (C^3)]
    convert Nat.mul_le_mul_right (m^2) cf using 1
    dsimp [m,t,halfOrder]
    ring
  have fee : d*M≤t^11 := by
    have h := Nat.mul_le_mul_right M dim
    have p := Nat.mul_le_mul_right (t^10) (show (C+1)*M≤t by omega)
    nlinarith only [h,p]
  have charge : (d:ℝ)*log (M:ℝ) ≤ (t:ℝ)^11 :=
    (mul_le_mul_of_nonneg_left (le_trans (log_le_sub_one_of_pos
      (show (0:ℝ)<M by exact_mod_cast mp)) (sub_le_self _ zero_le_one)) (Nat.cast_nonneg d)).trans
      (by exact_mod_cast fee)
  have lower := log_le_log at' (by exact_mod_cast Amax : (A.card:ℝ)≤r k N)
  have qhi := log_le_log qt (by exact_mod_cast cut.1 : (q:ℝ)≤N)
  have qlo := log_le_log nr (by exact_mod_cast base : (N:ℝ)≤2*q)
  rw [log_mul (by norm_num) qt.ne'] at qlo
  have big : (5:ℝ)≤(t:ℝ)^11 := by
    exact_mod_cast (show 5≤t^11 from (show 5≤t by omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right tp (by decide : 1≤11)))
  have er : |log ((q:ℝ)/A.card)-actual k N|≤2*(t:ℝ)^11 := by
    rw [log_div qt.ne' at'.ne',actual_eq (by omega) (by omega),abs_le]
    constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)),
      log_le_sub_one_of_pos (by norm_num : 0<(6:ℝ))]
  refine ⟨rdp,cut.1,cut.2,A,card_pos.mp card,fr,st,?_⟩
  have e := mul_le_mul_of_nonneg_left er (Nat.cast_nonneg t)
  have lo : (t:ℝ)^12≤2*actual k N := band.1
  change (t:ℝ)*|log ((q:ℝ)/A.card)-actual k N|≤4*actual k N
  nlinarith only [e,lo]


/-- The unrestricted extremal cardinal at the selected modulus approaches
the unrestricted cardinal at N in relative cardinality, at every length. -/
theorem interval_window {k : ℕ} (hk : 3≤k) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, let q := modulus k N
      2^j*(r k N-r k q)≤r k N := by
  filter_upwards [all_lengths hk,(parameter_top hk).eventually_ge_atTop (3^j)] with N good many
  let q := modulus k N
  have small : 3^j*(N-q)≤N :=
    (Nat.mul_le_mul_right _ many).trans good.2.2.1
  have gg (j n : ℕ) : 2^j*r k n≤r k (3^j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simpa only [pow_succ',Nat.mul_assoc] using (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk _)
  have split := r_add_le k q (N-q) (by omega : 0<k)
  rw [Nat.add_sub_of_le good.2.1] at split
  exact (Nat.mul_le_mul_left _ (by omega : r k N-r k q≤r k (N-q))).trans
    ((gg j _).trans (r_mono k small))

end Erdos142NegacyclicProfile
