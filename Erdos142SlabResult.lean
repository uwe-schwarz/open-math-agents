import Erdos142SignedScale
import Erdos142PolynomialTerminal
import Erdos142QuadraticResult

/-! Sharp logarithmic prefactors for compositions ending in a polynomial slab. -/
noncomputable section
namespace Erdos142SlabResult

open Filter Real Finset Erdos142FlexibleRadix Erdos142FlexibleResult
  Erdos142General Erdos142MultiAsymptotic
open Erdos142RealLayers (Transfer integer_transfer)
open Erdos142SignedScale (Scale Slab)

def Bound (k m : ℕ) (I w : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    let t := (log N)^((m:ℝ)⁻¹)
    c*N*t^I*exp (-((m:ℝ)*w^((m:ℝ)⁻¹)*t)) ≤ r k N

theorem bound_of_scale {k m : ℕ} {I w : ℝ} (hm : 0 < m) (hw : 0 < w)
    (h : Scale (APFree k) m I w) : Bound k m (-I) w := by
  obtain ⟨C,hC,he⟩ := Erdos142SignedScale.endpoint hm hw h
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (2:ℕ)] with N hs hN
  obtain ⟨A,hA,hP,hsize⟩ := hs
  let t := (log N)^((m:ℝ)⁻¹)
  let e := (m:ℝ)*w^((m:ℝ)⁻¹)*t
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have ht : 0 < t := rpow_pos_of_pos (log_pos hN') _
  have hcard : (A.card:ℝ) ≤ r k N := by exact_mod_cast le_r hA hP
  change (N:ℝ) ≤ C*t^I*exp e*A.card at hsize
  change C⁻¹*N*t^(-I)*exp (-e) ≤ (r k N:ℝ)
  rw [rpow_neg ht.le,exp_neg]
  calc
    _ = (N:ℝ)/(C*t^I*exp e) := by ring
    _ ≤ A.card := (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsize)
    _ ≤ _ := hcard

/-- Every integer middle preserves the terminal's negative half-power. -/
theorem from_terminal {k i n : ℕ} {s : ℕ → ℕ}
    (hs : ∀ j, i ≤ j → j < i+n →
      previous s j ≤ s j ∧ s j ≤ 2^j ∧ samples (2^j) (s j) ≤ k)
    (last : Slab (Admits k (2^(i+n)) (previous s (i+n)))
      (radix (2^(i+n)) (s (i+n)))) :
    Scale (Admits k (2^i) (previous s i)) (n+2) (-(1/2:ℝ))
      (weight (radices s i (n+1))) := by
  induction n generalizing i with
  | zero =>
    have hB : (1:ℝ) < radix (2^i) (s i) := by exact_mod_cast one_lt_radix _ _
    simpa [radices,weight] using Erdos142SignedScale.terminal hB last
  | succ n ih =>
    have ix : i+1+n = i+(n+1) := by omega
    have child := ih (i:=i+1) (fun j h1 h2 => hs j (by omega) (by omega))
      (by simpa only [ix] using last)
    obtain ⟨ha,hs',hk⟩ := hs i le_rfl (by omega)
    have step : Erdos142StackCounting.Step (Admits k (2^i) (previous s i))
        (Admits k (2^(i+1)) (previous s (i+1))) (radix (2^i) (s i)) := by
      simpa only [previous,pow_succ',Nat.mul_comm] using packing_step ha hs' hk
    have hB : (1:ℝ) < radix (2^i) (s i) := by exact_mod_cast one_lt_radix _ _
    have lift := Erdos142SignedScale.lift (by omega : 0<n+2) hB
      (integer_transfer (one_lt_radix _ _) step) child
    simpa only [radices,weight,Nat.cast_zero,zero_add] using lift

/-- An arbitrary real-valued outer density cost and any permitted flexible
middle schedule may precede a supplied ordinary or alternating terminal. -/
theorem outer_schedule {k n H J : ℕ} {B : ℝ} {s : ℕ → ℕ} (hB : 1<B)
    (hzero : s 0=0) (hs : Allowed k (n+2) s)
    (outer : Transfer (APFree k) (Admits k 2 0) B H J)
    (last : Slab (Admits k (2^(1+n)) (previous s (1+n)))
      (radix (2^(1+n)) (s (1+n)))) :
    Bound k (n+3) (1/2-(J:ℝ)) (2*log B*weight (radices s 1 (n+1))) := by
  have tail := from_terminal (i:=1) (n:=n) (s:=s) (fun j _ hj => hs j (by omega)) last
  have fixed : Scale (Admits k 2 0) (n+2) (-(1/2:ℝ)) (weight (radices s 1 (n+1))) := by
    simpa [previous,hzero,nextAlt] using tail
  have full := Erdos142SignedScale.lift (by omega : 0<n+2) hB outer fixed
  have wp := weight_pos (radices s 1 (n+1)) (radices_gt_one _ _ _)
  have hpos : 0<2*log B*weight (radices s 1 (n+1)) := mul_pos (mul_pos (by norm_num) (log_pos hB)) wp
  convert bound_of_scale (by omega) hpos full using 1
  ring

theorem masked_transfer {k : ℕ} (hk : 5≤k) :
    Transfer (APFree k) (Admits k 2 0) (9/5) 16 0 := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [Erdos142MaskedPacking.eventually_masked_five hk] with b hb n N hn _ hfit
  refine ⟨16*n*b^2+1,Nat.zero_lt_succ _,le_rfl,?_⟩
  intro S hsub hS
  obtain ⟨A,hA,hP,hsize⟩ := r_spec (by omega : 0<k) N
  exact ⟨A,hA,hP,by simpa only [hsize,pow_zero,mul_one] using hb n N hn hfit S hsub hS⟩

private theorem sync_eleven {k : ℕ} (hk : 11≤k) :
    Transfer (APFree k) (Admits k 2 0) (5/3) 4 0 := by
  apply Erdos142QuadraticResult.synchronized_transfer (by omega)
  apply Erdos142QuadraticResult.two_fold_finite (by omega) (h:=2/15) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh : (11:ℝ) ≤ k := by exact_mod_cast hk
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem ordinary_schedule {k n H J : ℕ} {B : ℝ} (hn : 0<n) (hk : 2^(n+1)<k)
    (hB : 1<B) (outer : Transfer (APFree k) (Admits k 2 0) B H J) :
    Bound k (n+2) (1/2-(J:ℝ)) (2*log B*weight (radices (fun _ => 0) 1 n)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd : 0<2^(1+n) := by positivity
  have hk' : 2*2^(1+n)<k := by simpa only [pow_succ',Nat.add_comm 1 n] using hk
  have last : Slab (Admits k (2^(1+n)) (previous (fun _ => 0) (1+n)))
      (radix (2^(1+n)) 0) := by
    rw [radix_plain _ hd]
    have he : previous (fun _ => 0) (1+n)=0 := by rw [Nat.add_comm]; simp [previous,nextAlt]
    rw [he]
    exact Erdos142PolynomialTerminal.ordinary hd hk'
  exact outer_schedule hB (s:=fun _ => 0) rfl (plain_allowed hk) outer last

theorem ordinary_every_length {k H J : ℕ} {B : ℝ} (hk : 5≤k) (hB : 1<B)
    (outer : Transfer (APFree k) (Admits k 2 0) B H J) :
    let n := Nat.clog 2 k - 2
    Bound k (n+2) (1/2-(J:ℝ)) (2*log B*weight (radices (fun _ => 0) 1 n)) := by
  have hcl : 2<Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by norm_num; omega)
  have he : Nat.clog 2 k-2+1=Nat.clog 2 k-1 := by omega
  exact ordinary_schedule (by omega) (he ▸ Nat.pow_pred_clog_lt_self 2 (by omega)) hB outer

/-- The exceptional four-word cannot occur at k≥5, so the original 5/9 mask is tag-free. -/
theorem every_length {k : ℕ} (hk : 5≤k) :
    let n := Nat.clog 2 k - 2
    Bound k (n+2) (1/2:ℝ) (2*log (9/5)*weight (radices (fun _ => 0) 1 n)) := by
  simpa only [Nat.cast_zero,sub_zero] using
    ordinary_every_length hk (by norm_num : (1:ℝ)<9/5) (masked_transfer (by omega))

/-- Every k≥8 with the tag-free synchronized outer mask. -/
theorem every_length_eight {k : ℕ} (hk : 8≤k) :
    let n := Nat.clog 2 k - 2
    Bound k (n+2) (1/2:ℝ) (2*log (7/4)*weight (radices (fun _ => 0) 1 n)) := by
  simpa only [Nat.cast_zero,sub_zero] using ordinary_every_length (by omega : 5≤k)
    (by norm_num : (1:ℝ)<7/4) (Erdos142QuadraticResult.synchronized_transfer (by omega)
      (Erdos142SyncPacking.eventually_sync_eight hk))

/-- Every k≥11 with inverse outer density 5/3 and no tag. -/
theorem every_length_eleven {k : ℕ} (hk : 11≤k) :
    let n := Nat.clog 2 k - 2
    Bound k (n+2) (1/2:ℝ) (2*log (5/3)*weight (radices (fun _ => 0) 1 n)) := by
  simpa only [Nat.cast_zero,sub_zero] using
    ordinary_every_length (by omega : 5≤k) (by norm_num : (1:ℝ)<5/3) (sync_eleven hk)

/-- The exact factor supplied by the two-fold synchronized mask at this length. -/
theorem every_length_variable {k : ℕ} (hk : 5≤k) :
    let n := Nat.clog 2 k - 2
    let B := 3*((k:ℝ)-1)/(2*((k:ℝ)-2))
    Bound k (n+2) (1/2:ℝ) (2*log B*weight (radices (fun _ => 0) 1 n)) := by
  let B := 3*((k:ℝ)-1)/(2*((k:ℝ)-2))
  have h5 : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0<(k:ℝ)-1 := by linarith
  have h2 : 0<(k:ℝ)-2 := by linarith
  have hB : 1<B := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have outer : Transfer (APFree k) (Admits k 2 0) B 4 0 := by
    apply Erdos142QuadraticResult.synchronized_transfer (by omega)
    apply Erdos142QuadraticResult.two_fold_finite hk (h:=4/(3*((k:ℝ)-1))) le_rfl
      (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by linarith)
    apply le_of_eq
    dsimp [B]
    field_simp
    ring
  simpa only [Nat.cast_zero,sub_zero] using ordinary_every_length hk hB outer

/-- Two successive nonintegral inverse-density factors and the sharpened
ordinary quartic terminal, with a positive half-power of t on the lower bound. -/
theorem eleven_endpoint {k : ℕ} (hk : 11≤k) :
    Bound k 4 (1/2:ℝ) (8*log (5/3)*log (3000/751)*log 16) := by
  have hlast : Slab (Admits k 4 0) 16 := by
    exact Erdos142PolynomialTerminal.ordinary (by decide : 0<4) (by omega)
  have last := Erdos142SignedScale.terminal (by norm_num : (1:ℝ)<16) hlast
  have middle := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<3000/751)
    (Erdos142QuadraticResult.quadratic_transfer hk) last
  have full := Erdos142SignedScale.lift (by decide) (by norm_num : (1:ℝ)<5/3) (sync_eleven hk) middle
  have wp : 0<2*log (5/3)*(2*log (3000/751)*(2*log 16)) := by
    have h1 := log_pos (by norm_num : (1:ℝ)<5/3)
    have h2 := log_pos (by norm_num : (1:ℝ)<3000/751)
    have h3 := log_pos (by norm_num : (1:ℝ)<16)
    positivity
  convert bound_of_scale (by decide) wp full using 1 <;> norm_num
  ring

/-- The alternating quadratic terminal can be supplied independently. -/
theorem eight_of_terminal {k : ℕ} (hk : 8≤k) (last : Slab (Admits k 2 0) 3) :
    Bound k 3 (1/2:ℝ) (4*log (7/4)*log 3) := by
  let s := Erdos142MaskedResult.alternating
  have hend : Slab (Admits k (2^(1+0)) (previous s (1+0))) (radix (2^(1+0)) (s (1+0))) := by
    change Slab (Admits k 2 0) (radix 2 1)
    norm_num [radix_two_one]; exact last
  have h := outer_schedule (n:=0) (s:=s) (by norm_num : (1:ℝ)<7/4) rfl
    (Erdos142MaskedResult.alternating_allowed hk) (Erdos142QuadraticResult.synchronized_transfer
      (by omega) (Erdos142SyncPacking.eventually_sync_eight hk)) hend
  have hr : radices s 1 1 = [3] := by change [radix 2 1]=[3]; rw [radix_two_one]
  rw [hr] at h
  convert h using 1 <;> norm_num [weight]
  ring

/-- The alternating quartic terminal follows a radix-three middle layer. -/
theorem sixteen_of_terminal {k : ℕ} (hk : 16≤k) (last : Slab (Admits k 4 3) 11) :
    Bound k 4 (1/2:ℝ) (8*log (45/28)*log 3*log 11) := by
  let s := Erdos142MaskedResult.alternating
  have hend : Slab (Admits k (2^(1+1)) (previous s (1+1))) (radix (2^(1+1)) (s (1+1))) := by
    change Slab (Admits k 4 3) (radix 4 3)
    norm_num [radix_four_three]; exact last
  have h := outer_schedule (n:=1) (s:=s) (by norm_num : (1:ℝ)<45/28) rfl
    (Erdos142MaskedResult.alternating_allowed hk) (Erdos142QuadraticResult.synchronized_transfer
      (by omega) (Erdos142SyncPacking.eventually_sync_sixteen hk)) hend
  have hr : radices s 1 2 = [3,11] := by
    change [radix 2 1,radix 4 3]=[3,11]; rw [radix_two_one,radix_four_three]
  rw [hr] at h
  convert h using 1 <;> norm_num [weight]
  ring

end Erdos142SlabResult
