import Erdos142OrbitProfile
import Erdos142DyadicOrbit
import Erdos142OrbitSpectrum
import Erdos142OrbitEstimator

/-! Simultaneous near-optimal logarithmic density and small Fourier bias
in a sequence of prime fields, for every fixed progression length. -/
noncomputable section
namespace Erdos142FlatProfile
open Finset Filter Real Erdos142General Erdos142General.Folds Erdos142General.Periodic
open Erdos142FermatFields Erdos142OrbitProfile Erdos142OrbitSpectrum
open scoped Topology

private theorem triple_interval {k p : ℕ} (hk : 3≤k) (pp : 2≤p) : r k p≤3*r k (p/2) := by
  let n := p/2
  have fit : p≤2*n+n := by dsimp [n]; omega
  have a := r_add_le k (2*n) n (by omega)
  have b := r_add_le k n n (by omega)
  have c := r_mono k fit
  rw [←two_mul] at b
  change _≤3*r k n
  omega

/-- For every sufficiently large prime factor in the explicit Fermat
sequence there is a genuine cyclic cap, exactly symmetric at order
2 t^15, with logarithmic density loss within 1/t relative error and
normalized Fourier bias bounded simultaneously at every nonzero frequency.
Here t grows without bound. -/
theorem prime_fields {k : ℕ} (hk : 3≤k) :
    ∀ᶠ j : ℕ in atTop, let p := field j
      letI : Fact p.Prime := ⟨prime j⟩
      let t := parameter k p
      ∃g : ZMod p, IsPrimitiveRoot g (2*t^15) ∧ ∃A : Finset (ZMod p),
        A.Nonempty ∧ Free k A ∧ A.image (g*·)=A ∧
        (t:ℝ)*|log ((p:ℝ)/A.card)-loss k p|≤loss k p ∧
        ∀ξ:ZMod p, ξ≠0 → (t:ℝ)^3*‖cyclicCoefficient A ξ‖^2≤16384 := by
  obtain ⟨M,C,H,J,mp,jp,pack⟩ := Erdos142DyadicOrbit.dyadic_packing
  have tt := (parameter_top hk).comp field_top
  have lt' := (loss_top hk).comp field_top
  filter_upwards [tt.eventually_ge_atTop (2048+H+J+(C+1)*M),lt'.eventually_ge_atTop 1] with j big lp
  let p := field j
  let t := parameter k p
  let m := t^15
  let s := exponent k p*15
  letI : Fact p.Prime := ⟨prime j⟩
  change 2048+H+J+(C+1)*M≤t at big
  change 1≤loss k p at lp
  have pp := (prime j).two_le
  have tr : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  have tp : 0<t := by omega
  have mop : 0 < m := pow_pos tp _
  have mr : (0:ℝ) < m := by exact_mod_cast mop
  have mlarge : t≤ m := by simpa [m] using Nat.pow_le_pow_right tp (by decide : 1≤15)
  have ppow : m=2^s := by dsimp only [m,t,parameter,s]; rw [pow_mul]
  have ord : 2*m=2^(s+1) := by rw [pow_succ',←ppow]
  obtain ⟨lg,fit⟩ := room (p:=p) hk pp jp lp (show 2048≤t by omega) (show J≤t by omega)
  change (m*(J*m))^m<p at lg
  change 2*m≤Nat.log 2 p at fit
  obtain ⟨g,pg⟩ := realize (j:=j) (s:=s+1) (by rwa [←ord])
  rw [←ord] at pg
  obtain ⟨d,sz,A,af,stable,size⟩ := pack m (by omega) ⟨s,ppow⟩ p g pg lg k hk
  have rr0 : 0<r k (p/2) := r_pos (by omega) (by omega)
  have rr : (0:ℝ)<r k (p/2) := by exact_mod_cast rr0
  have ne : A.Nonempty := card_pos.mp (by
    by_contra! z
    have q := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) mop) rr0
    have zero : A.card=0 := by omega
    rw [zero,Nat.mul_zero] at size
    exact q.not_ge size)
  have ar : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have pr : (0:ℝ)<p := by exact_mod_cast (prime j).pos
  have tot : (2*m).totient=m := by
    rw [ord,Nat.totient_prime_pow_succ Nat.prime_two,ppow]; simp
  have dd : d≤(C+1)*t^10 := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3≠0)).mp
    apply sz.trans
    have cf : C≤(C+1)^3 := by nlinarith only [Nat.zero_le (C^2),Nat.zero_le (C^3)]
    convert Nat.mul_le_mul_right (m^2) cf using 1 <;> dsimp [m] <;> ring
  have ap : r k (p/2)≤M^d*A.card := (Nat.le_mul_of_pos_left _ (by positivity : 0<2*m)).trans size
  have dlog := log_le_log rr (by exact_mod_cast ap : (r k (p/2):ℝ)≤(M:ℝ)^d*A.card)
  rw [log_mul (by positivity) ar.ne',log_pow] at dlog
  have lm : log (M:ℝ)≤M := by linarith [log_le_sub_one_of_pos (by exact_mod_cast mp : (0:ℝ)<M)]
  have fee : (d:ℝ)*log (M:ℝ)≤(t:ℝ)^11 := by
    have e := mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg d)
    have small := Nat.mul_le_mul_right M dd
    have q : (C+1)*M≤t := by omega
    have c := Nat.mul_le_mul_right (t^10) q
    have small' : d*M≤t^11 := by nlinarith only [small,c]
    exact e.trans (by exact_mod_cast small')
  have amin := (Erdos142OrbitEstimator.le_maximum (Nat.mul_pos (by decide) mop) pg A af stable).trans
    ((Erdos142OrbitEstimator.maximum_le hk).trans (triple_interval hk pp))
  have lmin := log_le_log ar (by exact_mod_cast amin : (A.card:ℝ)≤3*r k (p/2))
  rw [log_mul (by norm_num) rr.ne'] at lmin
  let D := log ((p:ℝ)/A.card)
  have DE : D=log (p:ℝ)-log (A.card:ℝ) := log_div pr.ne' ar.ne'
  have near : |D-loss k p|≤(t:ℝ)^11 := by
    have two : (2:ℝ)≤t := by exact_mod_cast (by omega : 2≤t)
    have th := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) two 11
    rw [abs_le,DE]
    unfold loss
    constructor <;> nlinarith only [th,lmin,dlog,fee,log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  obtain ⟨lo,hi⟩ := band lp
  change (t:ℝ)^12≤_ at lo
  change _<(2*(t:ℝ))^12 at hi
  have drift : (t:ℝ)*|D-loss k p|≤loss k p := by
    apply le_trans (mul_le_mul_of_nonneg_left near tr.le) _
    simpa [pow_succ,mul_comm] using lo
  have dst : D≤2*loss k p := by
    have one : 1≤(t:ℝ) := by exact_mod_cast tp
    have e := mul_le_mul_of_nonneg_right one (abs_nonneg (D-loss k p))
    nlinarith only [e,drift,le_abs_self (D-loss k p)]
  refine ⟨g,pg,A,ne,af,stable,drift,?_⟩
  intro ξ nz
  have maxm : m^m<p := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m (Nat.mul_pos jp mop)) _).trans_lt lg
  have four := primitive A ne (show 0<2*m by positivity) pg nz stable (n:=m) (by rw [tot]) (by rwa [tot])
  change (m:ℝ)*‖cyclicCoefficient A ξ‖^2≤2*D at four
  have b : (t:ℝ)^15*‖cyclicCoefficient A ξ‖^2≤16384*(t:ℝ)^12 := by
    dsimp only [m] at four
    push_cast at four
    nlinarith only [four,dst,hi]
  exact (le_of_mul_le_mul_right (a:= (t:ℝ)^12) (by
    convert b using 1 <;> ring) (pow_pos tr 12))

end Erdos142FlatProfile
