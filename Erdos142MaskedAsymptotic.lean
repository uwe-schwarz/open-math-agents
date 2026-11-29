import Erdos142MultiAsymptotic

/-! Optimization when a Chinese-remainder outer layer has a real inverse density
B and produces an integer quadratic energy in a range of size H n b² + 1. -/

namespace Erdos142MaskedAsymptotic

open Erdos142MultiAsymptotic Filter Real

/-- The innermost radius contributes one factor of t. Each polynomial factor
in the outer dimension contributes one more. -/
theorem optimize {Bs : List ℕ} {f : ℕ → ℕ} {B F : ℝ} {H J : ℕ}
    (hB : 1<B) (hF : 0<F) (hinner : ∀ C∈Bs, 1<C)
    (hfinite : ∀ᶠ b : ℕ in atTop, ∀ n N L : ℕ, n^2≤b → 0<N → N≤b^n →
      RadixStack Bs (H*n*b^2+1) L →
      (N:ℝ) ≤ F*((n+1:ℕ):ℝ)^J*B^n*L*f N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (Bs.length+2 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t^(J+1)*exp (m*(2*log B*weight Bs)^m⁻¹*t)*f N := by
  let m := Bs.length+1
  have hm : 0 < m := Nat.succ_pos _
  have hmr : 0<((m+1:ℕ):ℝ) := by positivity
  have wpos := weight_pos Bs hinner
  have lpos : 0<log B := log_pos hB
  let v := (2*log B*weight Bs)^(((m+1:ℕ):ℝ)⁻¹)
  have hv : 0<v := rpow_pos_of_pos (by positivity) _
  have vp : v^(m+1)=2*log B*weight Bs := rpow_inv_natCast_pow (by positivity) (by omega)
  let a := v/log B
  let p := 1/a
  have ha : 0<a := div_pos hv lpos
  have hp : 0<p := div_pos zero_lt_one ha
  have hav : a*log B=v := div_mul_cancel₀ _ lpos.ne'
  have hap : a*p=1 := by dsimp [p]; field_simp
  have hcost : 2*p*weight Bs=v^m := by
    apply mul_right_cancel₀ hv.ne'
    rw [← pow_succ,vp,← hav]
    calc
      _ = 2*(a*p)*log B*weight Bs := by ring
      _ = _ := by rw [hap]; ring
  let D := 4*H*(a+1)+1
  have hD : 0<D := by dsimp [D]; positivity
  obtain ⟨C,hC,hs⟩ := stack_at_exact_scale Bs hinner (u:=2*p) (D:=D) (by positivity) hv hD hcost
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp hfinite
  have growth : Tendsto (fun t : ℝ => exp (p*t)/t^2) atTop atTop := by
    simpa only [rpow_natCast] using tendsto_exp_mul_div_rpow_atTop (2:ℕ) p hp
  let t (N : ℕ) := (log N)^(((m+1:ℕ):ℝ)⁻¹)
  have htend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hmr)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨F*(a+2)^J*B*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),htend.eventually (eventually_ge_atTop (1:ℝ)),
    htend.eventually hs,htend.eventually (growth.eventually (eventually_ge_atTop ((a+1)^2+b₀)))]
    with N hN ht hstack hg
  let T := t N
  have ht' : 1≤T := ht
  have htpos : 0<T := by linarith
  let n := ⌈a*T⌉₊
  let X := exp (p*T^m)
  let b := ⌈X⌉₊
  have hn : a*T ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ a*T+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnb : (n:ℝ)≤(a+1)*T := by linarith
  have hn1 : ((n+1:ℕ):ℝ)≤(a+2)*T := by push_cast; linarith
  have hX : 1≤X := one_le_exp (by positivity)
  have hbX : X≤(b:ℝ) := Nat.le_ceil _
  have hbu : (b:ℝ)≤2*X := by
    have hh : (b:ℝ)<X+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hTm : T≤T^m := by
    simpa using pow_le_pow_right₀ ht' (show 1 ≤ m by omega)
  have hex : exp (p*T) ≤ X := by dsimp [X]; gcongr
  have g : ((a+1)^2+b₀)*T^2 ≤ exp (p*T) :=
    (le_div_iff₀ (sq_pos_of_pos htpos)).mp hg
  have large : (b₀:ℝ) ≤ (b:ℝ) := calc
    _ ≤ (a+1)^2+b₀ := le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')
    _ ≤ _ := g.trans (hex.trans hbX)
  have sq : (n:ℝ)^2 ≤ (b:ℝ) := calc
    _ ≤ ((a+1)*T)^2 := by gcongr
    _ ≤ ((a+1)^2+b₀)*T^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    _ ≤ _ := g.trans (hex.trans hbX)
  have hNt : T^(m+1)=log N := rpow_inv_natCast_pow (log_nonneg (by exact_mod_cast hN)) (by omega)
  have fit : (N:ℝ)≤(b:ℝ)^n := calc
    _ = exp ((a*T)*(p*T^m)) := by
      rw [← exp_log (by exact_mod_cast hN : (0:ℝ)<N),← hNt,pow_succ]
      congr 1
      calc
        T^m*T = (a*p)*(T^m*T) := by rw [hap]; ring
        _ = _ := by ring
    _ ≤ exp ((n:ℝ)*(p*T^m)) := by gcongr
    _ = X^n := exp_nat_mul _ _
    _ ≤ _ := by gcongr
  have high : B^n ≤ B*exp (v*T) := calc
    _ = exp ((n:ℝ)*log B) := by rw [exp_nat_mul,exp_log (by linarith)]
    _ ≤ exp ((a*T+1)*log B) := by gcongr
    _ = _ := by rw [show (a*T+1)*log B=log B+v*T by rw [← hav]; ring,
      exp_add,exp_log (by linarith)]
  have hsq : X^2=exp ((2*p)*T^m) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hinput : ((H*n*b^2+1:ℕ):ℝ) ≤ D*T*exp ((2*p)*T^m) := by
    push_cast
    rw [← hsq]
    calc
      _ ≤ H*((a+1)*T)*(2*X)^2+T*X^2 := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le ht' (one_le_pow₀ hX)
      _ = _ := by dsimp [D]; ring
  obtain ⟨L,hL,hbound⟩ := hstack _ hinput
  have result := hb₀ b (by exact_mod_cast large) n N L (by exact_mod_cast sq)
    (by omega) (by exact_mod_cast fit) hL
  change (N:ℝ) ≤ F*(a+2)^J*B*C*T^(J+1)*exp (((m+1:ℕ):ℝ)*v*T)*f N
  calc
    _ ≤ _ := result
    _ ≤ F*((a+2)*T)^J*(B*exp (v*T))*(C*T*exp ((m:ℝ)*v*T))*f N := by gcongr
    _ = _ := by
      rw [show ((m+1:ℕ):ℝ)*v*T=v*T+(m:ℝ)*v*T by push_cast; ring,exp_add]
      rw [mul_pow,pow_succ]
      ring

end Erdos142MaskedAsymptotic
