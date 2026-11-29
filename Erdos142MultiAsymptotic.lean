import Mathlib

/-! Optimizing successive no-carry radix packings with a quadratic energy at each stage. -/

namespace Erdos142MultiAsymptotic

open Filter Real
open scoped Topology

/-- A finite list of shell packings, with its combined counting loss. -/
inductive RadixStack : List ℕ → ℕ → ℕ → Prop
  | nil (N : ℕ) : RadixStack [] N N
  | cons {B N L : ℕ} {Bs : List ℕ} (n b : ℕ) (hN : N ≤ (B*b)^n)
      (rest : RadixStack Bs (n*(b-1)^2+1) L) : RadixStack (B::Bs) N (B^n*L)

/-- Each quadratic shell contributes a factor of two and a logarithmic radix cost. -/
noncomputable def weight : List ℕ → ℝ
  | [] => 1
  | B :: Bs => 2 * log B * weight Bs

/-- The product giving the optimized coefficient for a list of radix factors. -/
theorem weight_eq_prod (Bs : List ℕ) :
    weight Bs = (2:ℝ)^Bs.length * (Bs.map (fun B => log (B:ℝ))).prod := by
  induction Bs with
  | nil => simp [weight]
  | cons B Bs ih => simp [weight, ih, pow_succ]; ring

theorem weight_pos (Bs : List ℕ) (hB : ∀ B ∈ Bs, 1 < B) : 0 < weight Bs := by
  induction Bs with
  | nil => simp [weight]
  | cons b bs ih =>
    have hb : (1 : ℝ) < b := by exact_mod_cast hB b (by simp)
    have hh := ih (fun B h => hB B (by simp [h]))
    exact mul_pos (mul_pos (by norm_num) (log_pos hb)) hh

private theorem choose_parameters {B : ℕ} (hB : 1 < B) {m : ℕ} (hm : m ≠ 0)
    {u a p q : ℝ} (ha : 0 < a) (hp : 0 < p) (hap : u < a*p)
    (hq : 2*p < q) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ exp (u * t^(m+1)) →
      ∃ n b : ℕ, N ≤ (B*b)^n ∧
        ((n*(b-1)^2+1 : ℕ) : ℝ) ≤ exp (q*t^m) ∧
        (B : ℝ)^n ≤ exp ((a*log B)*t) := by
  have hδ : 0 < q-2*p := sub_pos.mpr hq
  have hlim : Tendsto (fun t : ℝ => exp ((q-2*p)*t)/t) atTop atTop := by
    simpa using tendsto_exp_mul_div_rpow_atTop 1 (q-2*p) hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (p/(a*p-u)),
    hlim.eventually (eventually_ge_atTop (a+1))] with t ht htlarge hfactor
  have ht0 : 0 < t := by linarith
  have htm : t ≤ t^m := le_self_pow₀ ht hm
  let n := ⌊a*t⌋₊
  let X := exp (p*t^m)
  let b := ⌈X⌉₊
  have hn : (n : ℝ) ≤ a*t := Nat.floor_le (by positivity)
  have hn' : a*t < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hX : 1 ≤ X := one_le_exp (by positivity)
  have hb : X ≤ (b : ℝ) := Nat.le_ceil _
  have hbpos : 1 ≤ b := by exact_mod_cast hX.trans hb
  have hbsub : ((b-1 : ℕ) : ℝ) ≤ X := by
    have hh : (b : ℝ) < X+1 := Nat.ceil_lt_add_one (by linarith)
    rw [Nat.cast_sub hbpos, Nat.cast_one]
    linarith
  have hnp : u*t ≤ (n : ℝ)*p := by
    have h := (div_le_iff₀ (sub_pos.mpr hap)).mp htlarge
    nlinarith [mul_lt_mul_of_pos_right hn' hp]
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  intro N hN
  refine ⟨n,b,?_,?_,?_⟩
  · have h : (N : ℝ) ≤ ((B:ℝ)*(b:ℝ))^n := calc
      _ ≤ exp (u*t^(m+1)) := hN
      _ ≤ exp ((n:ℝ)*(p*t^m)) := exp_le_exp.mpr (by
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right hnp (pow_nonneg ht0.le m)])
      _ = X^n := exp_nat_mul _ _
      _ ≤ ((B:ℝ)*(b:ℝ))^n := by
        gcongr
        exact hb.trans (le_mul_of_one_le_left (by positivity) hB'.le)
    exact_mod_cast h
  · have hpoly : (n:ℝ)+1 ≤ exp ((q-2*p)*t^m) := calc
      _ ≤ (a+1)*t := by nlinarith
      _ ≤ exp ((q-2*p)*t) := (le_div_iff₀ ht0).mp hfactor
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left htm hδ.le)
    have hsq : X^2 = exp ((2*p)*t^m) := by
      dsimp [X]
      rw [← exp_nat_mul]
      push_cast
      ring_nf
    push_cast
    calc
      _ ≤ (n:ℝ)*X^2+X^2 := add_le_add (by gcongr) (one_le_pow₀ hX)
      _ = ((n:ℝ)+1)*X^2 := by ring
      _ ≤ exp ((q-2*p)*t^m)*X^2 := by gcongr
      _ = _ := by rw [hsq, ← exp_add]; congr 1; ring
  · calc
      (B:ℝ)^n = exp ((n:ℝ)*log B) := by rw [exp_nat_mul, exp_log (by linarith : 0 < (B:ℝ))]
      _ ≤ exp ((a*t)*log B) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (log_pos hB').le)
      _ = _ := by congr 1; ring

/-- Uniform over all input lengths up to the continuous scale, including inputs too small
for a lower bound stated only eventually in the input length. -/
theorem stack_at_scale (Bs : List ℕ) (hB : ∀ B ∈ Bs, 1 < B) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hcost : u * weight Bs < v^(Bs.length+1)) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, (N:ℝ) ≤ exp (u*t^(Bs.length+1)) →
      ∃ L : ℕ, RadixStack Bs N L ∧ (L:ℝ) ≤ exp (((Bs.length+1:ℕ):ℝ)*v*t) := by
  induction Bs generalizing u with
  | nil =>
    simp [weight] at hcost
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht N hN
    refine ⟨N, .nil N, hN.trans ?_⟩
    simpa using exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcost.le ht)
  | cons B Bs ih =>
    have hb : 1 < B := hB B (by simp)
    have hbr : (1:ℝ) < B := by exact_mod_cast hb
    have hl := log_pos hbr
    have htail : ∀ x∈Bs, 1<x := fun x hx => hB x (by simp [hx])
    have hw := weight_pos Bs htail
    let m := Bs.length+1
    let a := v / log B
    have ha : 0 < a := div_pos hv hl
    have haeq : a*log B=v := div_mul_cancel₀ v hl.ne'
    have hc : u*(2*log B*weight Bs)<v^m*v := by
      simpa only [weight, List.length_cons, pow_succ v (Bs.length+1)] using hcost
    have hroom : 2*(u/a) < v^m/weight Bs := by
      apply (lt_div_iff₀ hw).mpr
      dsimp [a]
      rw [div_div_eq_mul_div]
      field_simp [show 0 < v from hv]
      nlinarith only [hc]
    obtain ⟨q,hq0,hq1⟩ := exists_between hroom
    have hpp : u/a < q/2 := by linarith
    obtain ⟨p,hp0,hp1⟩ := exists_between hpp
    have hp : 0<p := (div_pos hu ha).trans hp0
    have hq : 0<q := by linarith
    have htailcost : q*weight Bs < v^m := (lt_div_iff₀ hw).mp hq1
    have hpars := choose_parameters (B := B) (m := m) hb (by dsimp [m]; omega) ha hp
      (by simpa [mul_comm] using (div_lt_iff₀ ha).mp hp0) (by linarith : 2*p<q)
    filter_upwards [hpars, ih htail hq htailcost] with t ht hinner N hN
    obtain ⟨n,b,hpack,hsmall,hloss⟩ := ht N (by simpa [m] using hN)
    obtain ⟨L,hL,hbound⟩ := hinner _ hsmall
    refine ⟨B^n*L, .cons n b hpack hL, ?_⟩
    push_cast
    calc
      _ ≤ exp ((a*log B)*t)*exp (((Bs.length+1:ℕ):ℝ)*v*t) :=
        mul_le_mul hloss hbound (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add, haeq]; congr 1; simp; ring

/-- Sharp leading exponential coefficient implied by the finite stacked counting inequality. -/
theorem eventually_lower_of_stack {Bs : List ℕ} {f : ℕ → ℕ} {C c : ℝ}
    (hB : ∀ B ∈ Bs, 1 < B)
    (h : ∀ N L : ℕ, 0<N → RadixStack Bs N L → (N:ℝ) ≤ C*L*f N)
    (hc : ((Bs.length+1:ℕ):ℝ)*(weight Bs)^(((Bs.length+1:ℕ):ℝ)⁻¹) < c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*exp (-c*(log N)^(((Bs.length+1:ℕ):ℝ)⁻¹)) ≤ f N := by
  let m := Bs.length+1
  have hm : 0 < m := by simp [m]
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hw := weight_pos Bs hB
  let r := (weight Bs)^((m:ℝ)⁻¹)
  have hr : 0<r := rpow_pos_of_pos hw _
  have hroot : r^m=weight Bs := rpow_inv_natCast_pow hw.le hm.ne'
  have hgap : r < c / m := (lt_div_iff₀ hmr).mpr (by simpa only [m,r,mul_comm] using hc)
  obtain ⟨v,hv0,hv1⟩ := exists_between hgap
  have hv := hr.trans hv0
  have hstack := stack_at_scale Bs hB (u := 1) zero_lt_one hv (by
    rw [one_mul, ← hroot]; exact pow_lt_pow_left₀ hv0 hr.le hm.ne')
  let t (N : ℕ) := (log N)^((m:ℝ)⁻¹)
  have htend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hmr)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hcv : 0 < c-(m:ℝ)*v := by
    have hh := (lt_div_iff₀ hmr).mp hv1
    nlinarith
  have hlim : Tendsto (fun N : ℕ => exp ((c-m*v)*t N)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hcv).mpr htend)
  filter_upwards [eventually_ge_atTop (1:ℕ), htend.eventually hstack,
    hlim.eventually (eventually_ge_atTop C)] with N hN hs hC
  have hNt : (t N)^m=log N := rpow_inv_natCast_pow (log_nonneg (by exact_mod_cast hN)) hm.ne'
  obtain ⟨L,hL,he⟩ := hs N (by
    change (N:ℝ) ≤ exp (1*(t N)^m)
    rw [one_mul, hNt, exp_log (by exact_mod_cast hN : 0<(N:ℝ))])
  have hf := h N L (by omega) hL
  have hg : C*(L:ℝ) ≤ exp (c*t N) := calc
    _ ≤ exp ((c-(m:ℝ)*v)*t N)*(L:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ exp ((c-(m:ℝ)*v)*t N)*exp ((m:ℝ)*v*t N) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring
  change (N:ℝ)*exp (-c*t N) ≤ f N
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  simpa [mul_comm] using hf.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))

/-- At the optimal leading coefficient each nonterminal radix can absorb
the preceding layer's linear prefactor into the range of packed words. -/
theorem stack_at_exact_scale (Bs : List ℕ) (hB : ∀ B ∈ Bs, 1 < B) {u v D : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hD : 0 < D) (hcost : u * weight Bs = v^(Bs.length+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ N : ℕ,
      (N:ℝ) ≤ D*t*exp (u*t^(Bs.length+1)) →
      ∃ L : ℕ, RadixStack Bs N L ∧ (L:ℝ) ≤ C*t*exp (((Bs.length+1:ℕ):ℝ)*v*t) := by
  induction Bs generalizing u D with
  | nil =>
    have huv : u=v := by simpa [weight] using hcost
    exact ⟨D,hD,Eventually.of_forall (fun t N hN =>
      ⟨N,.nil N,by simpa only [List.length_nil,zero_add,pow_one,Nat.cast_one,one_mul,huv] using hN⟩)⟩
  | cons B Bs ih =>
    have hb : 1 < B := hB B (by simp)
    have hb' : (1:ℝ) < B := by exact_mod_cast hb
    have htail : ∀ x∈Bs, 1<x := fun x hx => hB x (by simp [hx])
    let a := v / log B
    let p := u/a
    let m := Bs.length+1
    have hl : 0 < log (B:ℝ) := log_pos hb'
    have ha : 0 < a := div_pos hv hl
    have hp : 0 < p := div_pos hu ha
    have hav : a*log B=v := div_mul_cancel₀ _ hl.ne'
    have hap : a*p=u := by dsimp [p]; field_simp
    have hchild : (2*p)*weight Bs=v^m := by
      have hh : u*(2*log B*weight Bs)=v^m*v := by simpa [weight,pow_succ,m] using hcost
      apply mul_right_cancel₀ hv.ne'
      calc
        2*p*weight Bs*v = (a*p)*(2*log B*weight Bs) := by rw [← hav]; ring
        _ = _ := by rw [hap,hh]
    obtain ⟨C,hC,hrec⟩ := ih htail (u:=2*p) (D:=a+2) (by positivity) (by positivity) hchild
    have hlim : Tendsto (fun t : ℝ => exp (v*t)/t) atTop atTop := by
      simpa only [rpow_one] using tendsto_exp_mul_div_rpow_atTop 1 v hv
    refine ⟨B*C, by positivity, ?_⟩
    filter_upwards [hrec,eventually_ge_atTop (1:ℝ),hlim.eventually (eventually_ge_atTop D)]
      with t rec ht hpoly N hN
    let n := ⌈a*t⌉₊
    let X := exp (p*t^m)
    let b := ⌈X⌉₊
    have ht' : 0<t := by linarith
    have hn : a*t ≤ (n:ℝ) := Nat.le_ceil _
    have hn' : (n:ℝ) ≤ a*t+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hX : 1 ≤ X := one_le_exp (by positivity)
    have hbX : X ≤ (b:ℝ) := Nat.le_ceil _
    have hb1 : 1 ≤ b := by exact_mod_cast hX.trans hbX
    have hsub : ((b-1:ℕ):ℝ) ≤ X := by
      have hh : (b:ℝ) < X+1 := Nat.ceil_lt_add_one (by positivity)
      rw [Nat.cast_sub hb1,Nat.cast_one]
      linarith
    have base : (B:ℝ)^n = exp ((n:ℝ)*log B) := by
      rw [exp_nat_mul,exp_log (by linarith : 0<(B:ℝ))]
    have low : D*t ≤ (B:ℝ)^n := calc
      _ ≤ exp (v*t) := (le_div_iff₀ ht').mp hpoly
      _ = exp ((a*t)*log B) := by rw [← hav]; congr 1; ring
      _ ≤ _ := by rw [base]; gcongr
    have high : (B:ℝ)^n ≤ (B:ℝ)*exp (v*t) := calc
      _ ≤ exp ((a*t+1)*log B) := by rw [base]; gcongr
      _ = _ := by rw [show (a*t+1)*log B=log B+v*t by rw [← hav]; ring,
                          exp_add,exp_log (by linarith : 0<(B:ℝ))]
    have hpack : N ≤ (B*b)^n := by
      have hcore : exp (u*t^(m+1)) ≤ (b:ℝ)^n := calc
        _ = exp ((a*t)*(p*t^m)) := by rw [← hap,pow_succ]; congr 1; ring
        _ ≤ exp ((n:ℝ)*(p*t^m)) := by gcongr
        _ = X^n := exp_nat_mul _ _
        _ ≤ (b:ℝ)^n := by gcongr
      have hval : (N:ℝ) ≤ ((B:ℝ)*b)^n := by
        rw [mul_pow]
        exact hN.trans (mul_le_mul low hcore (exp_pos _).le (by positivity))
      exact_mod_cast hval
    have hs : ((n*(b-1)^2+1:ℕ):ℝ) ≤ (a+2)*t*exp ((2*p)*t^m) := by
      have hsq : X^2=exp ((2*p)*t^m) := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      push_cast
      calc
        _ ≤ (n:ℝ)*X^2+X^2 := add_le_add (by gcongr) (one_le_pow₀ hX)
        _ = ((n:ℝ)+1)*X^2 := by ring
        _ ≤ _ := by rw [← hsq]; gcongr; nlinarith
    obtain ⟨L,hL,hbound⟩ := rec _ hs
    refine ⟨B^n*L,.cons n b hpack hL,?_⟩
    push_cast
    calc
      _ ≤ ((B:ℝ)*exp (v*t))*(C*t*exp ((m:ℝ)*v*t)) :=
        mul_le_mul high hbound (by positivity) (by positivity)
      _ = _ := by
        rw [show (((B::Bs).length:ℝ)+1)*v*t = v*t+(m:ℝ)*v*t by simp [m]; ring,exp_add]
        ring

/-- With the exact coefficient, the last radius range costs a single power
of the parameter t = (log N)^(1/m). -/
theorem eventually_exact_of_stack {Bs : List ℕ} {f : ℕ → ℕ} {K : ℝ}
    (hK : 0<K) (hB : ∀ B∈Bs, 1<B)
    (h : ∀ N L : ℕ, 0<N → RadixStack Bs N L → (N:ℝ) ≤ K*L*f N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (Bs.length+1 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t*exp (m*(weight Bs)^m⁻¹*t)*f N := by
  let m := Bs.length+1
  have hm : 0 < m := by simp [m]
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hw := weight_pos Bs hB
  let v := (weight Bs)^((m:ℝ)⁻¹)
  have hv : 0<v := rpow_pos_of_pos hw _
  have hvpow : v^m=weight Bs := rpow_inv_natCast_pow hw.le hm.ne'
  obtain ⟨C,hC,hs⟩ := stack_at_exact_scale Bs hB (u:=1) (D:=1) zero_lt_one hv zero_lt_one
    (by simpa only [one_mul] using hvpow.symm)
  let t (N : ℕ) := (log N)^((m:ℝ)⁻¹)
  have htend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hmr)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),htend.eventually (eventually_ge_atTop (1:ℝ)),htend.eventually hs]
    with N hN ht hh
  have hNt : (t N)^m=log N := rpow_inv_natCast_pow (log_nonneg (by exact_mod_cast hN)) hm.ne'
  have eqN : exp (1*(t N)^m)=(N:ℝ) := by rw [one_mul,hNt,exp_log (by exact_mod_cast hN : 0<(N:ℝ))]
  obtain ⟨L,hL,hbound⟩ := hh N (by
    rw [show Bs.length+1=m from rfl,eqN,one_mul]
    exact le_mul_of_one_le_left (by positivity) ht)
  change (N:ℝ) ≤ K*C*t N*exp ((m:ℝ)*v*t N)*f N
  calc
    _ ≤ K*L*f N := h N L (by omega) hL
    _ ≤ K*(C*t N*exp ((m:ℝ)*v*t N))*f N := by gcongr
    _ = _ := by ring

end Erdos142MultiAsymptotic
