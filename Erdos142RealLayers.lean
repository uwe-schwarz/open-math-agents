import Erdos142StackCounting

/-! Composition of quadratic packing layers with real-valued density losses.
Each layer may require a lower threshold on digit width. The scale estimate
is uniform over its entire input interval, so successive layers may use
different families of Chinese-remainder moduli. -/

namespace Erdos142RealLayers

open Finset Real Filter

/-- Finite transfer from an energy set to a set in the original interval. -/
def Transfer (P Q : Finset ℕ → Prop) (B : ℝ) (H J : ℕ) : Prop :=
  ∃ F : ℝ, 0<F ∧ ∀ᶠ b : ℕ in atTop, ∀ n N : ℕ, n^2≤b → 0<N → N≤b^n →
    ∃ K : ℕ, 0<K ∧ K≤H*n*b^2+1 ∧ ∀ S : Finset ℕ, S⊆range K → Q S →
      ∃ A : Finset ℕ, A⊆range N ∧ P A ∧
        (N:ℝ)*S.card ≤ F*((n+1:ℕ):ℝ)^J*K*B^n*A.card

/-- Uniform estimates with a multiplicative function of the continuous scale. -/
def ScaleWith (P : Finset ℕ → Prop) (m : ℕ) (g : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ u v D : ℝ, 0<u → 0<v → 0<D → u*w=v^m →
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, 0<N →
      (N:ℝ)≤D*t*exp (u*t^m) → ∃ A : Finset ℕ, A⊆range N ∧ P A ∧
        (N:ℝ)≤C*g t*exp ((m:ℝ)*v*t)*A.card

/-- Natural powers specialize the multiplicative scale estimate. -/
abbrev Scale (P : Finset ℕ → Prop) (m J : ℕ) (w : ℝ) : Prop :=
  ScaleWith P m (fun t => t^J) w

theorem singleton_scale {P : Finset ℕ → Prop} (h : P {0}) : Scale P 1 1 1 := by
  intro u v D hu hv hD huv
  have he : u=v := by simpa using huv
  exact ⟨D,hD,Eventually.of_forall (fun t N hN hsize =>
    ⟨{0},by simpa using hN,h,by simpa [he] using hsize⟩)⟩

theorem integer_transfer {P Q : Finset ℕ → Prop} {B : ℕ} (hB : 1<B)
    (h : Erdos142StackCounting.Step P Q B) : Transfer P Q B 1 0 := by
  refine ⟨4,by norm_num,Eventually.of_forall ?_⟩
  intro b n N _ hN hfit
  let K := n*(b-1)^2+1
  have hbase : b≤B*b := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨K,Nat.zero_lt_succ _,?_,?_⟩
  · simp only [K,one_mul]
    gcongr
    omega
  · intro S hS hQ
    obtain ⟨A,ha,hp,hs⟩ := h n b N hN (hfit.trans (Nat.pow_le_pow_left hbase n)) S hS hQ
    refine ⟨A,ha,hp,?_⟩
    simpa only [pow_zero,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using
      (show (N:ℝ)*S.card≤4*(B:ℝ)^n*K*A.card by exact_mod_cast hs)

/-- One choice of dimension and radix that works for every input in the scale
window, including any fixed multiplicative headroom and minimum radix. -/
theorem layer_parameters {m : ℕ} (hm : 0 < m) {a p D : ℝ}
    (ha : 0<a) (hp : 0<p) (_hD : 0<D) (b₀ : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, (N:ℝ)≤D*t*exp ((a*p)*t^(m+1)) →
      ∃ n b : ℕ, a*t≤(n:ℝ) ∧ (n:ℝ)≤a*t+1 ∧ b₀≤b ∧ n^2≤b ∧ N≤b^n ∧
        (b:ℝ)≤4*exp (p*t^m) := by
  have growth : Tendsto (fun t : ℝ => exp (p*t)/t^2) atTop atTop := by
    simpa only [rpow_natCast] using tendsto_exp_mul_div_rpow_atTop (2:ℕ) p hp
  have headroom : Tendsto (fun t : ℝ => exp ((a*log 2)*t)/t) atTop atTop := by
    simpa only [rpow_one] using tendsto_exp_mul_div_rpow_atTop 1 (a*log 2) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    growth.eventually (eventually_ge_atTop ((a+1)^2+b₀)),
    headroom.eventually (eventually_ge_atTop D)] with t ht hg hroom N hsize
  have ht0 : 0<t := by linarith
  let n := ⌈a*t⌉₊
  let X := exp (p*t^m)
  let b := 2*⌈X⌉₊
  have hn : a*t ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ)≤a*t+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnb : (n:ℝ)≤(a+1)*t := by linarith
  have hX : 1≤X := one_le_exp (by positivity)
  have hceil : X≤(⌈X⌉₊:ℝ) := Nat.le_ceil _
  have hceil' : (⌈X⌉₊:ℝ)<X+1 := Nat.ceil_lt_add_one (by positivity)
  have hbX : 2*X≤(b:ℝ) := by simp only [b,Nat.cast_mul,Nat.cast_ofNat]; linarith
  have hbu : (b:ℝ)≤4*X := by simp only [b,Nat.cast_mul,Nat.cast_ofNat]; linarith
  have hTm : t≤t^m := le_self_pow₀ ht hm.ne'
  have hex : exp (p*t) ≤ X := by dsimp [X]; gcongr
  have g : ((a+1)^2+b₀)*t^2 ≤ exp (p*t) :=
    (le_div_iff₀ (sq_pos_of_pos ht0)).mp hg
  have hxb : X≤(b:ℝ) := by linarith
  have large : (b₀:ℝ) ≤ (b:ℝ) := calc
    _ ≤ (a+1)^2+b₀ := le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
    _ ≤ _ := g.trans (hex.trans hxb)
  have sq : (n:ℝ)^2 ≤ (b:ℝ) := calc
    _ ≤ ((a+1)*t)^2 := by gcongr
    _ ≤ ((a+1)^2+b₀)*t^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    _ ≤ _ := g.trans (hex.trans hxb)
  have fit : (N:ℝ)≤(b:ℝ)^n := by
    have room : D*t≤(2:ℝ)^n := calc
      _ ≤ exp ((a*log 2)*t) := (le_div_iff₀ ht0).mp hroom
      _ = exp ((a*t)*log 2) := by congr 1; ring
      _ ≤ exp ((n:ℝ)*log 2) := by gcongr
      _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    have core : exp ((a*p)*t^(m+1))≤X^n := calc
      _ = exp ((a*t)*(p*t^m)) := by rw [pow_succ]; congr 1; ring
      _ ≤ exp ((n:ℝ)*(p*t^m)) := by gcongr
      _ = _ := exp_nat_mul _ _
    calc
      _ ≤ _ := hsize
      _ ≤ (2:ℝ)^n*X^n := mul_le_mul room core (exp_pos _).le (by positivity)
      _ ≤ _ := by rw [← mul_pow]; gcongr
  exact ⟨n,b,hn,hn',by exact_mod_cast large,by exact_mod_cast sq,by exact_mod_cast fit,hbu⟩

/-- The density loss contributes 2 log B to the product in the leading
coefficient. Tag pigeonholes add their dimension power J to the prefactor. -/
theorem lift_with {P Q : Finset ℕ → Prop} {m J H : ℕ} {B w : ℝ} {g : ℝ → ℝ}
    (hm : 0 < m) (hB : 1<B) (h : Transfer P Q B H J) (inner : ScaleWith Q m g w)
    (hg : ∀ᶠ t : ℝ in atTop, 0≤g t) :
    ScaleWith P (m+1) (fun t => t^J*g t) (2*log B*w) := by
  intro u v D hu hv hD hcost
  obtain ⟨F,hF,htransfer⟩ := h
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp htransfer
  let a := v/log B
  let p := u/a
  have hl := log_pos hB
  have ha : 0<a := div_pos hv hl
  have hp : 0<p := div_pos hu ha
  have hav : a*log B=v := div_mul_cancel₀ _ hl.ne'
  have hap : a*p=u := by dsimp [p]; field_simp
  have child : 2*p*w=v^m := by
    apply mul_right_cancel₀ hv.ne'
    calc
      _ = (a*p)*(2*log B*w) := by rw [← hav]; ring
      _ = _ := by rw [hap,hcost,pow_succ]
  let D' := 16*(H:ℝ)*(a+1)+1
  have hD' : 0<D' := by dsimp [D']; positivity
  obtain ⟨C,hC,hrec⟩ := inner (2*p) v D' (by positivity) hv hD' child
  refine ⟨F*(a+2)^J*B*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hg,hrec, layer_parameters hm ha hp hD b₀]
    with t ht hgt rec params N hN hsize
  obtain ⟨n,b,_,hn',large,sq,fit,hbu⟩ := params N (by simpa [hap] using hsize)
  let X := exp (p*t^m)
  have hX : 1≤X := one_le_exp (by positivity)
  have hnb : (n:ℝ)≤(a+1)*t := by linarith
  have hn1 : ((n+1:ℕ):ℝ)≤(a+2)*t := by push_cast; linarith
  have high : B^n ≤ B*exp (v*t) := calc
    _ = exp ((n:ℝ)*log B) := by rw [exp_nat_mul,exp_log (by linarith)]
    _ ≤ exp ((a*t+1)*log B) := by gcongr
    _ = _ := by rw [show (a*t+1)*log B=log B+v*t by rw [← hav]; ring,
      exp_add,exp_log (by linarith)]
  have hsq : X^2=exp ((2*p)*t^m) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have input : ((H*n*b^2+1:ℕ):ℝ) ≤ D'*t*exp ((2*p)*t^m) := by
    push_cast
    rw [← hsq]
    calc
      _ ≤ H*((a+1)*t)*(4*X)^2+t*X^2 := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hX)
      _ = _ := by dsimp [D']; ring
  obtain ⟨K,hK,hK',step⟩ := hb₀ b large n N sq hN fit
  obtain ⟨S,hS,hQ,hinner⟩ := rec K hK ((by exact_mod_cast hK' : (K:ℝ)≤_).trans input)
  obtain ⟨A,hA,hP,hs⟩ := step S hS hQ
  refine ⟨A,hA,hP,?_⟩
  apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ (by exact_mod_cast hK)
  calc
    (K:ℝ)*N ≤ (C*g t*exp ((m:ℝ)*v*t)*S.card)*N := by gcongr
    _ = (C*g t*exp ((m:ℝ)*v*t))*(N*S.card) := by ring
    _ ≤ (C*g t*exp ((m:ℝ)*v*t))*(F*((n+1:ℕ):ℝ)^J*K*B^n*A.card) := by gcongr
    _ ≤ (C*g t*exp ((m:ℝ)*v*t))*(F*((a+2)*t)^J*K*(B*exp (v*t))*A.card) := by gcongr
    _ = _ := by
      rw [show ((m+1:ℕ):ℝ)*v*t=v*t+(m:ℝ)*v*t by push_cast; ring,exp_add,mul_pow]
      ring

/-- Specialization to integral tag powers. -/
theorem lift {P Q : Finset ℕ → Prop} {m I J H : ℕ} {B w : ℝ}
    (hm : 0 < m) (hB : 1<B) (h : Transfer P Q B H J) (inner : Scale Q m I w) :
    Scale P (m+1) (J+I) (2*log B*w) := by
  have hnon : ∀ᶠ t : ℝ in atTop, 0≤t^I := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using pow_nonneg ht I
  simpa only [Scale,pow_add] using lift_with hm hB h inner hnon

/-- Evaluate a uniform packing bound at the original integer input. -/
theorem endpoint_with {P : Finset ℕ → Prop} {m : ℕ} {g : ℝ → ℝ} {w : ℝ} (hm : 0 < m) (hw : 0<w)
    (s : ScaleWith P m g w) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((m:ℝ)⁻¹)
      ∃ A : Finset ℕ, A⊆range N ∧ P A ∧
        (N:ℝ)≤C*g t*exp ((m:ℝ)*w^((m:ℝ)⁻¹)*t)*A.card := by
  let v := w^((m:ℝ)⁻¹)
  have hv : 0<v := rpow_pos_of_pos hw _
  obtain ⟨C,hC,hrec⟩ := s 1 v 1 zero_lt_one hv zero_lt_one
    (by simpa only [one_mul] using (rpow_inv_natCast_pow hw.le hm.ne').symm)
  let t (N : ℕ) := (log N)^((m:ℝ)⁻¹)
  have htend : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0<(m:ℝ)⁻¹)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),htend.eventually (eventually_ge_atTop (1:ℝ)),
    htend.eventually hrec] with N hN ht hh
  have hNt : (t N)^m=log N := rpow_inv_natCast_pow (log_nonneg (by exact_mod_cast hN)) hm.ne'
  exact hh N hN (by rw [one_mul,one_mul,hNt,exp_log (by exact_mod_cast hN : 0<(N:ℝ))]
                    exact le_mul_of_one_le_left (Nat.cast_nonneg _) ht)

/-- Evaluate a uniform packing bound at the original integer input. -/
theorem endpoint {P : Finset ℕ → Prop} {m J : ℕ} {w : ℝ} (hm : 0 < m) (hw : 0<w)
    (s : Scale P m J w) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let t := (log N)^((m:ℝ)⁻¹)
      ∃ A : Finset ℕ, A⊆range N ∧ P A ∧
        (N:ℝ)≤C*t^J*exp ((m:ℝ)*w^((m:ℝ)⁻¹)*t)*A.card := endpoint_with hm hw s

end Erdos142RealLayers
