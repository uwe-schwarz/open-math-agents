import Erdos142SlabResult

/-! A six-variable equation sufficient for excluding quartic trajectories on seven samples. -/

noncomputable section
namespace Erdos142QuarticEquation
open Finset Polynomial Erdos142FlexibleRadix Erdos142SignedScale Erdos142SlabResult

/-- Every solution of the translation-invariant equation in the set is constant. -/
def Free (A : Finset ℕ) : Prop :=
  ∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ d∈A, ∀ e∈A, ∀ f∈A,
    9*a+10*b+c=2*d+15*e+3*f → a=d ∧ b=d ∧ c=d ∧ e=d ∧ f=d

theorem quartic_stencil (p : ℝ[X]) (hp : p.natDegree≤4) :
    9*p.eval 1 + 10*p.eval 3 + p.eval 6 = 2*p.eval 0 + 15*p.eval 2 + 3*p.eval 5 := by
  simp only [eval_eq_sum_range' (n:=5) (by omega : p.natDegree<5), sum_range_succ, sum_range_zero]
  ring

/-- The six evaluations cover enough nodes to determine any polynomial of degree four. -/
theorem admits {k : ℕ} (hk : 7≤k) {A : Finset ℕ} (hA : Free A) : Admits k 4 0 A := by
  rintro z ⟨p,q,hp,hq,he⟩ hz
  have zero : q=0 := by simpa using hq
  simp only [zero,eval_zero,mul_zero,add_zero] at he
  have heq : 9*z 1+10*z 3+z 6=2*z 0+15*z 2+3*z 5 := by
    have h := quartic_stencil p hp
    exact_mod_cast (show 9*(z 1:ℝ)+10*z 3+z 6=2*z 0+15*z 2+3*z 5 by
      simpa only [he 0 (by omega),he 1 (by omega),he 2 (by omega),
        he 3 (by omega),he 5 (by omega),he 6 (by omega),Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h)
  obtain ⟨h1,h3,_,h2,h5⟩ := hA _ (hz 1 (by omega)) _ (hz 3 (by omega)) _ (hz 6 (by omega))
    _ (hz 0 (by omega)) _ (hz 2 (by omega)) _ (hz 5 (by omega)) heq
  let nodes : Fin 5 → ℕ := ![0,1,2,3,5]
  have hnodes (i : Fin 5) : z (nodes i)=z 0 := by
    fin_cases i <;> simp_all [nodes]
  let g := p-C (z 0:ℝ)
  have hg : g.natDegree≤4 := (natDegree_sub_le _ _).trans (max_le hp (by simp))
  have hg0 : g=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f:=fun i : Fin 5 => (nodes i:ℝ))
    · have inj : Function.Injective nodes := by decide
      intro i j hij
      change (nodes i : ℝ) = (nodes j : ℝ) at hij
      exact inj (by exact_mod_cast hij)
    · intro i
      have small : nodes i<7 := by fin_cases i <;> decide
      have val := he (nodes i) (by omega)
      simp only [g,eval_sub,eval_C,←val,hnodes,sub_self]
    · simpa using (show g.natDegree<5 by omega)
  have hpoly : p=C (z 0:ℝ) := sub_eq_zero.mp hg0
  change ∀ j<k, z j=z 0
  intro j hj
  have h := he j hj
  rw [hpoly,eval_C] at h
  exact_mod_cast h

/-- Two digit layers above a solution-free set give an extremal-number bound
at the scale with two additional powers. -/
theorem bound_of_scale {k m : ℕ} (hk : 7≤k) (hm : 0 < m) {I w : ℝ} (hw : 0 < w)
    (base : Scale Free m I w) :
    Bound k (m+2) (-I) (2*Real.log (9/5)* (2*Real.log 4*w)) := by
  have quartic : Scale (Admits k 4 0) m I w := by
    intro u v D hu hv hD eq
    obtain ⟨C,hC,ev⟩ := base u v D hu hv hD eq
    refine ⟨C,hC,?_⟩
    filter_upwards [ev] with t ht N hN hs
    obtain ⟨A,sub,good,size⟩ := ht N hN hs
    exact ⟨A,sub,admits hk good,size⟩
  have step := packing_step (k:=k) (D:=2) (s:=0) (a:=0) (by decide) (by decide)
    (by simpa [samples] using (show 5≤k by omega))
  rw [radix_plain 2 (by decide)] at step
  change Erdos142StackCounting.Step (Admits k 2 0) (Admits k 4 0) 4 at step
  have quad := Erdos142SignedScale.lift hm (by norm_num : (1:ℝ)<4)
    (Erdos142RealLayers.integer_transfer (by decide : 1<4) step) quartic
  have outer := Erdos142SignedScale.lift (by omega : 0 < m+1) (by norm_num : (1:ℝ)<9/5)
    (masked_transfer (k:=k) (by omega)) quad
  have ww : 0 < 2*Real.log (9/5)*(2*Real.log 4*w) := by
    have h1 := Real.log_pos (by norm_num : (1:ℝ)<9/5)
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<4)
    positivity
  exact Erdos142SlabResult.bound_of_scale (by omega : 0 < m+2) ww (by simpa using outer)

/-- A conventional Behrend-type estimate for the explicit equation gives
a fourth-root lower bound at each length at least seven. -/
theorem fourth_root {k : ℕ} (hk : 7≤k) {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (base : ∀ N : ℕ, 0<N → ∃ A : Finset ℕ, A⊆range N ∧ Free A ∧
      (N:ℝ)≤C*Real.exp (c*Real.sqrt (Real.log N))*A.card) :
    Bound k 4 0 (2*Real.log (9/5)*(2*Real.log 4*c^2)) := by
  have sc : Scale Free 2 0 (c^2) := by
    intro u v d hu hv _ huv
    have grow : Filter.Tendsto (fun t : ℝ => Real.exp (u*t)/t) Filter.atTop Filter.atTop := by
      simpa only [Real.rpow_one] using tendsto_exp_mul_div_rpow_atTop (1:ℝ) u hu
    refine ⟨C,hC,?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ),grow.eventually (Filter.eventually_ge_atTop d)]
      with t ht hdt N hN hsize
    have ht0 : 0<t := by linarith
    have hn : 1≤(N:ℝ) := by exact_mod_cast hN
    have hlog := Real.log_nonneg hn
    have hpow : t≤t^2 := by nlinarith [mul_nonneg (by linarith : 0≤t-1) ht0.le]
    have ds : d*t≤Real.exp (u*t^2) :=
      ((le_div_iff₀ ht0).mp hdt).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hu.le))
    have nexp : (N:ℝ)≤Real.exp (2*(u*t^2)) := by
      rw [two_mul,Real.exp_add]
      exact hsize.trans (mul_le_mul_of_nonneg_right ds (Real.exp_pos _).le)
    have lelog : Real.log N≤2*(u*t^2) :=
      (Real.log_le_iff_le_exp (by positivity : 0<(N:ℝ))).mpr nexp
    have lhs : c*Real.sqrt (Real.log N)≤2*v*t := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      calc
        (c*Real.sqrt (Real.log N))^2 = c^2*Real.log N := by rw [mul_pow,Real.sq_sqrt hlog]
        _ ≤ c^2*(2*(u*t^2)) := mul_le_mul_of_nonneg_left lelog (sq_nonneg _)
        _ ≤ (2*v*t)^2 := by
          rw [show c^2*(2*(u*t^2))=2*(u*c^2)*t^2 by ring,huv]
          nlinarith only [sq_nonneg (v*t)]
    obtain ⟨A,sub,free,card⟩ := base N hN
    refine ⟨A,sub,free,?_⟩
    simp only [Real.rpow_zero,mul_one,Nat.cast_ofNat]
    exact card.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr lhs) hC.le) (by positivity))
  simpa using bound_of_scale hk (by decide : 0<2) (sq_pos_of_pos hc) sc

end Erdos142QuarticEquation
