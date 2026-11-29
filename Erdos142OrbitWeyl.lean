import Mathlib

/-! Complete polynomial character sums by elementary finite differencing. -/
noncomputable section
namespace Erdos142OrbitWeyl
open Finset Polynomial
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

def av (f : ZMod p→ℂ) : ℂ := (∑x,f x)/(p:ℂ)

def complete (P : Polynomial (ZMod p)) : ℂ := av (fun x => ZMod.stdAddChar (P.eval x))

theorem differencing (f : ZMod p→ℂ) :
    ‖av f‖^2≤(∑h:ZMod p,‖av (fun x => f (x+h)*conj (f x))‖)/(p:ℝ) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ident : (∑x,f x)*conj (∑x,f x)=∑h:ZMod p,∑x,f (x+h)*conj (f x) := by
    rw [map_sum,mul_sum,sum_comm (s:=univ (α:=ZMod p)) (t:=univ) (f:=fun h x => f (x+h)*conj (f x))]
    apply sum_congr rfl
    intro x _
    rw [←sum_mul]
    congr 1
    exact (Equiv.sum_comp (Equiv.addLeft x) f).symm
  have limit := norm_sum_le (univ : Finset (ZMod p)) (fun h => ∑x,f (x+h)*conj (f x))
  rw [←ident,norm_mul,Complex.norm_conj] at limit
  simp only [av,norm_div,Complex.norm_natCast,←sum_div]
  field_simp
  nlinarith only [limit]

theorem jensen {H : Type*} [Fintype H] [Nonempty H] (v : H→ℝ) (pos : ∀x,0≤v x) (m : ℕ) :
    ((∑x,v x)/(Fintype.card H:ℝ))^m≤(∑x,(v x)^m)/(Fintype.card H:ℝ) := by
  have hp : (0:ℝ)<Fintype.card H := by exact_mod_cast Fintype.card_pos
  have weight : (∑_x:H,(1/(Fintype.card H:ℝ)))=1 := by simp [hp.ne']
  have h := (convexOn_pow (𝕜:=ℝ) m).map_sum_le (fun _ _ => by positivity : ∀x∈(univ : Finset H),0≤1/(Fintype.card H:ℝ))
    weight (fun x _ => (pos x : v x∈Set.Ici 0))
  simpa [smul_eq_mul,←mul_sum,div_eq_inv_mul] using h

/-- Over a prime field of characteristic greater than the degree, a
nonzero shift lowers a positive degree by exactly one. -/
theorem degree_difference (P : Polynomial (ZMod p)) {d : ℕ} (deg : P.natDegree=d+1)
    (char : d+1<p) {h : ZMod p} (hn : h≠0) : (taylor h P-P).natDegree=d := by
  have pn : P≠0 := by intro z; simp [z] at deg
  have nz : (d+1:ZMod p)≠0 := by
    rw [←Nat.cast_add_one,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) char
  have c : P.coeff (d+1)≠0 := by rw [←deg]; exact leadingCoeff_ne_zero.mpr pn
  have nd := natDegree_hasseDeriv_le P d
  rw [deg] at nd
  have coeff : (taylor h P-P).coeff d=(d+1:ZMod p)*P.coeff (d+1)*h := by
    rw [coeff_sub,taylor_coeff,eval_eq_sum_range' (n:=2) (by omega) h]
    simp [sum_range_succ,hasseDeriv_coeff,Nat.add_comm 1 d,Nat.choose_succ_self_right]
  have qn : (taylor h P-P).coeff d≠0 := by rw [coeff]; exact mul_ne_zero (mul_ne_zero nz c) hn
  have poly_ne : taylor h P-P≠0 := by intro z; simp [z] at qn
  have upper := degree_sub_lt_right (degree_taylor P h) pn (leadingCoeff_taylor h P)
  rw [degree_eq_natDegree poly_ne,degree_eq_natDegree pn,deg] at upper
  exact le_antisymm (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp upper))
    (le_natDegree_of_ne_zero qn)

private theorem linear_zero (P : Polynomial (ZMod p)) (deg : P.natDegree=1) : complete P=0 := by
  have pn : P≠0 := by intro z; simp [z] at deg
  have nz : P.coeff 1≠0 := by rw [←deg]; exact leadingCoeff_ne_zero.mpr pn
  have sum0 : ∑x:ZMod p,ZMod.stdAddChar (P.coeff 1*x)=0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p nz)
  have form (x : ZMod p) : P.eval x=P.coeff 0+P.coeff 1*x := by
    rw [eval_eq_sum_range' (n:=2) (by omega)]
    simp [sum_range_succ]
  simp only [complete,av,form,AddChar.map_add_eq_mul,←mul_sum,sum0,mul_zero,zero_div]

/-- The classical complete Weyl bound after d differencings for a
polynomial of degree d+1. The linear case vanishes exactly. -/
theorem weyl (d : ℕ) (P : Polynomial (ZMod p)) (deg : P.natDegree=d+1)
    (char : d+1<p) : ‖complete P‖^(2^d)≤(d:ℝ)/p := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction d generalizing P with
  | zero => simp [linear_zero P (by simpa using deg)]
  | succ d ih =>
    let Q (h : ZMod p) := taylor h P-P
    let f (x : ZMod p) := ZMod.stdAddChar (P.eval x)
    have eq (h : ZMod p) (x : ZMod p) :
        f (x+h)*conj (f x)=ZMod.stdAddChar ((Q h).eval x) := by
      simp [f,Q,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,taylor_eval,add_comm,mul_comm]
    have diff := differencing f
    simp only [eq] at diff
    change ‖complete P‖^2≤_ at diff
    have hold := jensen (fun h => ‖complete (Q h)‖) (fun h => norm_nonneg _) (2^d)
    rw [ZMod.card] at hold
    have lim (h : ZMod p) : ‖complete (Q h)‖^(2^d)≤(d:ℝ)/p+(if h=0 then 1 else 0) := by
      by_cases h0 : h=0
      · simp [h0,Q,complete,av,ZMod.card]
        positivity
      · rw [ite_eq_right h0,add_zero]
        exact ih _ (degree_difference P deg char h0) (by omega)
    have hs := sum_le_sum (s:=univ) (fun h _ => lim h)
    simp [sum_add_distrib,ZMod.card] at hs
    rw [mul_comm (p:ℝ) ((d:ℝ)/p),div_mul_cancel₀ _ pp.ne'] at hs
    have pow := pow_le_pow_left₀ (sq_nonneg ‖complete P‖) diff (2^d)
    rw [←pow_mul,show 2*2^d=2^(d+1) by rw [pow_succ']] at pow
    apply pow.trans (hold.trans ?_)
    apply (div_le_div_iff_of_pos_right pp).mpr
    push_cast
    linarith

end Erdos142OrbitWeyl
