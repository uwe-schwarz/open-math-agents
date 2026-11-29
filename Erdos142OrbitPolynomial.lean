import Erdos142ApproximateRiesz
import Erdos142OrbitWeyl

/-! Flatness against all fixed-degree polynomial phases under exact
multiplicative symmetry. -/
noncomputable section
namespace Erdos142OrbitPolynomial
open Finset Polynomial Erdos142ApproximateRiesz Erdos142OrbitWeyl
open scoped Classical ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

private def digit (j : Fin 3) : ℤ := if j=0 then 0 else if j=1 then 1 else -1

private theorem char_sum {ι : Type*} (s : Finset ι) (f : ι→ZMod p) :
    ZMod.stdAddChar (∑i∈s,f i)=∏i∈s,ZMod.stdAddChar (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp [hi,ih,AddChar.map_add_eq_mul]

def bias (A : Finset (ZMod p)) (P : Polynomial (ZMod p)) : ℂ :=
  (∑x∈A,ZMod.stdAddChar (P.eval x))/(A.card:ℂ)

/-- Degree d+1 costs the characteristic restriction d+1<p and the
d-fold Weyl error. The conclusion holds simultaneously for all nonconstant
polynomials of the prescribed degree. -/
theorem mixed {h n d : ℕ} (A : Finset (ZMod p)) (ha : A.Nonempty) (P : Polynomial (ZMod p))
    (deg : P.natDegree=d+1) (char : d+1<p) {g : ZMod p} (hh : 0<h)
    (hg : IsPrimitiveRoot g h) (stable : A.image (g*·)=A)
    (hn : n≤(h/h.gcd (d+1)).totient) (large : n^(h/h.gcd (d+1)).totient<p)
    (tol : d*2^(n*2^d)≤p) :
    (n:ℝ)*‖bias A P‖^2≤4*Real.log (2*(p:ℝ)/A.card) := by
  let v (i : Fin n) := g^i.val
  let T (i : Fin n) := P.comp (C (v i)*X)
  let φ (i : Fin n) (x : ZMod p) := ZMod.stdAddChar ((T i).eval x)
  let b := bias A P
  have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have gp := (hg.isUnit hh.ne').ne_zero
  have vp (i : Fin n) : v i≠0 := pow_ne_zero _ gp
  have tp (i : Fin n) : (T i).natDegree=d+1 := by simp [T,natDegree_comp,natDegree_C_mul_X _ (vp i),deg]
  have c (i : Fin n) : (T i).coeff (d+1)=P.leadingCoeff*(g^(d+1))^i.val := by
    have e := coeff_comp_degree_mul_degree (p:=P) (q:=C (v i)*X) (by simp [natDegree_C_mul_X _ (vp i)])
    rw [natDegree_C_mul_X _ (vp i),mul_one,deg,leadingCoeff_C_mul_X] at e
    simpa only [T,v,←pow_mul,Nat.mul_comm i.val (d+1)] using e
  have unit (i : Fin n) (x : ZMod p) : ‖φ i x‖=1 := by dsimp only [φ]; exact AddChar.norm_apply _ _
  have img (i : ℕ) : A.image (g^i*·)=A := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show A.image (g^(i+1)*·)=(A.image (g^i*·)).image (g*·) by
        rw [image_image]
        apply image_congr
        intro x _
        rw [pow_succ']
        exact mul_assoc _ _ _,ih,stable]
  have common (i : Fin n) : (∑x∈A,φ i x)=b*A.card := by
    change (∑x∈A,φ i x)=bias A P*A.card
    rw [bias,div_mul_cancel₀ _ (by exact_mod_cast ha.card_pos.ne')]
    conv_rhs => rw [←img i.val]
    rw [sum_image (fun a _ b _ e => mul_left_cancel₀ (vp i) e)]
    simp [φ,T,v,eval_comp]
  have bn : ‖b‖≤1 := by
    dsimp only [b,bias]
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_one ap).mpr
    have e (x : ZMod p) : ‖ZMod.stdAddChar (P.eval x)‖=1 := AddChar.norm_apply _ _
    exact (norm_sum_le ..).trans (by simp [e])
  have power_prim := hg.pow_div_gcd (d+1) (Nat.gcd_pos_of_pos_left _ hh).ne'
  have op : 0<h/h.gcd (d+1) := Nat.div_pos (Nat.gcd_le_left _ hh) (Nat.gcd_pos_of_pos_left _ hh)
  have small (w : Fin n→Fin 3) (wn : w≠0) : ‖mean (joint φ w)‖≤1/(2:ℝ)^n := by
    let Q := ∑i:Fin n,C (digit (w i):ZMod p)*T i
    have nonzero : (∑i:Fin n,(digit (w i):ZMod p)*(g^(d+1))^i.val)≠0 := by
      intro eq
      have z := Erdos142OrbitIndependence.bounded_independent op power_prim hn (K:=1) (by simpa using large)
        (fun i => digit (w i)) (fun i => by generalize w i=j; fin_cases j <;> decide) eq
      apply wn
      funext i
      have zi := z i
      change w i=0
      generalize e : w i=j at zi ⊢
      fin_cases j <;> simp [digit] at zi ⊢
    have qtop : Q.coeff (d+1)≠0 := by
      dsimp only [Q]
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul,c,show ∀i:Fin n,(digit (w i):ZMod p)*(P.leadingCoeff*(g^(d+1))^i.val)=
        P.leadingCoeff*((digit (w i):ZMod p)*(g^(d+1))^i.val) by intro i; ring,←mul_sum]
      apply mul_ne_zero _ nonzero
      apply leadingCoeff_ne_zero.mpr
      intro e
      simp [e] at deg
    have qdeg : Q.natDegree=d+1 := le_antisymm (natDegree_sum_le_of_forall_le univ _
      (fun i _ => (natDegree_C_mul_le _ _).trans (tp i).le)) (le_natDegree_of_ne_zero qtop)
    have ev (x : ZMod p) : joint φ w x=ZMod.stdAddChar (Q.eval x) := by
      dsimp only [Q,joint]
      rw [eval_finsetSum,char_sum]
      apply prod_congr rfl
      intro i _
      rw [eval_mul,eval_C]
      generalize w i=j
      fin_cases j <;> simp [signPhase,φ,digit,AddChar.map_neg_eq_conj]
    have bd := weyl d Q qdeg char
    have eq : mean (joint φ w)=complete Q := by simp only [mean,complete,av,ev,ZMod.card]
    rw [eq]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by positivity : 2^d≠0)).mp
    apply bd.trans
    rw [div_pow,one_pow,←pow_mul]
    apply (div_le_div_iff₀ pp (by positivity)).mpr
    simpa using (show (d:ℝ)*2^(n*2^d)≤(p:ℝ) by exact_mod_cast tol)
  simpa only [ZMod.card] using flat φ unit A ha b bn common small

end Erdos142OrbitPolynomial
