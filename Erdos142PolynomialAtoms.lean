import Erdos142PolynomialFlats
import Erdos142QuadraticSlices
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Relative arithmetic-progression estimates on fibers of bounded-degree digit polynomials. -/

noncomputable section
namespace Erdos142PolynomialFlats
open Finset MvPolynomial Module Erdos142DigitLines Erdos142General

variable {q D s r k M : ℕ} [Fact q.Prime]

/-- Every ordinary polynomial of degree at most s has a homogeneous s-linear representation
on the affine chart with final coordinate one, in every characteristic. -/
theorem represents (P : MvPolynomial (Fin D) (ZMod q)) (degree : P.totalDegree ≤ s) :
    ∃ T : Tensor q s ((Fin D → ZMod q) × ZMod q), ∀ x, value T x = eval x P := by
  classical
  let Rep (p : MvPolynomial (Fin D) (ZMod q)) := ∀ n : ℕ, p.totalDegree ≤ n →
    ∃ T : Tensor q n ((Fin D → ZMod q) × ZMod q), ∀ x, value T x = eval x p
  have constant (c : ZMod q) : Rep (C c) := by
    intro n _
    let l := LinearMap.snd (ZMod q) (Fin D → ZMod q) (ZMod q)
    refine ⟨(MultilinearMap.mkPiRing (ZMod q) (Fin n) c).compLinearMap (fun _ => l), fun x => ?_⟩
    simp [value, l, MultilinearMap.mkPiRing_apply]
  have multiply (p : MvPolynomial (Fin D) (ZMod q)) (j : Fin D) (rep : Rep p) : Rep (p*X j) := by
    by_cases nz : p = 0
    · simpa [nz] using constant 0
    intro n hn
    rw [totalDegree_mul_of_isDomain nz (X_ne_zero j), totalDegree_X] at hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨T,hT⟩ := rep n (by omega)
      let l := (LinearMap.proj j : (Fin D → ZMod q) →ₗ[ZMod q] ZMod q).comp
        (LinearMap.fst (ZMod q) (Fin D → ZMod q) (ZMod q))
      refine ⟨(l.smulRight T).uncurryLeft, fun x => ?_⟩
      change x j * value T x = _
      rw [hT, map_mul, eval_X, mul_comm]
  have monomial_rep (a : Fin D →₀ ℕ) (b : ZMod q) : Rep (monomial a b) :=
    induction_on_monomial constant multiply a b
  have piece (u : {a // a∈P.support}) : ∃ T : Tensor q s ((Fin D → ZMod q) × ZMod q),
      ∀ x, value T x = eval x (monomial u.val (P.coeff u.val)) :=
    monomial_rep _ _ s ((totalDegree_monomial_le _ _).trans ((le_totalDegree u.property).trans degree))
  choose T hT using piece
  refine ⟨∑ u, T u, fun x => ?_⟩
  change (∑ u, T u) (fun _ => (x,1)) = eval x P
  rw [sum_apply]
  trans ∑ u : P.support, eval x (monomial u.val (P.coeff u.val))
  · exact sum_congr rfl (fun u _ => hT u x)
  · rw [Finset.sum_coe_sort P.support (fun a => eval x (monomial a (P.coeff a))), ←map_sum, P.support_sum_monomial_coeff]

/-- Simultaneously partition the ordinary polynomial level sets, including small characteristic. -/
theorem polynomial_partition {t : ℕ} (P : Fin r → MvPolynomial (Fin D) (ZMod q))
    (degrees : ∀ i, (P i).totalDegree ≤ s) (hd : cutoff r t s ≤ D) :
    ∃ dir : (Fin D → ZMod q) → Submodule (ZMod q) (Fin D → ZMod q), ∀ x,
      t ≤ finrank (ZMod q) (dir x) ∧ ∀ y, y-x∈dir x →
        dir y=dir x ∧ ∀ i, eval y (P i)=eval x (P i) := by
  choose T hT using fun i => represents (P i) (degrees i)
  obtain ⟨dir,prop⟩ := flat_partition s T (by simpa using hd : cutoff r t s ≤ finrank (ZMod q) (Fin D → ZMod q))
  refine ⟨dir, fun x => ⟨(prop x).1,fun y hy => ?_⟩⟩
  simpa only [hT] using (prop x).2 y hy

/-- The digit vectors on the requested simultaneous polynomial level. -/
def atom (P : Fin r → MvPolynomial (Fin D) (ZMod q)) (c : Fin r → ZMod q) :
    Finset (Fin D → ZMod q) := by classical exact univ.filter (fun x => ∀ i, eval x (P i)=c i)

/-- Count along one short nonzero digit direction in each member of the affine partition. -/
theorem integer_atom {t H : ℕ} (P : Fin r → MvPolynomial (Fin D) (ZMod q)) (c : Fin r → ZMod q)
    (degrees : ∀ i, (P i).totalDegree ≤ s) (hd : cutoff r t s ≤ D)
    (hs : q^(D-t) < (H+1)^D) (hH : H<q) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    q*M*((atom P c).filter (fun x => digit x∈A)).card ≤
      Erdos142General.r k M*(q+M*(D*(2*H)))*(atom P c).card := by
  classical
  obtain ⟨dir, prop⟩ := polynomial_partition P degrees hd
  let X := atom P c
  let label (x : Fin D → ZMod q) := univ.filter (fun y => y-x∈dir x)
  have same (x y : Fin D → ZMod q) (h : y-x ∈ dir x) : label y=label x := by
    ext z
    simp only [label, mem_filter, mem_univ, true_and, ((prop x).2 y h).1]
    rw [show z-x=(z-y)+(y-x) by abel, (dir x).add_mem_iff_left h]
  let S (z : Finset (Fin D → ZMod q)) := X.filter (fun x => label x=z)
  have count (z) : q*M*((S z).filter (fun x => digit x ∈ A)).card ≤
      Erdos142General.r k M*(q+M*(D*(2*H)))*(S z).card := by
    by_cases nz : (S z).Nonempty
    · obtain ⟨x,hx⟩ := nz
      have hsize := (Nat.pow_le_pow_right (Fact.out : q.Prime).pos
        (Nat.sub_le_sub_left (prop x).1 D)).trans_lt hs
      obtain ⟨v,nv,bound,hv⟩ := Erdos142QuadraticAtoms.short_vector (dir x) H hsize hH
      apply flat hH hk nv bound (S z) _ hf
      intro y hy a
      obtain ⟨hyX,hyz⟩ := mem_filter.mp hy
      have hsame : label y = label x := hyz.trans (mem_filter.mp hx).2.symm
      have hyy : y∈label y := by simp [label]
      have hyx : y-x ∈ dir x := (mem_filter.mp (hsame ▸ hyy : y∈label x)).2
      have hyDir := ((prop x).2 y hyx).1
      have st : y+a • vector (q:=q) v-y ∈ dir y := by
        rw [add_sub_cancel_left, hyDir]
        exact (dir x).smul_mem a hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩,(same _ _ st).trans hyz⟩
      exact (((prop y).2 _ st).2 i).trans ((mem_filter.mp hyX).2 i)
    · simp [not_nonempty_iff_eq_empty.mp nz]
  have left : (∑ z, ((S z).filter (fun x => digit x∈A)).card) =
      (X.filter (fun x => digit x∈A)).card := by
    rw [card_eq_sum_card_fiberwise (s:=X.filter (fun x => digit x∈A)) (t:=univ) (f:=label) (by simp)]
    apply sum_congr rfl
    intro z _
    congr 1
    ext y
    simp only [S,mem_filter]
    tauto
  have right : (∑ z,(S z).card) = X.card :=
    (card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=label) (by simp)).symm
  simpa only [←Finset.mul_sum, left, right] using sum_le_sum (s:=univ) (fun z _ => count z)

/-- Restricting the highest digit leaves the degree bound intact. -/
private theorem slice_polynomial (P : MvPolynomial (Fin (D+1)) (ZMod q)) (hp : P.totalDegree ≤ s)
    (z : ZMod q) : ∃ Q : MvPolynomial (Fin D) (ZMod q), Q.totalDegree ≤ s ∧
      ∀ x : Fin D → ZMod q, eval x Q = eval (Fin.snoc x z) P := by
  classical
  obtain ⟨T,hT⟩ := represents P hp
  let a : (Fin (D+1) → ZMod q) × ZMod q := (Fin.snoc (0 : Fin D → ZMod q) z,1)
  let b (j : Fin D) : (Fin (D+1) → ZMod q) × ZMod q := (Pi.single j.castSucc 1,0)
  refine ⟨tensorPoly T (fun _ => a) (fun _ => b), tensorPoly_degree .., fun x => ?_⟩
  rw [tensorPoly_eval, ←hT]
  apply congrArg T
  funext _
  apply Prod.ext
  · funext i
    induction i using Fin.lastCases with
    | last => simp [a,b,Prod.fst_sum, Finset.sum_apply]
    | cast i => simp [a,b,Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [a,b,Prod.snd_sum]

private def UniformAt (q d r s k a b : ℕ) [Fact q.Prime] : Prop :=
  ∀ (P : Fin r → MvPolynomial (Fin d) (ZMod q)) (c : Fin r → ZMod q),
    (∀ i, (P i).totalDegree ≤ s) → ∀ A : Finset ℕ, APFree k A →
      a*((atom P c).filter (fun x => digit x∈A)).card ≤ b*(atom P c).card

private theorem uniform_succ {d a b : ℕ} (run : UniformAt q d r s k a b) :
    UniformAt q (d+1) r s k a b := by
  classical
  intro P c hp A hf
  have slice (z : ZMod q) :
      a*(univ.filter (fun x : Fin d → ZMod q => (∀ i, eval (Fin.snoc x z) (P i)=c i) ∧ digit (Fin.snoc x z)∈A)).card ≤
      b*(univ.filter (fun x : Fin d → ZMod q => ∀ i, eval (Fin.snoc x z) (P i)=c i)).card := by
    choose Q hQ valueQ using fun i => slice_polynomial (P i) (hp i) z
    let shift := z.val*q^d
    let A' := (univ.image (@digit q d)).filter (fun n => n+shift∈A)
    have free : APFree k A' := by
      intro n h terms
      apply hf (n+shift) h
      intro j hj
      simpa only [add_right_comm n shift] using (mem_filter.mp (terms j hj)).2
    have ha (x : Fin d → ZMod q) : digit x ∈ A' ↔ digit (Fin.snoc x z) ∈ A := by
      simp [A', Erdos142QuadraticAtoms.digit_snoc, shift, mem_image_of_mem _ (mem_univ x)]
    have h := run Q c hQ A' free
    simpa only [atom, filter_filter, ha, valueQ] using h
  have sum := sum_le_sum (s:=univ) (fun z _ => slice z)
  simp only [←Finset.mul_sum] at sum
  rw [←Erdos142QuadraticAtoms.card_snoc (fun x => (∀ i, eval x (P i)=c i) ∧ digit x∈A),
      ←Erdos142QuadraticAtoms.card_snoc (fun x => ∀ i, eval x (P i)=c i)] at sum
  simpa only [atom,filter_filter] using sum

private theorem cutoff_pos (r s : ℕ) : 0 < cutoff r 1 s := by
  induction s with
  | zero => simp [cutoff]
  | succ s ih => exact Nat.add_pos_left ih _

/-- Fixed-degree, fixed-complexity relative estimate uniform in the number of high digits.
The set on which density is measured is an exact level and may have very small density. -/
theorem integer_atom_sliced {d : ℕ} (K : ℕ) (P : Fin r → MvPolynomial (Fin D) (ZMod q))
    (c : Fin r → ZMod q) (degrees : ∀ i, (P i).totalDegree ≤ s)
    (hd : cutoff r 1 s ≤ d) (hdD : d ≤ D) (hq : (2*d*M*K)^d ≤ q)
    (hM : 0<M) (hK : 0<K) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    K*M*((atom P c).filter (fun x => digit x∈A)).card ≤
      (K+1)*Erdos142General.r k M*(atom P c).card := by
  have dpos := (cutoff_pos r s).trans_le hd
  have run : UniformAt q D r s k (K*M) ((K+1)*Erdos142General.r k M) := by
    clear P c degrees
    induction D, hdD using Nat.le_induction with
    | base =>
      obtain ⟨H,hH,hs,hcost⟩ := Erdos142QuadraticAtoms.choose_height (t:=1) (E:=d) dpos hM hK dpos (by simp) hq
      intro P c degrees A hf
      have h := integer_atom (M:=M) P c degrees hd hs hH hk hf
      have hfac : K*(q+M*(d*(2*H))) ≤ (K+1)*q := by nlinarith only [hcost]
      apply Nat.le_of_mul_le_mul_left (c:=q) _ (Fact.out : q.Prime).pos
      calc
        _ = K*(q*M*((atom P c).filter (fun x => digit x∈A)).card) := by ac_rfl
        _ ≤ K*(Erdos142General.r k M*(q+M*(d*(2*H)))*(atom P c).card) := Nat.mul_le_mul_left K h
        _ = (K*(q+M*(d*(2*H))))*(Erdos142General.r k M*(atom P c).card) := by ac_rfl
        _ ≤ _ := (Nat.mul_le_mul_right _ hfac).trans_eq (by ac_rfl)
    | succ n hn ih => exact uniform_succ ih
  exact run P c degrees A hf

end Erdos142PolynomialFlats
