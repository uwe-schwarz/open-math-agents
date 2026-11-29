import Erdos142OrbitCaps
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.ZMod.Torsion

/-! For every fixed h, the entire group of h-th roots of unity is free of
nonconstant midpoint relations in all sufficiently large prime fields. -/
noncomputable section
namespace Erdos142UnityTags
open Finset Polynomial

def geom (h : ℕ) : ℤ[X] := ∑i∈range h, X^i
def reflect (h : ℕ) : ℤ[X] := (geom h).comp (2-X)
def obstruction (h : ℕ) : ℤ := (geom h).resultant (reflect h)

private theorem eval_geom {R : Type*} [CommRing R] (h : ℕ) (x : R) :
    ((geom h).map (Int.castRingHom R)).eval x = ∑i∈range h,x^i := by
  simp [geom,Polynomial.map_sum,eval_finsetSum]
private theorem eval_reflect {R : Type*} [CommRing R] (h : ℕ) (x : R) :
    ((reflect h).map (Int.castRingHom R)).eval x = ∑i∈range h,(2-x)^i := by
  rw [reflect,map_comp,eval_comp]
  simpa using eval_geom h (2-x)
private theorem power_of_sum {R : Type*} [CommRing R] (h : ℕ) (x : R)
    (z : ∑i∈range h,x^i=0) : x^h=1 := by
  have e := geom_sum_mul x h
  rw [z,zero_mul] at e
  exact sub_eq_zero.mp e.symm

private theorem complex_rigid {h : ℕ} (hp : 0<h) {x : ℂ}
    (p : x^h=1) (r : (2-x)^h=1) : x=1 := by
  have nr (z : ℂ) (hz : z^h=1) : Complex.normSq z=1 := by
    have e := congrArg norm hz
    rw [norm_one,norm_pow] at e
    rw [Complex.normSq_eq_norm_sq,(pow_eq_one_iff_of_nonneg (norm_nonneg z) hp.ne').mp e]
    norm_num
  have f := nr _ p
  have g := nr _ r
  simp [Complex.normSq_apply] at f g
  apply Complex.ext
  · simp
    nlinarith only [f,g]
  · simp
    have x₁ : x.re=1 := by nlinarith only [f,g]
    nlinarith only [f,x₁,sq_nonneg x.im]

/-- The integer resultant is nonzero since the two unit circles in the
complex plane tangent at 1 have no other common point. -/
theorem obstruction_ne {h : ℕ} (hp : 0<h) : obstruction h≠0 := by
  let φ := Int.castRingHom ℂ
  let F := (geom h).map φ
  let G := (reflect h).map φ
  have fn : F≠0 := by
    intro eq
    have z := eval_geom h (1:ℂ)
    change F.eval 1=_ at z
    rw [eq,eval_zero] at z
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at z
    exact hp.ne' (by exact_mod_cast z.symm)
  have cop : IsCoprime F G := by
    apply EuclideanDomain.isCoprime_of_dvd (fun p => fn p.1)
    intro d nd _ df dg
    have deg : d.degree≠0 := fun eq => nd (isUnit_iff_degree_eq_zero.mpr eq)
    obtain ⟨x,root⟩ := IsAlgClosed.exists_root d deg
    have fr : F.eval x=0 := root.dvd df
    have gr : G.eval x=0 := root.dvd dg
    change ((geom h).map (Int.castRingHom ℂ)).eval x=0 at fr
    change ((reflect h).map (Int.castRingHom ℂ)).eval x=0 at gr
    rw [eval_geom] at fr
    rw [eval_reflect] at gr
    have one := complex_rigid hp (power_of_sum _ _ fr) (power_of_sum _ _ gr)
    simp [one] at fr
    omega
  have nr : F.resultant G≠0 := fun eq => (resultant_eq_zero_iff.mp eq).2 cop
  intro eq
  apply nr
  have dF := natDegree_map_eq_of_injective φ.injective_int (geom h)
  have dG := natDegree_map_eq_of_injective φ.injective_int (reflect h)
  unfold F G
  rw [dF,dG,resultant_map_map]
  exact (φ.congr_arg eq).trans φ.map_zero

/-- The exclusion applies on every prime avoiding a single explicit
integer. There is no restriction on the position of the roots as residues. -/
theorem prime_rigid {h p : ℕ} [Fact p.Prime] (hp : 0<h)
    (good : (obstruction h:ZMod p)≠0) {x : ZMod p} (hx : x^h=1) (hy : (2-x)^h=1) :
    x=1 := by
  by_cases h1 : h=1
  · simpa [h1] using hx
  by_contra neq
  have two : 1<h := by omega
  have coeff : (geom h).coeff 1=1 := by
    simp [geom,coeff_X_pow,mem_range.mpr two]
  have deg : (geom h).natDegree≠0 := by
    have := le_natDegree_of_ne_zero (by rw [coeff]; norm_num : (geom h).coeff 1≠0)
    omega
  obtain ⟨a,b,_,_,id⟩ := exists_mul_add_mul_eq_C_resultant (geom h) (reflect h) le_rfl le_rfl (Or.inl deg)
  have root (z : ZMod p) (z1 : z≠1) (zh : z^h=1) : ∑i∈range h,z^i=0 := by
    have e := geom_sum_mul z h
    rw [zh,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr z1)
  have v := congrArg (eval₂RingHom (Int.castRingHom (ZMod p)) x) id
  let E := eval₂RingHom (Int.castRingHom (ZMod p)) x
  have g : E (geom h)=0 := by
    change eval₂ _ _ _=_
    rw [←eval_map,eval_geom,root _ neq hx]
  have r : E (reflect h)=0 := by
    change eval₂ _ _ _=_
    rw [←eval_map,eval_reflect,root _ (fun eq => neq (by linear_combination -eq)) hy]
  change E (_*_+_*_)=_ at v
  simp only [map_add,map_mul,g,r,zero_mul,add_zero] at v
  change 0=eval₂ _ _ _ at v
  rw [eval₂_C] at v
  exact good v.symm

theorem eventually_rigid {h : ℕ} (hp : 0<h) {p : ℕ} [Fact p.Prime]
    (large : (obstruction h).natAbs<p) (a b c : ZMod p) (ha : a^h=1)
    (hb : b^h=1) (hc : c^h=1) (eq : a+c=b+b) : a=b ∧ c=b := by
  have ok : (obstruction h:ZMod p)≠0 := by
    intro zero
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
    have nz := Int.natAbs_pos.mpr (obstruction_ne hp)
    exact large.not_ge (Nat.le_of_dvd nz (by simpa using Int.natAbs_dvd_natAbs.mpr dv))
  have bn : b≠0 := by intro z; simp [z,zero_pow hp.ne'] at hb
  have e : 2-a/b=c/b := by field_simp; linear_combination -eq
  have f : a/b=1 := prime_rigid hp ok (by rw [div_pow,ha,hb,div_one])
    (by rw [e,div_pow,hc,hb,div_one])
  have ab := (div_eq_one_iff_eq bn).mp f
  exact ⟨ab,by linear_combination eq-ab⟩

end Erdos142UnityTags
