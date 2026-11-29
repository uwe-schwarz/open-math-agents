import Erdos142EightRadix
import Mathlib.Data.Nat.Choose.Multinomial

/-! Extending polynomial phases on separated integer charts. -/

noncomputable section
namespace Erdos142ChartPhase
open Finset

/-- A common frequency prescribes the fractional parts at consecutive powers
of an integer base, with one base digit of precision at every position. -/
theorem slots {B : ℕ} (hb : 1<B) (n : ℕ) (a : ℕ → ℝ) :
    ∃ β : ℝ, 0≤β ∧ β<1 ∧ ∀ i<n, ∃ z : ℤ, |(B:ℝ)^i*β-a i-z| ≤ 1/(B:ℝ) := by
  have bp : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  induction n generalizing a with
  | zero => exact ⟨0,le_rfl,by norm_num,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨b,b0,b1,tail⟩ := ih (fun i => a (i+1))
    let d : ℤ := ⌊(B:ℝ)*Int.fract (a 0)⌋
    have dl : (d:ℝ) ≤ (B:ℝ)*Int.fract (a 0) := Int.floor_le _
    have du : (B:ℝ)*Int.fract (a 0) < (d:ℝ)+1 := Int.lt_floor_add_one _
    have dn : 0 ≤ (d:ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg bp.le (Int.fract_nonneg _)))
    have ds : d < (B:ℤ) := by
      have h := mul_lt_mul_of_pos_left (Int.fract_lt_one (a 0)) bp
      exact_mod_cast (show (d:ℝ)<B by linarith)
    have db : (d:ℝ)+1≤B := by exact_mod_cast (show d+1≤(B:ℤ) by omega)
    refine ⟨(d+b)/B, div_nonneg (add_nonneg dn b0) bp.le,
      (div_lt_iff₀ bp).mpr (by linarith),?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨-⌊a 0⌋,?_⟩
      simp only [pow_zero,one_mul,Int.cast_neg]
      have h := Int.fract_add_floor (a 0)
      rw [show ((d:ℝ)+b)/B-a 0- -((⌊a 0⌋:ℤ):ℝ) =
        ((d:ℝ)+b-(B:ℝ)*Int.fract (a 0))/B by field_simp; nlinarith only [h,congrArg (fun u : ℝ => (B:ℝ)*u) h]]
      rw [abs_div,abs_of_pos bp]
      apply (div_le_div_iff_of_pos_right bp).mpr
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    | succ i =>
      obtain ⟨z,hz⟩ := tail i (by omega)
      refine ⟨(B:ℤ)^i*d+z,?_⟩
      convert hz using 2
      push_cast
      rw [pow_succ]
      field_simp
      ring

/-- On a finite index set, distinct slot positions can receive arbitrary
specified real coefficients. -/
theorem prescribed {I : Type*} (S : Finset I) (e : I → ℕ)
    (he : Set.InjOn e (S : Set I)) {B : ℕ} (hb : 1<B) (a : I → ℝ) :
    ∃ β : ℝ, ∀ i∈S, ∃ z : ℤ, |(B:ℝ)^(e i)*β-a i-z| ≤ 1/(B:ℝ) := by
  classical
  let target (j : ℕ) := if h : ∃ i∈S,e i=j then a h.choose else 0
  obtain ⟨β,_,_,approx⟩ := slots hb (S.sup e+1) target
  refine ⟨β,fun i hi => ?_⟩
  have has : ∃ u∈S,e u=e i := ⟨i,hi,rfl⟩
  have key : target (e i) = a i := by
    simp only [target,dite_eq_left has]
    exact congrArg a (he has.choose_spec.1 hi has.choose_spec.2)
  rw [←key]
  exact approx _ (Nat.lt_succ_of_le (le_sup hi))

/-- If all degree-s products of the chart steps lie in distinct digit
positions, one scalar phase models every homogeneous degree-s polynomial.
Setting one parameter to one includes all lower degrees. -/
theorem homogeneous {d s B : ℕ} (hb : 1<B) (steps : Fin d → ℕ)
    (hs : Set.InjOn (fun m : Fin d → ℕ => ∑ i, steps i*m i)
      (piAntidiag (univ : Finset (Fin d)) s : Set (Fin d → ℕ)))
    (a : (Fin d → ℕ) → ℝ) :
    ∃ β : ℝ, ∀ x : Fin d → ℕ, ∃ z : ℤ,
      |β*((∑ i, (B:ℝ)^(steps i)*x i)^s) -
        (∑ m ∈ piAntidiag (univ : Finset (Fin d)) s, a m*∏ i,(x i:ℝ)^(m i)) - z| ≤
        (∑ i,(x i:ℝ))^s/B := by
  classical
  let S := piAntidiag (univ : Finset (Fin d)) s
  let e (m : Fin d → ℕ) := ∑ i,steps i*m i
  let c (m : Fin d → ℕ) := Nat.multinomial univ m
  obtain ⟨β,hβ⟩ := prescribed S e hs hb (fun m => a m/(c m:ℝ))
  choose z hz using fun m : {m // m∈S} => hβ m.val m.property
  refine ⟨β,fun x => ?_⟩
  let t (m : Fin d → ℕ) : ℕ := ∏ i,(x i)^(m i)
  let z' (m : Fin d → ℕ) : ℤ := if h : m∈S then z ⟨m,h⟩ else 0
  refine ⟨∑ m∈S, z' m*(c m:ℤ)*t m, ?_⟩
  have expn (m : Fin d → ℕ) : (∏ i, ((B:ℝ)^(steps i)*x i)^(m i)) =
      (B:ℝ)^(e m)*(t m:ℝ) := by
    simp only [mul_pow,Finset.prod_mul_distrib,e,t,Nat.cast_prod,Nat.cast_pow]
    simp only [←pow_mul,Finset.prod_pow_eq_pow_sum]
  have expx := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin d)) (fun i => (x i:ℝ)) s
  have expb := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin d))
    (fun i => (B:ℝ)^(steps i)*x i) s
  rw [expb,expx]
  simp only [S,expn,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,Finset.sum_div,
    ←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m hm
  have cm : (c m:ℝ)≠0 := by exact_mod_cast (Nat.multinomial_pos univ m).ne'
  have eq : z' m=z ⟨m,hm⟩ := dite_eq_left hm
  have h := mul_le_mul_of_nonneg_right (hz ⟨m,hm⟩)
    (show 0≤(c m:ℝ)*(t m:ℝ) by positivity)
  rw [← abs_of_nonneg (show 0≤(c m:ℝ)*(t m:ℝ) by positivity), ←abs_mul] at h
  convert h using 1
  · congr 1
    simp only [eq,c,t,Nat.cast_prod,Nat.cast_pow] at *
    field_simp
  · rw [abs_of_nonneg (show 0≤(c m:ℝ)*(t m:ℝ) by positivity)]
    simp only [c,t,Nat.cast_prod,Nat.cast_pow]
    ring

/-- Radix encoding of exponent vectors supplies a separated chart in every
dimension and degree. -/
theorem geometric (d s : ℕ) {B : ℕ} (hb : 1<B) (a : (Fin d → ℕ) → ℝ) :
    ∃ β : ℝ, ∀ x : Fin d → ℕ, ∃ z : ℤ,
      |β*((∑ i, (B:ℝ)^((s+1)^i.val)*x i)^s) -
        (∑ m ∈ piAntidiag (univ : Finset (Fin d)) s, a m*∏ i,(x i:ℝ)^(m i)) - z| ≤
        (∑ i,(x i:ℝ))^s/B := by
  apply homogeneous hb
  intro m hm n hn he
  have small (t : Fin d → ℕ) (ht : t ∈ (univ : Finset (Fin d)).piAntidiag s)
      (i : Fin d) : t i<s+1 := by
    have le := single_le_sum (s:=univ) (f:=t) (fun j _ => Nat.zero_le (t j)) (mem_univ i)
    rw [(mem_piAntidiag.mp ht).1] at le
    omega
  apply Behrend.map_injOn (small m hm) (small n hn)
  simpa only [Behrend.map_apply,mul_comm] using he

end Erdos142ChartPhase
