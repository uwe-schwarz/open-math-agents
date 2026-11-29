import Erdos142PolynomialSlab
import Erdos142FlexibleRadix

/-! A moving average cancels alternating energy terms in a short trajectory.
This controls the leading ordinary coefficient using only four times its
degree in samples. -/

noncomputable section
namespace Erdos142AlternatingSlab

open Finset Polynomial Erdos142PolynomialSlab Erdos142PolynomialShell Erdos142PolynomialRecurrence Erdos142InnerPolynomial

private theorem diff_degree {s : ℕ} {v : ℝ[X]} (h : v.degree<(↑(s+1):WithBot ℕ)) :
    (v-taylor 1 v).degree<(s:WithBot ℕ) := by
  by_cases e : v=0
  · simp [e]
  have ht : taylor 1 v≠0 := by
    intro he
    have eq := leadingCoeff_taylor 1 v
    rw [he,leadingCoeff_zero] at eq
    exact e (leadingCoeff_eq_zero.mp eq.symm)
  apply (degree_sub_lt_right (degree_taylor v 1).symm ht (leadingCoeff_taylor 1 v).symm).trans_le
  rw [degree_taylor,degree_eq_natDegree e]
  rw [degree_eq_natDegree e] at h
  have h0 : v.natDegree < s+1 := by exact_mod_cast h
  exact_mod_cast Nat.le_of_lt_succ h0

/-- Each adjacent-pair sum lowers the degree of the alternating error by
one. All new ordinary terms are still squares. -/
theorem top_bound (D : ℕ) (hD : 0<D) (s : ℕ) :
    ∀ {ι : Type*} [Fintype ι] (w : ι→ℝ[X]) (hw : ∀ i,(w i).natDegree≤D)
      (v : ℝ[X]) (hv : v.degree<(s:WithBot ℕ)) (a Δ : ℝ),
      (∀ j≤2*D+s, a ≤ (∑ i,(w i).eval (j:ℝ)^2)+(-1:ℝ)^j*v.eval (j:ℝ) ∧
        (∑ i,(w i).eval (j:ℝ)^2)+(-1:ℝ)^j*v.eval (j:ℝ) ≤ a+Δ) →
      ∑ i,(stencil D (fun j => (w i).eval (j:ℝ)))^2≤4^D*2^s*Δ := by
  induction s with
  | zero =>
    intro ι _ w hw v hv a Δ slab
    have vz : v=0 := by simpa using hv
    simpa only [pow_zero,mul_one] using energy_bound hD w hw a Δ
      (by simpa only [vz,eval_zero,mul_zero,add_zero] using slab)
  | succ s ih =>
    intro ι _ w hw v hv a Δ slab
    let w' : ι⊕ι → ℝ[X] := Sum.elim w (fun i => taylor 1 (w i))
    have hw' (i) : (w' i).natDegree ≤ D := by
      cases i with
      | inl i => exact hw i
      | inr i => simpa [w'] using hw i
    have hb (j : ℕ) : (∑ i,(w' i).eval (j:ℝ)^2) =
        (∑ i,(w i).eval (j:ℝ)^2)+(∑ i,(w i).eval ((j+1:ℕ):ℝ)^2) := by
      simp [w',Fintype.sum_sum_type,taylor_eval]
    obtain H := ih w' hw' (v-taylor 1 v) (diff_degree hv) (2*a) (2*Δ) (by
      intro j hj
      obtain ⟨h₁,h₂⟩ := slab j (by omega)
      obtain ⟨h₃,h₄⟩ := slab (j+1) (by omega)
      rw [hb,eval_sub,taylor_eval]
      have e : (-1:ℝ)^(j+1)= -((-1:ℝ)^j) := by rw [pow_succ]; ring
      simp only [Nat.cast_add,Nat.cast_one,e] at h₃ h₄ ⊢
      constructor
      · nlinarith only [h₁,h₃]
      · nlinarith only [h₂,h₄])
    rw [Fintype.sum_sum_type] at H
    have hn : 0≤∑ i,(stencil D (fun j => (w' (Sum.inr i)).eval (j:ℝ)))^2 :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      _ ≤ _ := (le_add_of_nonneg_right hn : (∑ i,(stencil D (fun j => (w' (Sum.inl i)).eval (j:ℝ)))^2)≤_)
      _ ≤ _ := H
      _ = _ := by rw [pow_succ]; ring

/-- The highest ordinary coefficient is small on a shell, even with an
alternating term of degree up to D−2 in each digit. -/
theorem leading_bound {ι : Type*} [Fintype ι] {D k : ℕ} (hD : 2≤D) (hk : 4*D≤k)
    (p q : ι→ℝ[X]) (hp : ∀ i,(p i).natDegree≤D) (hq : ∀ i,(q i).natDegree≤D-2)
    (a Δ : ℝ) (slab : ∀ j<k, a≤∑ i,(trajectory p q j i)^2 ∧ (∑ i,(trajectory p q j i)^2)≤a+Δ) :
    ∑ i, ((D.factorial:ℝ)*(p i).coeff D)^2 ≤ 4^D*2^(2*D-1)*Δ := by
  let v := ∑ i, C (2:ℝ)*(p i*q i)
  have hv : v.degree<((2*D-1:ℕ):WithBot ℕ) := by
    have hh : v.natDegree ≤ 2*D-2 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by have := hp i; have := hq i; omega))
    exact (degree_lt_succ_iff v (2*D-2)).mpr hh |>.trans_le (by exact_mod_cast (by omega : 2*D-2+1≤2*D-1))
  let w : ι⊕ι → ℝ[X] := Sum.elim p q
  have hw (i) : (w i).natDegree≤D := by cases i with
    | inl i => exact hp i
    | inr i => exact (hq i).trans (Nat.sub_le ..)
  have h := top_bound D (by omega) (2*D-1) w hw v hv a Δ (by
    intro j hj
    convert slab j (by omega) using 2 <;>
      simp only [w,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eval_finsetSum,eval_mul,eval_C,
        mul_sum,←sum_add_distrib,trajectory]
    all_goals
      apply sum_congr rfl
      intro i _
      have e : ((-1:ℝ)^j)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
      linear_combination -((q i).eval (j:ℝ))^2*e)
  rw [Fintype.sum_sum_type] at h
  simp only [w,Sum.elim_inl,Sum.elim_inr,top D _ (hp _)] at h
  exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))).trans h

private def parityPoly (e : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  (taylor (e:ℝ) (p+C ((-1:ℝ)^e)*q)).comp (C 2*X)

private theorem degree_parity {D : ℕ} (e : ℕ) (p q : ℝ[X]) (hp : p.natDegree≤D)
    (hq : q.natDegree≤D) : (parityPoly e p q).natDegree≤D := by
  rw [parityPoly,natDegree_comp,natDegree_C_mul_X 2 (by norm_num),mul_one,natDegree_taylor]
  exact (natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans hq))

private theorem eval_parity (e j : ℕ) (p q : ℝ[X]) :
    (parityPoly e p q).eval (j:ℝ) =
      p.eval ((2*j+e:ℕ):ℝ)+(-1:ℝ)^(2*j+e)*q.eval ((2*j+e:ℕ):ℝ) := by
  simp [parityPoly,eval_comp,taylor_eval,pow_add,pow_mul]

private theorem coeff_parity {D : ℕ} (e : ℕ) (p q : ℝ[X]) (hp : p.natDegree≤D)
    (hq : q.natDegree<D) : (parityPoly e p q).coeff D=(2:ℝ)^D*p.coeff D := by
  let w := p+C ((-1:ℝ)^e)*q
  have hw : w.natDegree≤D := (natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans hq.le))
  have hw' : w.coeff D=p.coeff D := by simp only [w,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hq,mul_zero,add_zero]
  have hd : (parityPoly e p q).natDegree=w.natDegree := by
    change ((taylor (e:ℝ) w).comp (C 2*X)).natDegree=w.natDegree
    rw [natDegree_comp,natDegree_C_mul_X 2 (by norm_num),mul_one,natDegree_taylor]
  rcases hw.eq_or_lt with eq|lt
  · have h := coeff_comp_degree_mul_degree (p:=taylor (e:ℝ) w) (q:=C 2*X)
      (by rw [natDegree_C_mul_X 2 (by norm_num)]; decide)
    rw [natDegree_taylor,natDegree_C_mul_X 2 (by norm_num),mul_one,leadingCoeff_taylor,
      leadingCoeff_C_mul_X,leadingCoeff,eq,hw'] at h
    exact h.trans (mul_comm ..)
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt lt),←hw',coeff_eq_zero_of_natDegree_lt lt,mul_zero]

/-- A constant depending only on the degree controls both the one-step
drop of the top coefficient and ordinary rigidity on each parity. -/
def cost (D : ℕ) : ℝ := ((2:ℝ)^D)^2*(4^D*2^(2*D-1))

theorem cost_ge_one (D : ℕ) : 1≤cost D :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))

/-- At length at least 4D, a thin shell of degree-D digit trajectories
with alternating degree at most D−2 forces a two-periodic scalar sequence. -/
theorem periodic {ι : Type*} [Fintype ι] {D k N : ℕ} (hD : 2≤D) (hk : 4*D≤k)
    (z : ℕ→ℕ) (hz : ∀ j<k,z j≤N) (p q : ι→ℝ[X]) (hp : ∀ i,(p i).natDegree≤D)
    (hq : ∀ i,(q i).natDegree≤D-2) (freq off : ι→ℝ) (R Δ a : ℝ) (hΔ : 0≤Δ)
    (small : cost D*Δ < min 1 R)
    (cong : ∀ j<k, ∀ i, ∃ o : ℤ, trajectory p q j i=off i+freq i*z j+o)
    (slab : ∀ j<k, a≤∑ i,(trajectory p q j i)^2 ∧ (∑ i,(trajectory p q j i)^2)≤a+Δ)
    (sep : ∀ h : ℤ, h≠0 → |h|≤((2^D*N:ℕ):ℤ) → ∀ o : ι→ℤ, R≤∑ i,(freq i*h+o i)^2) :
    ∀ j, j+2<k → z (j+2)=z j := by
  have htop := leading_bound hD hk p q hp hq a Δ slab
  have per (e : ℕ) (he : e≤1) (j : ℕ) (hj : 2*j+e<k) : z (2*j+e)=z e := by
    let m := (k+1-e)/2
    have fits (t : ℕ) : t < m ↔ 2*t+e<k := by dsimp [m]; omega
    have hlen : 2*(D-1) < m := by dsimp [m]; omega
    let Q (i : ι) := parityPoly e (p i) (q i)
    have hQ (i) : (Q i).natDegree≤D := degree_parity _ _ _ (hp i) ((hq i).trans (Nat.sub_le ..))
    have eval (i : ι) (t : ℕ) : (Q i).eval (t:ℝ)=trajectory p q (2*t+e) i := eval_parity .. 
    have fit (t : ℕ) (ht : t < m) (i : ι) : ∃ o : ℤ,
        (Q i).eval (t:ℝ)=off i+freq i*z (2*t+e)+o := (eval i t) ▸ cong _ ((fits t).mp ht) i
    have bound (i : ι) : stencil D (fun t => (Q i).eval (t:ℝ)) =
        (2:ℝ)^D*((D.factorial:ℝ)*(p i).coeff D) := by
      rw [top D _ (hQ i),coeff_parity _ _ _ (hp i) ((hq i).trans_lt (by omega))]
      ring
    have en : (∑ i,(stencil D (fun t => (Q i).eval (t:ℝ)))^2) < min 1 R := by
      simp_rw [bound,mul_pow,←mul_sum]
      have ht := (mul_le_mul_of_nonneg_left htop (sq_nonneg ((2:ℝ)^D))).trans_lt
        (by simpa only [cost,mul_assoc] using small)
      simpa only [mul_pow,←mul_sum] using ht
    have deg : ∀ i,(Q i).natDegree<D := by
      -- Only the first D+1 samples enter the integer-detection argument.
      exact Erdos142PolynomialSlab.drop_degree_of_small_stencil (k:=m) (N:=N) (by omega)
        (by dsimp [m]; omega) (fun t => z (2*t+e)) (fun t ht => hz _ ((fits t).mp ht))
        Q hQ freq off R en fit sep
    have inner : (4:ℝ)^(D-1)*Δ < min 1 R := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right _ hΔ) small
      calc
        (4:ℝ)^(D-1) ≤ 4^D := pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
        _ ≤ 4^D*2^(2*D-1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    have dil : 2^(D-1)*N ≤ 2^D*N :=
      Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le D 1))
    have r := Erdos142PolynomialSlab.rigid hlen (fun t => z (2*t+e)) (fun t ht => hz _ ((fits t).mp ht))
      Q (fun i => by have := deg i; omega) freq off R Δ a hΔ inner fit
      (fun t ht => by simpa only [eval] using slab (2*t+e) ((fits t).mp ht))
      (fun h hh hmax => sep h hh (hmax.trans (by exact_mod_cast dil)))
    simpa only [Nat.mul_zero,Nat.zero_add] using r j ((fits j).mpr hj)
  intro j hj
  have h0 := per (j%2) (by omega) (j/2) (by omega)
  have h1 := per (j%2) (by omega) (j/2+1) (by omega)
  rwa [show 2*(j/2+1)+j%2=j+2 by omega,←h0,show 2*(j/2)+j%2=j by omega] at h1

end Erdos142AlternatingSlab
