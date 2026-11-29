import Erdos142InnerPolynomial
import Erdos142SlopeSeparation

/-! Rigidity of a finite ordinary polynomial orbit whose Euclidean energy
stays in a thin slab and whose nonzero scalar steps are separated on the torus. -/

noncomputable section
namespace Erdos142PolynomialSlab
open Finset Polynomial Erdos142InnerPolynomial
open scoped fwdDiff

def weight (m j : ℕ) : ℤ := (-1:ℤ)^(m-j)*(m.choose j)

def stencil (m : ℕ) (f : ℕ→ℝ) : ℝ :=
  ∑ j∈range (m+1), (weight m j:ℝ)*f j

theorem top (m : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ m) :
    stencil m (fun j => p.eval (j:ℝ)) = (m.factorial:ℝ)*p.coeff m := by
  have expand := fwdDiff_iter_eq_sum_shift (1:ℝ) p.eval m 0
  have rep : stencil m (fun j => p.eval (j:ℝ)) = ((fwdDiff (1:ℝ))^[m] p.eval) 0 := by
    rw [expand]
    simp [stencil,weight,zsmul_eq_mul]
  rw [rep]
  rcases hp.eq_or_lt with he|hl
  · subst m
    rw [p.fwdDiff_iter_degree_eq_factorial]
    change p.leadingCoeff*(p.natDegree.factorial:ℝ)=_
    rw [coeff_natDegree,mul_comm]
  · rw [fwdDiff_iter_eq_zero_of_degree_lt hl,coeff_eq_zero_of_natDegree_lt hl]
    simp

theorem zero_const {m : ℕ} (hm : 0 < m) (c : ℝ) : stencil m (fun _ => c)=0 := by
  simpa [coeff_C,hm.ne',Ne.symm hm.ne'] using top m (C c) (by simp)

theorem abs_weight (m j : ℕ) : |(weight m j:ℝ)|=(m.choose j:ℝ) := by
  simp [weight,abs_mul,abs_pow]

theorem bound_stencil {m : ℕ} (f : ℕ→ℝ) (c : ℝ)
    (hf : ∀ j ≤ m, |f j|≤c) : |stencil m f|≤2^m*c := by
  calc
    _ ≤ ∑ j∈range (m+1), |(weight m j:ℝ)*f j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j∈range (m+1), (m.choose j:ℝ)*c := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_weight]
      gcongr; exact hf _ (by have := mem_range.mp hj; omega)
    _ = _ := by
      rw [←sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose m

theorem energy_bound {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (q : ι→ℝ[X]) (hq : ∀ i,(q i).natDegree ≤ m) (lo Δ : ℝ)
    (hslab : ∀ j≤2*m, lo ≤ ∑ i,(q i).eval (j:ℝ)^2 ∧ (∑ i,(q i).eval (j:ℝ)^2) ≤ lo+Δ) :
    ∑ i, (stencil m (fun j => (q i).eval (j:ℝ)))^2 ≤ 4^m*Δ := by
  let E := ∑ i,(q i)^2
  have deg : E.natDegree≤2*m := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_pow_le.trans (by have := hq i; omega))
  have coeff : E.coeff (2*m)=∑ i,((q i).coeff m)^2 := by
    simp only [E,finsetSum_coeff,two_mul,pow_two,coeff_mul_add_eq_of_natDegree_le (hq _) (hq _)]
  have he : |stencil (2*m) (fun j => E.eval (j:ℝ)-lo)| ≤ 2^(2*m)*Δ := by
    apply bound_stencil
    intro j hj
    obtain ⟨ha,hb⟩ := hslab j hj
    simp only [E,eval_finsetSum,eval_pow]
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith
  have sub : stencil (2*m) (fun j => E.eval (j:ℝ)-lo)=stencil (2*m) (fun j => E.eval (j:ℝ)) := by
    calc
      _ = stencil (2*m) (fun j => E.eval (j:ℝ)) - stencil (2*m) (fun _ => lo) := by
        simp only [stencil,mul_sub,sum_sub_distrib]
      _ = _ := by rw [zero_const (by omega),sub_zero]
  rw [sub,top _ _ deg,coeff] at he
  have fac : (m.factorial:ℝ)^2 ≤ (2*m).factorial := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (n:=m+m) (k:=m) (by omega)
    have hh := Nat.le_of_dvd (Nat.factorial_pos _) h
    exact_mod_cast (by simpa [two_mul,pow_two] using hh : m.factorial^2≤(2*m).factorial)
  calc
    _ = (m.factorial:ℝ)^2*(∑ i,((q i).coeff m)^2) := by
      simp only [top m _ (hq _),mul_pow,mul_sum]
    _ ≤ ((2*m).factorial:ℝ)*(∑ i,((q i).coeff m)^2) :=
      mul_le_mul_of_nonneg_right fac (sum_nonneg fun i _ => sq_nonneg _)
    _ ≤ 2^(2*m)*Δ := (le_abs_self _).trans he
    _ = _ := by rw [pow_mul]; norm_num

/-- A small highest difference detects the zero scalar step and forces
every coordinate polynomial to lose its highest coefficient. -/
theorem drop_degree_of_small_stencil {ι : Type*} [Fintype ι] {D k N : ℕ}
    (hD : 0<D) (hk : D<k) (z : ℕ→ℕ) (hz : ∀ j<k,z j≤N)
    (q : ι→ℝ[X]) (hq : ∀ i,(q i).natDegree≤D) (freq off : ι→ℝ)
    (R : ℝ) (henergy : (∑ i,(stencil D (fun j => (q i).eval (j:ℝ)))^2) < min 1 R)
    (congruent : ∀ j<k, ∀ i, ∃ a : ℤ, (q i).eval (j:ℝ)=off i+freq i*z j+a)
    (sep : ∀ h : ℤ,h≠0 → |h|≤((2^D*N:ℕ):ℤ) → ∀ a : ι→ℤ, R≤∑ i,(freq i*h+a i)^2) :
    ∀ i,(q i).natDegree<D := by
  classical
  let d := fun i => stencil D (fun j => (q i).eval (j:ℝ))
  have energy : ∑ i,(d i)^2 < min 1 R := henergy
  let H : ℤ := ∑ j∈range (D+1), weight D j*(z j:ℤ)
  have hcast : stencil D (fun j => (z j:ℝ))=(H:ℝ) := by simp [stencil,H]
  have hbound : |H|≤((2^D*N:ℕ):ℤ) := by
    have hh := bound_stencil (m:=D) (fun j => (z j:ℝ)) (N:ℝ) (fun j hj => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hz j (by omega))
    rw [hcast] at hh
    exact_mod_cast hh
  let a (j : ℕ) (i : ι) : ℤ := if hj : j<k then (congruent j hj i).choose else 0
  have ha (j) (hj : j<k) (i) : (q i).eval (j:ℝ)=off i+freq i*z j+a j i := by
    simpa only [a,hj,dite_true] using (congruent j hj i).choose_spec
  let w (i : ι) : ℤ := ∑ j∈range (D+1), weight D j*a j i
  have repr (i) : d i=freq i*(H:ℝ)+w i := by
    calc
      _ = stencil D (fun _ => off i) + freq i*stencil D (fun j => (z j:ℝ)) + (w i:ℝ) := by
        simp only [d,stencil,w,Int.cast_sum,Int.cast_mul,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        rw [ha j (by have := mem_range.mp hj; omega) i]
        ring
      _ = _ := by rw [zero_const hD,hcast,zero_add]
  have Hzero : H=0 := by
    by_contra h
    have he := sep H h hbound w
    simp only [←repr] at he
    exact (energy.trans_le (min_le_right ..)).not_ge he
  have wi (i) : d i=(w i:ℝ) := by simp [repr,Hzero]
  intro i
  have wi0 : w i=0 := by
    by_contra h
    have pos : (0:ℤ)<(w i)^2 := sq_pos_of_ne_zero h
    have h1 : (1:ℝ)≤(w i:ℝ)^2 := by exact_mod_cast (show (1:ℤ)≤(w i)^2 by omega)
    have ht := single_le_sum (s:=univ) (fun j _ => sq_nonneg (d j)) (mem_univ i)
    rw [wi i] at ht
    exact (energy.trans_le (min_le_left ..)).not_ge (h1.trans ht)
  have eq : (D.factorial:ℝ)*(q i).coeff D=0 := by
    rw [←top D _ (hq i)]
    change d i=0
    rw [wi,wi0,Int.cast_zero]
  have c0 := (mul_eq_zero.mp eq).resolve_left (by positivity)
  by_contra! hge
  have hdeg := le_antisymm (hq i) hge
  have hzero : q i=0 := by
    apply leadingCoeff_eq_zero.mp
    simpa only [leadingCoeff,hdeg] using c0
  rw [hzero,natDegree_zero] at hdeg
  omega

private theorem drop_degree {ι : Type*} [Fintype ι] {D k N : ℕ}
    (hD : 0<D) (hk : 2*D<k) (z : ℕ→ℕ) (hz : ∀ j<k,z j≤N)
    (q : ι→ℝ[X]) (hq : ∀ i,(q i).natDegree≤D) (freq off : ι→ℝ)
    (R Δ lo : ℝ) (hsmall : (4:ℝ)^D*Δ < min 1 R)
    (congruent : ∀ j<k, ∀ i, ∃ a : ℤ, (q i).eval (j:ℝ)=off i+freq i*z j+a)
    (slab : ∀ j<k, lo ≤ ∑ i,(q i).eval (j:ℝ)^2 ∧ (∑ i,(q i).eval (j:ℝ)^2)≤lo+Δ)
    (sep : ∀ h : ℤ,h≠0 → |h|≤((2^D*N:ℕ):ℤ) → ∀ a : ι→ℤ, R≤∑ i,(freq i*h+a i)^2) :
    ∀ i,(q i).natDegree<D := by
  apply drop_degree_of_small_stencil hD (by omega) z hz q hq freq off R _ congruent sep
  exact (energy_bound hD q hq lo Δ (fun j hj => slab j (by omega))).trans_lt hsmall

/-- A thin shell forces a constant scalar sequence. Frequencies are given
in turns, and arbitrary integer coordinate adjustments realize torus distance. -/
theorem rigid {ι : Type*} [Fintype ι] {D k N : ℕ}
    (hk : 2*D<k) (z : ℕ→ℕ) (hz : ∀ j<k,z j≤N)
    (q : ι→ℝ[X]) (hq : ∀ i,(q i).natDegree≤D) (freq off : ι→ℝ)
    (R Δ lo : ℝ) (hΔ : 0≤Δ) (hsmall : (4:ℝ)^D*Δ < min 1 R)
    (congruent : ∀ j<k, ∀ i, ∃ a : ℤ, (q i).eval (j:ℝ)=off i+freq i*z j+a)
    (slab : ∀ j<k, lo ≤ ∑ i,(q i).eval (j:ℝ)^2 ∧ (∑ i,(q i).eval (j:ℝ)^2)≤lo+Δ)
    (sep : ∀ h : ℤ,h≠0 → |h|≤((2^D*N:ℕ):ℤ) → ∀ a : ι→ℤ, R≤∑ i,(freq i*h+a i)^2) :
    ∀ j<k,z j=z 0 := by
  classical
  induction D with
  | zero =>
    have h0 : 0<k := by omega
    intro j hj
    let h : ℤ := (z j:ℤ)-z 0
    by_contra hne
    have fail : h≠0 := by dsimp [h]; omega
    have bound : |h|≤((2^0*N:ℕ):ℤ) := by
      have ha := hz j hj
      have hb := hz 0 h0
      simp only [h,pow_zero,one_mul,abs_le]
      omega
    let w (i : ι) := (congruent j hj i).choose - (congruent 0 h0 i).choose
    have hw (i) : freq i*(h:ℝ)+(w i:ℝ)=0 := by
      have e1 := (congruent j hj i).choose_spec
      have e0 := (congruent 0 h0 i).choose_spec
      have eq := eq_C_of_natDegree_le_zero (hq i)
      conv_lhs at e1 => rw [eq]
      conv_lhs at e0 => rw [eq]
      simp only [eval_C] at e1 e0
      simp only [h,w,Int.cast_sub,Int.cast_natCast]
      linear_combination e0-e1
    have hh := sep h fail bound w
    simp only [hw,zero_pow (by decide : 2≠0),sum_const_zero] at hh
    have := hsmall.trans_le (min_le_right ..)
    simp only [pow_zero,one_mul] at this
    linarith
  | succ D ih =>
    have low := drop_degree (by omega : 0<D+1) hk z hz q hq freq off R Δ lo hsmall congruent slab sep
    apply ih (by omega) (fun i => Nat.le_of_lt_succ (low i)) _ _
    · have e : (4:ℝ)^D ≤ 4^(D+1) := by rw [pow_succ]; nlinarith [show 0≤(4:ℝ)^D by positivity]
      exact (mul_le_mul_of_nonneg_right e hΔ).trans_lt hsmall
    · intro h hh hl a
      apply sep h hh _ a
      refine hl.trans ?_
      exact_mod_cast Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ D))

/-- A modular polynomial contained in the ordinary no-carry interval has one
polynomial lift of the same degree on the entire window. -/
theorem rectify {D k : ℕ} (hk : 0<k) (p : ℝ[X]) (hp : p.natDegree≤D) (x : ℕ→ℝ)
    (hx : ∀ j<k, 0≤x j ∧ x j<1/(2:ℝ)^D)
    (cong : ∀ j<k, ∃ a:ℤ, x j=p.eval (j:ℝ)+a) :
    ∃ q : ℝ[X], q.natDegree≤D ∧ ∀ j<k,x j=q.eval (j:ℝ) := by
  classical
  let K := D+1
  have kernel_sum (j : ℕ) (f : ℕ→ℝ) :
      (∑ t : Fin (K+0+1), (Erdos142PolynomialRecurrence.kernel K 0).coeff t.val*f (j+t.val)) =
        stencil K (fun t => f (j+t)) := by
    simp only [stencil,Erdos142PolynomialRecurrence.kernel,pow_zero,mul_one,Nat.add_zero,
      show (X-1:ℝ[X])=X+C (-1:ℝ) by simp [sub_eq_add_neg],coeff_X_add_C_pow,
      weight,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    exact Fin.sum_univ_eq_sum_range (fun t => (-1:ℝ)^(K-t)*(K.choose t:ℝ)*f (j+t)) _
  have plain := (Erdos142PolynomialRecurrence.represents_iff_recurrence K 0 k
    (fun j => p.eval (j:ℝ))).mp
      ⟨p,0,(degree_lt_succ_iff p D).mpr hp,by simp,by simp⟩
  obtain ⟨imax,him,hle⟩ := (range k).exists_max_image x (nonempty_range_iff.mpr hk.ne')
  let M := x imax
  have hM : M<1/(2:ℝ)^D := (hx _ (mem_range.mp him)).2
  have hpos : 0<K := by dsimp [K]; omega
  have hrec (j : ℕ) (hj : j+(K+0)<k) :
      ∑ t : Fin (K+0+1), (Erdos142PolynomialRecurrence.kernel K 0).coeff t.val*x (j+t.val)=0 := by
    rw [kernel_sum]
    let a (t) : ℤ := if ht : j+t<k then (cong _ ht).choose else 0
    let v : ℤ := ∑ t∈range (K+1), weight K t*a t
    have integral : stencil K (fun t => x (j+t))=(v:ℝ) := by
      have hh := plain j hj
      rw [kernel_sum j (fun l => p.eval (l:ℝ))] at hh
      calc
        _ = stencil K (fun t => p.eval ((j+t:ℕ):ℝ)) + (v:ℝ) := by
          simp only [stencil,v,Int.cast_sum,Int.cast_mul,←sum_add_distrib]
          apply sum_congr rfl
          intro t ht
          have hit : j+t<k := by have := mem_range.mp ht; omega
          have e : x (j+t)=p.eval ((j+t:ℕ):ℝ)+a t := by
            simpa only [a,hit,dite_true] using (cong _ hit).choose_spec
          rw [e,mul_add]
        _ = _ := by linarith
    have center : stencil K (fun t => x (j+t)-M/2) = stencil K (fun t => x (j+t)) := by
      calc
        _ = stencil K (fun t => x (j+t)) - stencil K (fun _ => M/2) := by
          simp only [stencil,mul_sub,sum_sub_distrib]
        _ = _ := by rw [zero_const hpos,sub_zero]
    have bound := bound_stencil (m:=K) (fun t => x (j+t)-M/2) (M/2) (fun t ht => by
      have hit : j+t<k := by omega
      have lo := (hx _ hit).1
      have hi : x (j+t)≤M := hle _ (mem_range.mpr hit)
      rw [abs_le]; constructor <;> linarith)
    rw [center,integral] at bound
    have sm : (2:ℝ)^K*(M/2)<1 := by
      have hh := (lt_div_iff₀ (by positivity)).mp hM
      dsimp [K]; rw [pow_succ]
      linarith
    have iv : |v|<(1:ℤ) := by exact_mod_cast bound.trans_lt sm
    have zero : v=0 := by rw [abs_lt] at iv; omega
    simp [integral,zero]
  obtain ⟨q,alt,hq,halt,ev⟩ :=
    (Erdos142PolynomialRecurrence.represents_iff_recurrence K 0 k x).mpr hrec
  have hzero : alt=0 := by simpa using halt
  exact ⟨q,(degree_lt_succ_iff q D).mp hq,fun j hj => by simpa [hzero] using ev j hj⟩

/-- The positive-step prime-grid separation gives lower bounds for every
signed real lift, independently in each coordinate. -/
theorem signed_lifts {ι : Type*} [Fintype ι] {P M : ℕ} [NeZero P]
    (u : ι→ZMod P) (R : ℝ) (hsep : ∀ h : ℕ,0<h → h≤M →
      R ≤ (∑ i,(Erdos142SlopeSeparation.centered ((h:ZMod P)*u i):ℝ)^2)/(P:ℝ)^2) :
    ∀ h : ℤ,h≠0 → |h|≤(M:ℤ) → ∀ a : ι→ℤ,
      R ≤ ∑ i, ((u i).val/(P:ℝ)*h+a i)^2 := by
  have positive (h : ℕ) (hh : 0<h) (hm : h≤M) (a : ι→ℤ) :
      R ≤ ∑ i,((u i).val/(P:ℝ)*h+a i)^2 := by
    have e := hsep h hh hm
    rw [Finset.sum_div] at e
    apply e.trans
    apply sum_le_sum
    intro i _
    let v := (h:ZMod P)*u i
    let y : ℝ := (u i).val/(P:ℝ)*h+a i
    have circ : (y:UnitAddCircle)=ZMod.toAddCircle v := by
      have ha : ((a i:ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
        ⟨a i,by simp [zsmul_eq_mul]⟩
      change (((u i).val/(P:ℝ)*h+(a i:ℝ):ℝ):UnitAddCircle)=
        ZMod.toAddCircle ((h:ZMod P)*u i)
      rw [AddCircle.coe_add,ha,add_zero,←nsmul_eq_mul,map_nsmul,
        ZMod.toAddCircle_apply,←AddCircle.coe_nsmul]
      congr 1
      rw [nsmul_eq_mul,mul_comm]
    have normv : ‖ZMod.toAddCircle v‖ = (Erdos142SlopeSeparation.centered v:ℝ)/P := by
      rw [ZMod.toAddCircle_apply,UnitAddCircle.norm_eq,abs_sub_round_div_natCast_eq,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
      rfl
    have abs_le : (Erdos142SlopeSeparation.centered v:ℝ)/P ≤ |y| := by
      rw [←normv,←circ,UnitAddCircle.norm_eq]
      simpa using round_le y 0
    simpa only [div_pow,sq_abs] using pow_le_pow_left₀ (by positivity) abs_le 2
  intro h hn hm a
  cases h with
  | ofNat t =>
    apply positive
    · exact Nat.pos_of_ne_zero (fun hz => hn (by simp [hz]))
    · simpa using hm
  | negSucc t =>
    have hm' : (t+1:ℕ)≤M := by
      have e : |Int.negSucc t|=((t+1:ℕ):ℤ) := by rw [Int.abs_eq_natAbs]; rfl
      rw [e] at hm
      exact_mod_cast hm
    have hh := positive (t+1) (by omega) hm' (fun i => -a i)
    convert hh using 1
    apply sum_congr rfl
    intro i _
    push_cast
    ring

end Erdos142PolynomialSlab
