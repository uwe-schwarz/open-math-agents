import Erdos142GeneralPacking
import Mathlib.Tactic

/-! A uniform growth bound for each fixed progression length. The dilation
parameter b/a satisfies (k−2)b(b−a)>a². -/

open Filter

namespace Erdos142General

private theorem r_zero (k : ℕ) (hk : 0 < k) : r k 0 = 0 := by
  obtain ⟨S,hS,_,hc⟩ := r_spec hk 0
  have he : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  simpa [he] using hc.symm

private theorem cover_blocks {k : ℕ} (hk : 3 ≤ k) (u n : ℕ) :
    r k (u*n) ≤ u*r k n := by
  induction u with
  | zero => simp [r_zero k (by omega : 0 < k)]
  | succ u ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le k _ _ (by omega)).trans (Nat.add_le_add_right ih _)

private theorem scale_blocks {k : ℕ} (hk : 3 ≤ k) (j n : ℕ) :
    2^j*r k n ≤ r k (3^j*n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [pow_succ',Nat.mul_assoc] using
      (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^j*n))

/-- Except for a bounded number of endpoint increments, a small increase
on the parent interval bounds every increment on the child interval. -/
private theorem transfer {k : ℕ} (hk : 3 ≤ k) (a b x y K n : ℕ)
    (ha : a=x+(k-2)*y) (hb : b=a+y) (hxy : x ≤ y) :
    r k (K*y*n) ≤ r k (K*x*n) + (K*y)*(r k (K*b*n)-r k (K*a*n))
      +(k-2+1)*r k n := by
  let d := k-2
  let R := fun (i : ℕ) => r k (i*n)
  let D := R (K*b) - R (K*a)
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hA : K*a=K*x+d*(K*y) := by dsimp [d]; rw [ha]; ring
  have hB : K*b=K*a+K*y := by rw [hb]; ring
  have hKy : K*y ≤ K*a := by
    have hy := Nat.le_mul_of_pos_left (K*y) hd
    omega
  have hsmall (i : ℕ) : R (i+1) ≤ R i+r k n := by
    simpa only [R,Nat.add_mul,one_mul] using r_add_le k (i*n) n (by omega)
  have interior (i : ℕ) (hlo : K*x+d ≤ i) (hhi : i+2 ≤ K*y) : R (i+1) ≤ R i+D := by
    let v := K*a-i
    let g := K*y-1
    have hiv : i+v=K*a := by dsimp [v]; omega
    have hig : i+1 ≤ g := by dsimp [g]; omega
    have hgp : g+1=K*y := by dsimp [g]; omega
    have hdg : d*(K*y)=d*g+d := by rw [← hgp,Nat.mul_succ]
    have hvg : v ≤ d*g := by omega
    have h1 := r_pack hk ((i+1)*n) (v*n) (g*n)
      (Nat.mul_le_mul_right n hig)
      (show v*n ≤ (k-2)*(g*n) from
        (Nat.mul_le_mul_right n hvg).trans_eq (Nat.mul_assoc _ _ _))
    have he : (i+1)*n+v*n+g*n = K*b*n := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    rw [he] at h1
    have h2 := r_add_le k (i*n) (v*n) (by omega)
    rw [← Nat.add_mul,hiv] at h2
    have hfull : R (i+1)+R v ≤ R (K*b) := h1
    have hcover : R (K*a) ≤ R i+R v := h2
    dsimp [D]
    omega
  have chain (j : ℕ) (hj : K*x+j ≤ K*y) :
      R (K*x+j) ≤ R (K*x)+j*D+(min j d + (if K*x+j=K*y then 1 else 0))*r k n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : K*x+j < K*y := by omega
      have prev := ih hp.le
      rw [ite_eq_right hp.ne, add_zero] at prev
      rw [Nat.succ_mul]
      by_cases hleft : j < d
      · have hh := hsmall (K*x+j)
        rw [Nat.add_assoc] at hh
        rw [Nat.min_eq_left hleft.le] at prev
        rw [Nat.min_eq_left (by omega : j+1 ≤ d), Nat.add_mul, Nat.succ_mul]
        omega
      · rw [Nat.min_eq_right (by omega : d ≤ j)] at prev
        rw [Nat.min_eq_right (by omega : d ≤ j+1),Nat.add_mul]
        split
        · simp only [one_mul]
          have hh := hsmall (K*x+j)
          rw [Nat.add_assoc] at hh
          omega
        · rename_i hne
          simp only [zero_mul,add_zero]
          have hh := interior (K*x+j) (by omega) (by omega)
          rw [Nat.add_assoc] at hh
          omega
  have hle := Nat.mul_le_mul_left K hxy
  have hj : K*x+(K*y-K*x)=K*y := by omega
  have h := chain (K*y-K*x) hj.le
  rw [hj,ite_eq_left rfl] at h
  have hc := Nat.mul_le_mul_right D (Nat.sub_le (K*y) (K*x))
  have hd' := Nat.mul_le_mul_right (r k n) (Nat.add_le_add_right (min_le_right (K*y-K*x) d) 1)
  change R (K*y) ≤ R (K*x)+(K*y)*D+(d+1)*r k n
  omega

private def Certificate (k a b : ℕ) : Prop :=
  ∃ t q : ℕ, 0 < t ∧ 0 < q ∧ ∀ n : ℕ,
    (q+1)*r k (a*(t*n)) ≤ q*r k (b*(t*n))

private theorem scaled {k a b A B : ℕ} (h : Certificate k a b) (ha : 0 < a)
    (hc : b*A ≤ a*B) : Certificate k A B := by
  obtain ⟨t,q,ht,hq,step⟩ := h
  refine ⟨a*t,q,Nat.mul_pos ha ht,hq,fun n => ?_⟩
  have hs := step (A*n)
  have len : b*(t*(A*n)) ≤ B*(a*t*n) := by
    calc
      _ = (b*A)*(t*n) := by ring
      _ ≤ (a*B)*(t*n) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  rw [show A*(a*t*n)=a*(t*(A*n)) by ring]
  exact hs.trans (Nat.mul_le_mul_left _ (r_mono k len))

private theorem seed {k : ℕ} (hk : 3 ≤ k) : Certificate k (k-2) (k-2+1) := by
  let d := k-2
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*(d+1)) (by decide : 1 < (2:ℕ))
  let K := 3^j
  have hK : 0 < K := by dsimp [K]; positivity
  let Q := 2*d*K
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨K,Q,hK,hQ,fun n => ?_⟩
  let U := r k (K*d*n)
  let V := r k (K*(d+1)*n)
  let D := V-U
  have hh := transfer hk d (d+1) 0 1 K n (by simp [d]) rfl (by decide)
  have hzero : r k 0 = 0 := r_zero k (by omega)
  have est : r k (K*n) ≤ K*D+(d+1)*r k n := by
    simpa only [Nat.mul_one, Nat.mul_zero,Nat.zero_mul,hzero,Nat.zero_add,d,D,U,V] using hh
  have hsmall : (2*(d+1))*r k n ≤ r k (K*n) :=
    (Nat.mul_le_mul_right _ hj.le).trans (scale_blocks hk j n)
  have hrest : r k (K*n) ≤ 2*K*D := by nlinarith only [est,hsmall]
  have hu : U ≤ Q*D := by
    have h1 := (cover_blocks hk d (K*n)).trans (Nat.mul_le_mul_left d hrest)
    simpa only [U,Q,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1
  have huv : U ≤ V := r_mono k (Nat.mul_le_mul_right n (Nat.mul_le_mul_left K (by omega)))
  have hd' : D+U=V := Nat.sub_add_cancel huv
  have endstep : (Q+1)*U ≤ Q*V := by rw [← hd']; nlinarith only [hu]
  simpa only [U,V,d,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using endstep

private theorem extend {k a b x y : ℕ} (hk : 3 ≤ k) (hx : 0 < x) (hxy : x ≤ y)
    (ha : a=x+(k-2)*y) (hb : b=a+y) (hi : Certificate k x y) : Certificate k a b := by
  obtain ⟨t,q,ht,hq,step⟩ := hi
  let d := k-2
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*q*(d+1)) (by decide : 1 < (2:ℕ))
  let K := 3^j*t
  have hK : 0 < K := by dsimp [K]; positivity
  let Q := 2*a*q*(K*y)
  have hQ : 0 < Q := by
    have hy : 0 < y := by omega
    have ha' : 0 < a := by omega
    dsimp [Q]
    positivity
  refine ⟨K,Q,hK,hQ,fun n => ?_⟩
  let X := r k (K*x*n)
  let Y := r k (K*y*n)
  let U := r k (K*a*n)
  let V := r k (K*b*n)
  let D := V-U
  have inner : (q+1)*X ≤ q*Y := by
    have hs := step (3^j*n)
    dsimp [X,Y,K]
    rw [show 3^j*t*x*n=x*(t*(3^j*n)) by ring,
      show 3^j*t*y*n=y*(t*(3^j*n)) by ring]
    exact hs
  have outer : Y ≤ X+(K*y)*D+(d+1)*r k n := transfer hk a b x y K n ha hb hxy
  have hsmall : 2*q*(d+1)*r k n ≤ X := by
    have scale : 3^j ≤ K*x :=
      (Nat.le_mul_of_pos_right _ ht).trans (Nat.le_mul_of_pos_right K hx)
    exact ((Nat.mul_le_mul_right _ hj.le).trans (scale_blocks hk j n)).trans
      (r_mono k (Nat.mul_le_mul_right n scale))
  have hxD : X ≤ 2*q*(K*y)*D := by
    have hh := Nat.mul_le_mul_left q outer
    nlinarith only [inner,hh,hsmall]
  have hUX : U ≤ a*X := by
    have hm := r_mono k (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right K hx))
    calc
      _ = r k (a*(K*n)) := by dsimp [U]; congr 1; ring
      _ ≤ _ := cover_blocks hk _ _
      _ ≤ _ := Nat.mul_le_mul_left a hm
  have hUD : U ≤ Q*D := by
    have h := hUX.trans (Nat.mul_le_mul_left a hxD)
    dsimp [Q]
    rwa [show 2*a*q*(K*y)*D=a*(2*q*(K*y)*D) by ring]
  have huv : U ≤ V := r_mono k (Nat.mul_le_mul_right n (Nat.mul_le_mul_left K (by omega)))
  have hd : D+U=V := Nat.sub_add_cancel huv
  have endstep : (Q+1)*U ≤ Q*V := by rw [← hd]; nlinarith only [hUD]
  simpa only [U,V,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using endstep

private theorem certificate_of_dilation {k : ℕ} (hk : 3 ≤ k) (a b : ℕ)
    (ha : 0 < a) (h : a*a < (k-2)*b*(b-a)) : Certificate k a b := by
  let d := k-2
  have hd : 0 < d := by dsimp [d]; omega
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    have hab : a < b := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn,Nat.mul_zero] at h
      omega
    let y := b-a
    have hsum : b=a+y := by dsimp [y]; omega
    have hy : 0 < y := by dsimp [y]; omega
    by_cases hwide : a ≤ d*y
    · refine scaled (seed hk) hd ?_
      change (d+1)*a ≤ d*b
      rw [hsum]
      nlinarith only [hwide]
    let x := a-d*y
    have hx : 0 < x := by dsimp [x]; omega
    have hxsum : a=x+d*y := by dsimp [x]; omega
    have hxsmall : x < a := by have := Nat.mul_pos hd hy; omega
    have hs : x*x + d*y*x < d*y*y := by
      change a*a < d*b*y at h
      rw [hsum,hxsum] at h
      nlinarith only [h]
    have hxy : x < y := by
      by_contra! hle
      have hg := Nat.mul_le_mul_left (d*y) hle
      omega
    have hnew : x*x < d*y*(y-x) := by
      have hback : y-x+x=y := Nat.sub_add_cancel hxy.le
      have hm := congrArg (fun t => d*y*t) hback
      nlinarith only [hm,hs]
    exact extend hk hx hxy.le hxsum hsum (ih x hxsmall y hx hnew)

/-- At every fixed length k≥3, dilations λ with (k−2)λ(λ−1)>1
increase the extremal cardinality by a fixed positive fraction. -/
theorem growth_above_threshold {k a b : ℕ} (hk : 3 ≤ k) (ha : 0 < a)
    (h : a*a < (k-2)*b*(b-a)) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ N : ℕ in atTop, c*r k N ≤ r k (b*N/a) := by
  obtain ⟨t,q,ht,hq,hc⟩ := certificate_of_dilation hk a b ha h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr : 1 < ((q+1 : ℕ) : ℝ)/q := by
    apply (lt_div_iff₀ hq').mpr
    push_cast
    linarith
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hr
  refine ⟨c,hc₁,?_⟩
  let m := a*t
  have hm : 0 < m := Nat.mul_pos ha ht
  have gap : 0 < ((q+1 : ℕ):ℝ)-c*q := by
    have hh := (lt_div_iff₀ hq').mp hc₂
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (((q+1 : ℕ):ℝ)*r k m/(((q+1 : ℕ):ℝ)-c*q))
  filter_upwards [(r_tendsto k hk).eventually (eventually_ge_atTop M)] with N hN
  have hlarge := (div_lt_iff₀ gap).mp (hM.trans_le (by exact_mod_cast hN : (M:ℝ) ≤ r k N))
  have hs := r_add_le k (m*(N/m)) (N%m) (by omega)
  rw [Nat.div_add_mod N m] at hs
  have hs' := hs.trans (Nat.add_le_add_left (r_mono k (Nat.mod_lt N hm).le) _)
  have hinner := hc (N/m)
  have hlen : (b*t)*(N/m) ≤ b*N/a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    calc
      _ = b*(m*(N/m)) := by dsimp [m]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le N m)
  have houter := Nat.mul_le_mul_left q (r_mono k hlen)
  rw [Nat.mul_assoc] at houter
  have hfin : (q+1)*r k N ≤ q*r k (b*N/a) + (q+1)*r k m := by
    have hmul := Nat.mul_le_mul_left (q+1) hs'
    rw [Nat.mul_add] at hmul
    change (q+1)*r k (a*(t*(N/m))) ≤ _ at hinner
    rw [← Nat.mul_assoc] at hinner
    change (q+1)*r k (m*(N/m)) ≤ _ at hinner
    omega
  have hreal : ((q+1 : ℕ):ℝ)*r k N ≤ (q:ℝ)*r k (b*N/a)+((q+1 : ℕ):ℝ)*r k m := by
    exact_mod_cast hfin
  apply le_of_mul_le_mul_right _ hq'
  nlinarith only [hlarge,hreal]

end Erdos142General
