import Erdos142GrowthTransfer

/-! Uniform growth of the Roth number at every dilation above the golden ratio. -/

open Filter

namespace Erdos142Partial

/-- A fixed integer multiple clears endpoints in the finite interval estimates. -/
private def GrowthCertificate (a b : ℕ) : Prop :=
  ∃ t q : ℕ, 0 < t ∧ 0 < q ∧ ∀ n : ℕ,
    (q+1)*rothNumberNat (a*(t*n)) ≤ q*rothNumberNat (b*(t*n))

private theorem cover_blocks (a n : ℕ) :
    rothNumberNat (a*n) ≤ a*rothNumberNat n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

private theorem doubling_certificate {a b : ℕ} (h : 2*a ≤ b) : GrowthCertificate a b := by
  refine ⟨18, 9, by decide, by decide, fun n => ?_⟩
  have hg := roth_cluster_growth 2 (a*n) (by decide)
  norm_num at hg
  have length : 36*(a*n) ≤ b*(18*n) := by
    calc
      _ = (2*a)*(18*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have hmono := Nat.mul_le_mul_left 9 (rothNumberNat.monotone length)
  rw [show a*(18*n)=18*(a*n) by ring]
  exact hg.trans hmono

private theorem extend_certificate {a b x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : x+y=a) (hb : a+y=b) (hi : GrowthCertificate x y) : GrowthCertificate a b := by
  obtain ⟨t,q,ht,hq,step⟩ := hi
  obtain ⟨m,hm⟩ := (rothNumber_tendsto.eventually (eventually_ge_atTop (4*q))).exists
  let K := 2*(m+1)*t
  have hK : 2 ≤ K := by
    dsimp [K]
    nlinarith [Nat.zero_le (m*t)]
  let Q := 2*a*q*(K*y)
  have hQ : 0 < Q := by
    have hy : 0 < y := by omega
    have ha' : 0 < a := by omega
    dsimp [Q]
    positivity
  refine ⟨K,Q,by omega,hQ,fun n => ?_⟩
  let X := rothNumberNat ((K*x)*n)
  let Y := rothNumberNat ((K*y)*n)
  let U := rothNumberNat ((K*a)*n)
  let V := rothNumberNat ((K*b)*n)
  let D := V-U
  have hinner : (q+1)*X ≤ q*Y := by
    have hs := step (2*(m+1)*n)
    dsimp [X,Y,K]
    rw [show 2*(m+1)*t*x*n=x*(t*(2*(m+1)*n)) by ring,
      show 2*(m+1)*t*y*n=y*(t*(2*(m+1)*n)) by ring]
    exact hs
  have htransfer : Y ≤ X+(K*y)*D+2*rothNumberNat n :=
    roth_plateau_transfer a b x y K n ha hb hxy hK
  have hsmall : 4*q*rothNumberNat n ≤ X := by
    have scale : 2*m ≤ K*x := by
      calc
        2*m ≤ 2*(m+1) := by omega
        _ ≤ K := Nat.le_mul_of_pos_right _ ht
        _ ≤ K*x := Nat.le_mul_of_pos_right _ hx
    exact ((Nat.mul_le_mul_right _ hm).trans (roth_product_le m n)).trans
      (rothNumberNat.monotone (Nat.mul_le_mul_right n scale))
  have hxD : X ≤ (2*q*(K*y))*D := by
    have hh := Nat.mul_le_mul_left q htransfer
    nlinarith only [hinner,hh,hsmall]
  have hUX : U ≤ a*X := by
    have hm' := rothNumberNat.monotone
      (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right K hx))
    calc
      _ = rothNumberNat (a*(K*n)) := by dsimp [U]; congr 1; ring
      _ ≤ _ := cover_blocks _ _
      _ ≤ _ := Nat.mul_le_mul_left a hm'
  have hUD : U ≤ Q*D := by
    have h := hUX.trans (Nat.mul_le_mul_left a hxD)
    dsimp [Q]
    rwa [show 2*a*q*(K*y)*D=a*(2*q*(K*y)*D) by ring]
  have huv : U ≤ V := rothNumberNat.monotone
    (Nat.mul_le_mul_right n (Nat.mul_le_mul_left K (by omega)))
  have hd : D+U=V := Nat.sub_add_cancel huv
  have endstep : (Q+1)*U ≤ Q*V := by
    rw [← hd]
    nlinarith only [hUD]
  simpa only [U,V,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using endstep

private theorem golden_certificate (a b : ℕ) (ha : 0 < a)
    (hgold : a*a+a*b < b*b) : GrowthCertificate a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases hbig : 2*a ≤ b
    · exact doubling_certificate hbig
    have hab : a < b := by
      by_contra! h
      have := Nat.mul_self_le_mul_self h
      omega
    let x := 2*a-b
    let y := b-a
    have hx : 0 < x := by dsimp [x]; omega
    have hsmall : x < a := by dsimp [x]; omega
    have hsum : x+y=a := by dsimp [x,y]; omega
    have hsum' : a+y=b := by dsimp [y]; omega
    have hnew : x*x+x*y < y*y := by
      rw [← hsum', ← hsum] at hgold
      nlinarith only [hgold]
    have hxy : x ≤ y := by
      by_contra! h
      have := Nat.mul_self_le_mul_self h.le
      omega
    exact extend_certificate hx hxy hsum hsum' (ih x hsmall y hx hnew)

/-- For every rational dilation b/a above the golden ratio the relative
increase of the three-term extremal function is bounded below by a positive
constant at every sufficiently large integer length. -/
theorem roth_growth_above_golden_ratio {a b : ℕ} (ha : 0 < a)
    (hgold : a*a+a*b < b*b) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*rothNumberNat N ≤ rothNumberNat (b*N/a) := by
  obtain ⟨t,q,ht,hq,h⟩ := golden_certificate a b ha hgold
  have hr : 1 < ((q+1 : ℕ) : ℝ)/q := by
    apply (lt_div_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr
    push_cast
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  refine ⟨c,hc,?_⟩
  have hfinite (n : ℕ) : (q+1)*rothNumberNat ((a*t)*n) ≤ q*rothNumberNat ((b*t)*n) := by
    simpa only [Nat.mul_assoc] using h n
  have hh := roth_growth_eventually (Nat.mul_pos ha ht) hq hfinite hc'
  filter_upwards [hh] with N hN
  have length : (b*t)*N/(a*t) = b*N/a := by
    rw [show b*t*N=b*N*t by ring, Nat.mul_div_mul_right _ _ ht]
  simpa only [length] using hN

end Erdos142Partial
