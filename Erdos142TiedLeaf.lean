import Erdos142LeafPacking

/-! A ninth partial interval can reuse a positive fraction of one of eight
leaves. All nine come from a common three-term-progression-free source. -/

namespace Erdos142TiedLeaf
open Finset Filter Erdos142Partial Erdos142LeafPacking Erdos142DensityCells

private def src : Fin 9→ℕ := ![0,2,6,8,16,18,22,24,7]
private def dst : Fin 9→ℕ := ![0,2,10,16,32,34,38,40,15]
private def width (i : Fin 9) := if i.val=8 then 1 else 2
private def layout : Layout := ⟨src,dst,width,42⟩

private theorem fits : ∀i,layout.dst i+layout.width i≤layout.span := by decide
private theorem apart : ∀i j,i≠j →layout.dst i+layout.width i≤layout.dst j ∨
    layout.dst j+layout.width j≤layout.dst i := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem compatible : ∀i j k,layout.AllCompatible i j k := by
  unfold Layout.AllCompatible Layout.CompatibleFor
  decide

private def top (i : Fin 9) := if i.val ≥ 4 then 16 else 0
private def middle (i : Fin 9) := if i.val%4≥2 then 6 else 0
private def last (i : Fin 9) := if i.val%2=1 then 2 else 0

private theorem lower {A : Finset ℕ} (af : ThreeAPFree (A : Set ℕ)) {m : ℕ}
    (inside : A⊆range (26*m)) (i : Fin 9) (hi : i.val≠8) :
    A.card≤(layout.part m A A i).card + rothNumberNat (16*m) +
      rothNumberNat (6*m)+rothNumberNat (2*m) := by
  have h1 := crop af 0 10 16 (top i) m (by unfold top; split <;> simp)
  have h2 := crop af (top i) 4 6 (middle i) m (by unfold middle; split <;> simp)
  have h3 := crop af (top i+middle i) 2 2 (last i) m (by unfold last; split <;> simp)
  have full : mass A 0 (26*m)=A.card := by simp [mass,Finset.inter_eq_left.mpr inside]
  have coord : ∀i : Fin 9,i.val≠8 → src i=top i+middle i+last i := by decide
  rw [Layout.part_mass_all]
  change A.card ≤ mass A (src i*m) (width i*m)+_+_+_
  simp only [width,ite_eq_right hi,coord i hi]
  norm_num at h1 h2 h3
  omega

private theorem extra {A : Finset ℕ} (af : ThreeAPFree (A : Set ℕ)) {m : ℕ}
    (inside : A⊆range (26*m)) :
    A.card≤(layout.part m A A 8).card+rothNumberNat (16*m)+rothNumberNat (6*m)+
      rothNumberNat (2*m)+rothNumberNat m := by
  have prev := lower af inside 2 (by decide)
  have crop' := crop af 6 1 1 1 m (Or.inr rfl)
  rw [Layout.part_mass_all] at prev ⊢
  change A.card≤mass A (6*m) (2*m)+_+_+_ at prev
  change A.card≤mass A (7*m) (1*m)+_+_+_+_
  norm_num at crop' ⊢
  omega

/-- A dyadically decreasing shift reaches an endpoint with logarithmically
many uses of the parent increment. -/
theorem approach (a y h m : ℕ) (ya : y≤a) (ly : 2^h≤y)
    (room : 2*a+3*2^h≤4*y) :
    rothNumberNat ((y-1)*m) ≤ rothNumberNat ((y-2^h)*m)+
      h*(rothNumberNat ((a+y)*m)-rothNumberNat (a*m)) := by
  let R (t : ℕ) := rothNumberNat (t*m)
  let D := R (a+y)-R a
  change R (y-1) ≤ R (y-2^h)+h*D
  induction h with
  | zero => simp
  | succ h ih =>
    let t := 2^h
    rw [pow_succ'] at ly room
    change 2*t≤y at ly
    have hh := ih (by omega) (by omega)
    let i := y-2*t
    let z := a-i
    have iz : i+z=a := by dsimp [z,i]; omega
    have len : i+t+z+max (i+t) z≤a+y := by
      rw [Nat.add_right_comm i t z,iz]
      have mx : max (i+t) z≤ y-t := max_le (by dsimp [i]; omega) (by
        dsimp [i,z,t] at *
        omega)
      omega
    have cv : R a ≤ R i + R z := by
      have q := rothNumberNat_add_le (i*m) (z*m)
      rwa [←Nat.add_mul,iz] at q
    have pk : R (i+t)+R z≤R (a+y) := by
      have pp := roth_two_clusters ((i+t)*m) (z*m)
      apply pp.trans (rothNumberNat.monotone ?_)
      simpa [Nat.add_mul,max_mul] using Nat.mul_le_mul_right m len
    have mon : R a≤R (a+y) := rothNumberNat.monotone (Nat.mul_le_mul_right m (by omega))
    have aa : R a+D=R (a+y) := Nat.add_sub_of_le mon
    have yy : i+t=y-t := by dsimp [i]; omega
    rw [yy] at pk
    change R (y-1)≤R (y-t)+h*D at hh
    rw [pow_succ',show (h+1)*D=h*D+D by ring]
    change R (y-1)≤R i+(h*D+D)
    omega

theorem digits (j n : ℕ) : 2^j*rothNumberNat n≤rothNumberNat (3^j*n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := roth_ternary_digits (3^j*n)
    rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans step

private def S : ℕ := 1073741824

/-- Unrestricted finite inequality, with all lengths integral. -/
theorem finite_growth (n : ℕ) :
    10000001*rothNumberNat ((13*(36*S))*n) ≤
      10000000*rothNumberNat ((21*(36*S))*n) := by
  let m := 36*n
  let H := (18*S)*n
  let R (i : ℕ) := rothNumberNat (i*H)
  let X := R 26
  let Y := R 42
  let D := Y-X
  have top : X+D=Y := Nat.add_sub_of_le (rothNumberNat.monotone
    (Nat.mul_le_mul_right H (by decide : 26≤42)))
  have e : 262144*rothNumberNat m ≤ R 2 := by
    apply (digits 18 m).trans (rothNumberNat.monotone ?_)
    dsimp only [R,H,m,S]; omega
  have split : X≤R 10+R 16 := by
    have q := rothNumberNat_add_le (10*H) (16*H)
    simpa only [←Nat.add_mul] using q
  have base : 2*R 14≤Y := doubled 14 42 H (by decide)
  have inner : 2*R 5≤R 16 := doubled 5 16 H (by decide)
  have terminal : 2*R 2≤R 6 := doubled 2 6 H (by decide)
  have half : 10*R 1≤9*R 2 := by
    have hh := roth_cluster_growth 2 (S*n) (by decide)
    simpa [R,H,←Nat.mul_assoc] using hh
  have e₁ := approach (13*S) (8*S) 30 m (by decide) (by decide) (by decide)
  have e₂ := approach (5*S) (3*S) 29 m (by decide) (by decide) (by decide)
  have add1 := rothNumberNat_add_le ((8*S-1)*m) m
  have add2 := rothNumberNat_add_le ((3*S-1)*m) m
  have d₁ : R 16 ≤ R 14+30*D+rothNumberNat m := by
    have chain := add1.trans (Nat.add_le_add_right e₁ _)
    rw [show (8*S-1)*m+m=8*S*m by dsimp [S]; omega] at chain
    norm_num [R,D,X,Y,H,m,S,←Nat.mul_assoc] at chain ⊢
    exact chain
  have d₂ : R 6 ≤ R 5+29*(R 16-R 10)+rothNumberNat m := by
    have chain := add2.trans (Nat.add_le_add_right e₂ _)
    rw [show (3*S-1)*m+m=3*S*m by dsimp [S]; omega] at chain
    norm_num [R,H,m,S,←Nat.mul_assoc] at chain ⊢
    exact chain
  obtain ⟨A,sub,card,af⟩ := rothNumberNat_spec (26*H)
  have ca : A.card=X := card
  let tail := R 16+R 6+R 2
  let t := X-tail
  have each (i : Fin 9) : (if i.val=8 then t-R 1 else t)≤(layout.part H A A i).card := by
    by_cases eq : i.val=8
    · have id : i=8 := Fin.ext eq
      subst i
      have h := extra af sub
      change A.card≤(layout.part H A A 8).card+R 16+R 6+R 2+rothNumberNat H at h
      have one : R 1=rothNumberNat H := by simp [R]
      rw [ite_eq_left (by decide : (8:Fin 9).val=8)]
      dsimp only [t,tail]
      omega
    · have hx := lower af sub i eq
      change A.card≤(layout.part H A A i).card+R 16+R 6+R 2 at hx
      simp only [ite_eq_right eq]
      dsimp only [t,tail]
      omega
  have total := (sum_le_sum (s:=univ) (fun i _=>each i)).trans (layout.packing_all fits apart compatible H A af)
  have sum : (∑i : Fin 9, if i.val=8 then t-R 1 else t)=8*t+(t-R 1) := by
    simp [Fin.sum_univ_succ]; omega
  rw [sum] at total
  change 8*t+(t-R 1)≤Y at total
  dsimp only [t,tail] at total
  have calc' : 10000001*X≤10000000*Y := by omega
  simpa only [X,Y,R,H,←Nat.mul_assoc] using calc'

/-- The endpoint itself admits a uniform gain. -/
theorem growth : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*rothNumberNat N≤rothNumberNat (21*N/13) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (by norm_num : (1:ℝ)<10000001/10000000)
  refine ⟨c,hc,?_⟩
  have h := roth_growth_eventually (a:=21*(36*S)) (b:=13*(36*S)) (q:=10000000)
    (p:=10000001) (by decide) (by decide) finite_growth hc'
  filter_upwards [h] with N hn
  rwa [show 21*(36*S)*N/(13*(36*S))=21*N/13 by dsimp only [S]; omega] at hn

end Erdos142TiedLeaf
