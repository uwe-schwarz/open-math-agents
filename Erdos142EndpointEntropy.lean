import Erdos142EndpointModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Entropy of the extrapolated point under an exact uniform-marginal
coupling, normalized as the deficit from the prime-field uniform law. -/
namespace Erdos142EndpointEntropy
open Finset Erdos142General Erdos142EndpointModel Erdos142BoundedTransport
open scoped Classical
noncomputable section

private theorem part_log {p u v M : ℝ} (hp : 0<p) (hu : 0≤u) (hv : 0≤v)
    (bound : p*u≤M) : u*Real.log (p*(u+v))≤u*Real.log M+v := by
  rcases hu.eq_or_lt with h|h
  · simp [←h,hv]
  have pu := mul_pos hp h
  have ratio : 0<(u+v)/u := div_pos (by linarith) h
  have split : p*(u+v)=(p*u)*((u+v)/u) := by field_simp
  rw [split,Real.log_mul pu.ne' ratio.ne',mul_add]
  have lm := mul_le_mul_of_nonneg_left (Real.log_le_log pu bound) hu
  have lr := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hu
  have eq : u*((u+v)/u-1)=v := by field_simp; ring
  linarith

private theorem two_parts {G : Type*} [Fintype G] {p M B : ℝ}
    (hp : 0<p) (hm : 1≤M) (u v : G→ℝ)
    (up : ∀i,0≤u i) (vp : ∀i,0≤v i)
    (ub : ∀i,p*u i≤M) (vb : ∀i,p*v i≤B)
    (total : (∑i,u i)+(∑i,v i)=1) :
    (∑i,(u i+v i)*Real.log (p*(u i+v i)))≤Real.log M+1+(∑i,v i)*Real.log B := by
  have part (i : G) : (u i+v i)*Real.log (p*(u i+v i)) ≤
      (u i*Real.log M+v i)+(v i*Real.log B+u i) := by
    have pos := part_log hp (up i) (vp i) (ub i)
    have neg := part_log hp (vp i) (up i) (vb i)
    rw [add_comm (v i) (u i)] at neg
    linarith
  have s := sum_le_sum (s:=univ) (fun i _=>part i)
  simp only [sum_add_distrib,←sum_mul] at s
  have vu : 0≤∑i,v i := sum_nonneg (fun i _=>vp i)
  have le : (∑i,u i)*Real.log M≤Real.log M := by
    apply mul_le_of_le_one_left (Real.log_nonneg hm)
    linarith
  linarith

/-- An ordinary probability, with output operation 2x−y. An integer matrix
with common row and column sum b gives both endpoints uniform on A. -/
def probability {P : ℕ} (A : Finset ℕ) (W : A→A→ℕ) (b : ℕ) (d : ZMod P) : ℝ :=
  (hist (fun x y : A => 2*(x.val : ZMod P)-(y.val : ZMod P)) W d : ℝ) /
    ((b:ℝ)*A.card)

theorem entropy_bound {k P N : ℕ} [Fact P.Prime] (hk : 3≤k) (scale : P≤4*N)
    (A : Finset ℕ) (ha : A.Nonempty) (guard : 2*A.sup id<P)
    (free : APFree k A) (j : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∃ W : A→A→ℕ,
      (∀x,(∑y,W x y)=b) ∧ (∀y,(∑x,W x y)=b) ∧
      ∑ d : ZMod P, probability A W b d*Real.log (P*probability A W b d) ≤
        Real.log (128*(3:ℝ)^j+1)+1+
          ((2:ℝ)*r k N/(2^j*A.card))*Real.log ((P:ℝ)/A.card) := by
  classical
  obtain ⟨L,hL,U,V,row,col,err,cap⟩ := diffuse hk scale A ha guard free j
  let op (x y : A) := 2*(x.val : ZMod P)-(y.val : ZMod P)
  change ∀ d, hist op U d≤L*((128*3^j+1)*A.card) ∧ hist op V d≤L*P at cap
  let b := L*P
  let W (x y : A) := U x y+V x y
  have pp : 0<P := (Fact.out : P.Prime).pos
  have aa : 0<A.card := card_pos.mpr ha
  have bp : 0<b := Nat.mul_pos hL pp
  let total := (b:ℝ)*A.card
  have tp : 0 < total := mul_pos (by exact_mod_cast bp) (by exact_mod_cast aa)
  let u (d : ZMod P) := (hist op U d : ℝ)/total
  let v (d : ZMod P) := (hist op V d : ℝ)/total
  have eq (d : ZMod P) : probability A W b d=u d+v d := by
    change (hist op (fun x y=>U x y+V x y) d:ℝ)/total=_
    rw [hist_add,Nat.cast_add,add_div]
  have up (d : ZMod P) : 0≤u d := div_nonneg (Nat.cast_nonneg _) tp.le
  have vp (d : ZMod P) : 0≤v d := div_nonneg (Nat.cast_nonneg _) tp.le
  have ub (d : ZMod P) : (P:ℝ)*u d≤128*(3:ℝ)^j+1 := by
    change (P:ℝ)*(_/total)≤_
    rw [←mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    have c : (hist op U d:ℝ)≤L*((128*(3:ℝ)^j+1)*A.card) := by exact_mod_cast (cap d).1
    have m := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg P)
    dsimp [total,b]
    push_cast
    nlinarith only [m]
  have vb (d : ZMod P) : (P:ℝ)*v d≤(P:ℝ)/A.card := by
    change (P:ℝ)*(_/total)≤_
    rw [←mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    have c : (hist op V d:ℝ)≤L*P := by exact_mod_cast (cap d).2
    have ac : (A.card:ℝ)≠0 := by exact_mod_cast aa.ne'
    have e : (P:ℝ)/A.card*total=P*(L*P : ℕ) := by
      dsimp [total,b]
      push_cast
      field_simp
    rw [e]
    exact_mod_cast Nat.mul_le_mul_left P (cap d).2
  have normalization : (∑i,u i)+(∑i,v i)=1 := by
    have count : (∑x,∑y,U x y)+(∑x,∑y,V x y) = b*A.card := by
      have s := sum_congr (s₁:=univ) rfl (fun x _=>row x)
      simpa [b,sum_add_distrib,mul_comm] using s
    simp only [u,v,←sum_div,←Nat.cast_sum,←Nat.cast_add,←add_div,hist_sum]
    rw [count,Nat.cast_mul]
    simpa [total] using div_self tp.ne'
  have ap : A.card≤P := by
    have sub : A⊆range P := by
      intro w hw
      have l : w≤A.sup id := le_sup (f:=id) hw
      exact mem_range.mpr (by omega)
    simpa using card_le_card sub
  have aR : 0<(A.card:ℝ) := by exact_mod_cast aa
  have bn : 0≤Real.log ((P:ℝ)/A.card) :=
    Real.log_nonneg ((one_le_div aR).mpr (by exact_mod_cast ap))
  have vm : (∑i,v i)≤(2:ℝ)*r k N/(2^j*A.card) := by
    simp only [v,←sum_div,←Nat.cast_sum,hist_sum]
    apply (div_le_div_iff₀ tp (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) _) aR)).mpr
    have e : (2:ℝ)^j*(∑x,∑y,V x y : ℕ)≤L*P*(2*(r k N:ℝ)) := by exact_mod_cast err
    dsimp only [total,b]
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right e aR.le]
  refine ⟨b,bp,W,row,col,?_⟩
  simp_rw [eq]
  have pr : (0:ℝ)<P := by exact_mod_cast pp
  have mr : (1:ℝ)≤128*3^j+1 := by
    have : (0:ℝ)≤128*3^j := by positivity
    linarith
  exact (two_parts pr mr
    u v up vp ub vb normalization).trans
    (by linarith only [mul_le_mul_of_nonneg_right vm bn])

/-- The entropy deficit of the extrapolated point grows at most logarithmically
in the original density loss, apart from the explicit extremality factor. -/
theorem logarithmic {k P N : ℕ} [Fact P.Prime] (hk : 3≤k) (scale : P≤4*N)
    (A : Finset ℕ) (ha : A.Nonempty) (guard : 2*A.sup id<P)
    (free : APFree k A) :
    ∃ b : ℕ, 0<b ∧ ∃ W : A→A→ℕ,
      (∀x,(∑y,W x y)=b) ∧ (∀y,(∑x,W x y)=b) ∧
      ∑ d : ZMod P, probability A W b d*Real.log (P*probability A W b d) ≤
        Real.log 513+2*Real.log (1+Real.log ((P:ℝ)/A.card))+1+
          2*(r k N:ℝ)/A.card := by
  classical
  have ap : A.card≤P := by
    have sub : A⊆range P := by
      intro x hx
      have l : x≤A.sup id := le_sup (f:=id) hx
      exact mem_range.mpr (by omega)
    simpa using card_le_card sub
  have aa : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  let D := Real.log ((P:ℝ)/A.card)
  have d0 : 0≤D := Real.log_nonneg ((one_le_div aa).mpr (by exact_mod_cast ap))
  have dd : 0<1+D := by linarith
  have ex : ∃ j : ℕ, 1+D≤(2:ℝ)^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1+D) (by norm_num : 1<(2:ℝ))
    exact ⟨j,hj.le⟩
  let j := Nat.find ex
  have lower : 1+D≤(2:ℝ)^j := Nat.find_spec ex
  have upper : (2:ℝ)^j≤2*(1+D) := by
    cases eq : j with
    | zero => simp; linarith
    | succ i =>
      have before : i<j := by omega
      have := Nat.find_min ex before
      rw [pow_succ]; push Not at this; linarith
  obtain ⟨b,bp,W,row,col,h⟩ := entropy_bound hk scale A ha guard free j
  refine ⟨b,bp,W,row,col,h.trans ?_⟩
  have three : (3:ℝ)^j≤((2:ℝ)^j)^2 := by
    calc
      _ ≤ (4:ℝ)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by rw [←pow_mul,show j*2=2*j by omega,pow_mul]; norm_num
  have sq := mul_self_le_mul_self (pow_nonneg (by norm_num : (0:ℝ)≤2) j) upper
  have mt : 128*(3:ℝ)^j+1≤513*(1+D)^2 := by nlinarith [sq,three,sq_nonneg D]
  have lm := Real.log_le_log (by positivity) mt
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ dd.ne'),Real.log_pow] at lm
  have hfrac : (2:ℝ)*r k N/(2^j*A.card)*D ≤ 2*(r k N:ℝ)/A.card := by
    rcases le_or_gt (2*(r k N:ℝ)) 0 with zn|zp
    · have z : (r k N:ℝ)=0 := by have := Nat.cast_nonneg (r k N) (α:=ℝ); linarith
      simp [z]
    · rw [div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos (by positivity) aa) aa]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show D≤(2:ℝ)^j by linarith) zp.le) aa.le]
  change _≤Real.log 513+2*Real.log (1+D)+1+2*(r k N:ℝ)/A.card
  change Real.log (128*(3:ℝ)^j+1)+1+(2:ℝ)*r k N/(2^j*A.card)*D≤_
  norm_num at lm
  linarith

end
end Erdos142EndpointEntropy
