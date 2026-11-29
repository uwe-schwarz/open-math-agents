import Erdos142LeafPacking

/-! A family of translated leaves with dilation tending to 21/13.
Every one of the eight source intervals is used once. The new interval
has one unit of width at every parameter value. -/

namespace Erdos142LeafFamily
open Finset Filter Erdos142Partial Erdos142LeafPacking Erdos142DensityCells

private abbrev Coeff := ℕ × ℕ
private def eval (t : ℕ) : Coeff →+ ℕ where
  toFun v := v.1+v.2*t
  map_zero' := by simp
  map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; change a+c+(b+d)*t=(a+b*t)+(c+d*t)
                 rw [Nat.add_mul]; omega

private theorem eval_le (t : ℕ) {x y : Coeff} (h : x ≤ y) : eval t x ≤ eval t y :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

private def s : Fin 9 → Coeff := ![(0,0),(10048,1),(30097,3),(40145,4),(80243,8),
  (90291,9),(110340,11),(120388,12),(0,0)]
private def d : Fin 9 → Coeff := ![(0,0),(10048,1),(50122,5),(80195,8),(160343,16),
  (170391,17),(190440,19),(200488,20),(40096,4)]
private def w (i : Fin 9) : Coeff := if i.val=8 then (1,0) else (10000,1)
private def span : Coeff := (210632,21)

private def chart (t : ℕ) : Layout := ⟨fun i => eval t (s i),fun i => eval t (d i),
  fun i => eval t (w i),eval t span⟩

private theorem fit : ∀ i, d i+w i ≤ span := by decide
private theorem separated : ∀ i j, i≠j → d i+w i≤d j ∨ d j+w j≤d i := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem diagram : ∀ i j k, d i+w i+d k+w k≤d j+d j ∨
    d j+w j+d j+w j≤d i+d k ∨ (i=j ∧ j=k) ∨
    (i.val≠8 ∧ j.val≠8 ∧ k.val≠8 ∧ d i+d k+s j+s j=s i+s k+d j+d j ∧
      (s i+w i≤s j ∨ s j+w j≤s i ∨ s k+w k≤s j ∨ s j+w j≤s k)) := by decide

private theorem compatible (t : ℕ) (i j k : Fin 9) : (chart t).Compatible i j k := by
  rcases diagram i j k with q|q|q|⟨a,b,c,f,m⟩
  · exact Or.inl (by simpa [chart] using eval_le t q)
  · exact Or.inr (Or.inl (by simpa [chart] using eval_le t q))
  · exact Or.inr (Or.inr (Or.inl q))
  · refine Or.inr (Or.inr (Or.inr ⟨a,b,c,?_,?_⟩))
    · simpa [chart] using congrArg (eval t) f
    · rcases m with h|h|h|h
      · exact Or.inl (by simpa [chart] using eval_le t h)
      · exact Or.inr (Or.inl (by simpa [chart] using eval_le t h))
      · exact Or.inr (Or.inr (Or.inl (by simpa [chart] using eval_le t h)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [chart] using eval_le t h)))

private theorem packed (t n : ℕ) {A E : Finset ℕ} (af : ThreeAPFree (A : Set ℕ))
    (ef : ThreeAPFree (E : Set ℕ)) :
    ∑ i : Fin 9, ((chart t).part n A E i).card ≤ rothNumberNat ((chart t).span*n) := by
  apply (chart t).packing _ _ (compatible t) n A E af ef
  · intro i
    simpa [chart] using eval_le t (fit i)
  · intro i j ne
    rcases separated i j ne with h|h
    · exact Or.inl (by simpa [chart] using eval_le t h)
    · exact Or.inr (by simpa [chart] using eval_le t h)

private def x₃ (t : ℕ) := 10000+t
private def y₃ (t : ℕ) := x₃ t+48
private def x₂ (t : ℕ) := x₃ t+y₃ t
private def y₂ (t : ℕ) := x₃ t+2*y₃ t+1
private def x₁ (t : ℕ) := x₂ t+y₂ t
private def y₁ (t : ℕ) := x₂ t+2*y₂ t+1
private def a (t : ℕ) := x₁ t+y₁ t
private def b (t : ℕ) := x₁ t+2*y₁ t+1

private def first (t : ℕ) (i : Fin 9) := if (4 : ℕ) ≤ i.val ∧ i.val < 8 then y₁ t else 0
private def second (t : ℕ) (i : Fin 9) := if i.val=2 ∨ i.val=3 ∨ i.val=6 ∨ i.val=7 then y₂ t else 0
private def third (t : ℕ) (i : Fin 9) := if i.val=1 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 then y₃ t else 0

private theorem root_length (t : ℕ) : a t=130388+13*t := by
  unfold a x₁ y₁ x₂ y₂ x₃ y₃ x₃; omega
private theorem outer_length (t : ℕ) : b t=210632+21*t := by
  unfold b x₁ y₁ x₂ y₂ x₃ y₃ x₃; omega

private theorem source (t : ℕ) (i : Fin 9) :
    (chart t).src i=first t i+second t i+third t i := by
  fin_cases i <;> simp [chart,s,eval,first,second,third,y₁,x₂,y₂,x₃,y₃] <;> omega

private theorem width_eq (t : ℕ) {i : Fin 9} (hi : i.val≠8) : (chart t).width i=x₃ t := by
  simp [chart,w,hi,x₃,eval]

private theorem leaf (t n : ℕ) {A E : Finset ℕ} (sub : A ⊆ range (a t*n))
    (af : ThreeAPFree (A : Set ℕ)) {i : Fin 9} (hi : i.val≠8) :
    A.card ≤ ((chart t).part n A E i).card+rothNumberNat (y₁ t*n)+
      rothNumberNat (y₂ t*n)+rothNumberNat (y₃ t*n) := by
  have H₁ := crop af 0 (x₁ t) (y₁ t) (first t i) n (by unfold first; split <;> simp)
  have H₂ := crop af (first t i) (x₂ t) (y₂ t) (second t i) n
    (by unfold second; split <;> simp)
  have H₃ := crop af (first t i+second t i) (x₃ t) (y₃ t) (third t i) n
    (by unfold third; split <;> simp)
  have all : mass A 0 (a t*n) = A.card := by simp [mass,Finset.inter_eq_left.mpr sub]
  simp only [Nat.zero_add,Nat.zero_mul] at H₁
  change mass A 0 (a t*n) ≤ _ at H₁
  rw [all] at H₁
  change mass A (first t i*n) (x₁ t*n) ≤ _ at H₂
  change mass A ((first t i+second t i)*n) (x₂ t*n) ≤ _ at H₃
  rw [(chart t).part_mass hi,source,width_eq t hi]
  omega

private theorem hole (t n : ℕ) {A E : Finset ℕ} (sub : E ⊆ range n) :
    (chart t).part n A E 8 = E := by
  have sw : (chart t).width 8=1 := by simp [chart,w,eval]
  have ss : (chart t).src 8=0 := by simp [chart,s,eval]
  have ei : (8 : Fin 9).val=8 := by decide
  ext m
  rw [Layout.part,mem_filter,mem_range,sw,ss,Nat.zero_mul,Nat.zero_add,Nat.one_mul,ite_eq_left ei]
  exact ⟨fun h => h.2,fun h => ⟨mem_range.mp (sub h),h⟩⟩

/-- Each parameter yields a positive multiplicative increment for an explicit pair of lengths. -/
theorem finite_family (t : ℕ) : ∃ Q : ℕ, 0<Q ∧ ∀ n : ℕ,
    (Q+1)*rothNumberNat ((130388+13*t)*n) ≤ Q*rothNumberNat ((210632+21*t)*n) := by
  let k₁ := y₁ t-x₁ t
  let k₂ := (y₂ t-x₂ t)*k₁
  let k₃ := (y₃ t-x₃ t)*k₂
  let C := 7+14*k₁+12*k₂+8*k₃
  let Q := a t*(C+1)
  have pos : 0<a t := by rw [root_length]; omega
  have ord₁ : x₁ t ≤ y₁ t := by unfold x₁ y₁; omega
  have ord₂ : x₂ t ≤ y₂ t := by unfold x₂ y₂; omega
  have ord₃ : x₃ t ≤ y₃ t := by unfold y₃; omega
  refine ⟨Q,Nat.mul_pos pos (by omega),fun n => ?_⟩
  let R := fun j => rothNumberNat (j*n)
  let X := R (a t)
  let Y := R (b t)
  let D := Y-X
  let tail := R (y₁ t)+R (y₂ t)+R (y₃ t)
  have mono : Monotone R := fun _ _ h => rothNumberNat.monotone (Nat.mul_le_mul_right _ h)
  have top : X+D=Y := Nat.add_sub_of_le (mono (by unfold a b; omega : a t ≤ b t))
  have d₁ : R (y₁ t)-R (x₁ t) ≤ k₁*D := Erdos142SubGolden.increment ord₁ n
  have d₂' := Erdos142SubGolden.increment ord₂ n
  change R (y₂ t)-R (x₂ t) ≤ (y₂ t-x₂ t)*(R (y₁ t)-R (x₁ t)) at d₂'
  have d₂ : R (y₂ t)-R (x₂ t) ≤ k₂*D := by
    simpa only [k₂,Nat.mul_assoc] using d₂'.trans (Nat.mul_le_mul_left _ d₁)
  have d₃' := Erdos142SubGolden.increment ord₃ n
  change R (y₃ t)-R (x₃ t) ≤ (y₃ t-x₃ t)*(R (y₂ t)-R (x₂ t)) at d₃'
  have d₃ : R (y₃ t)-R (x₃ t) ≤ k₃*D := by
    simpa only [k₃,Nat.mul_assoc] using d₃'.trans (Nat.mul_le_mul_left _ d₂)
  have p₁ : 2*R (x₁ t) ≤ Y := doubled _ _ n (by unfold b; omega)
  have p₂ : 2*R (x₂ t) ≤ R (y₁ t) := doubled _ _ n (by unfold y₁; omega)
  have p₃ : 2*R (x₃ t) ≤ R (y₂ t) := doubled _ _ n (by unfold y₂; omega)
  have shrink : 8*tail ≤ 7*X+C*D := by
    simp only [C,Nat.add_mul,Nat.mul_assoc,tail]
    omega
  obtain ⟨A,subA,sizeA,freeA⟩ := rothNumberNat_spec (a t*n)
  obtain ⟨E,subE,sizeE,freeE⟩ := rothNumberNat_spec n
  have ex : A.card=X := sizeA
  let l := X-tail
  have each (i : Fin 9) : (if i.val=8 then E.card else l) ≤ ((chart t).part n A E i).card := by
    split_ifs with hi
    · have eq : i=8 := Fin.ext hi
      subst i
      rw [hole t n subE]
    · have low := leaf t n (E:=E) subA freeA hi
      rw [ex] at low
      change X ≤ ((chart t).part n A E i).card+R (y₁ t)+R (y₂ t)+R (y₃ t) at low
      dsimp only [l,tail]
      omega
  have sumBound := (sum_le_sum (fun i _ => each i)).trans (packed t n freeA freeE)
  have sumeq : (∑ i : Fin 9, if i.val=8 then E.card else l)=8*l+E.card := by
    simp [Fin.sum_univ_succ]
    ring
  have spanB : (chart t).span=b t := by rw [outer_length]; rfl
  rw [sumeq,spanB,sizeE] at sumBound
  change 8*l+rothNumberNat n ≤ Y at sumBound
  have pay : rothNumberNat n ≤ (C+1)*D := by
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [l] at sumBound
    omega
  have main : X ≤ Q*D := by
    simpa only [Q,Nat.mul_assoc] using (blocks (a t) n).trans (Nat.mul_le_mul_left _ pay)
  rw [←root_length,←outer_length]
  change (Q+1)*X ≤ Q*Y
  rw [←top,Nat.add_mul,Nat.mul_add,Nat.one_mul]
  omega

/-- Every real dilation strictly greater than 21/13 forces a uniform positive relative increment. -/
theorem growth_above {lam : ℝ} (hlam : 21/13 < lam) : ∃ c : ℝ, 1<c ∧
    ∀ᶠ N : ℕ in atTop, c*rothNumberNat N ≤ rothNumberNat ⌊lam*(N:ℝ)⌋₊ := by
  have gap : 0<13*lam-21 := by linarith
  obtain ⟨t,ht⟩ := exists_nat_gt ((210632-lam*130388)/(13*lam-21))
  have ht' := (div_lt_iff₀ gap).mp ht
  let A := 130388+13*t
  let B := 210632+21*t
  have ab : (B:ℝ) ≤ lam*(A:ℝ) := by
    dsimp [A,B]
    push_cast
    nlinarith only [ht']
  obtain ⟨Q,qpos,fam⟩ := finite_family t
  have ratio : (1:ℝ)<((Q+1:ℕ):ℝ)/Q := by
    have : (0:ℝ)<Q := by exact_mod_cast qpos
    apply (lt_div_iff₀ this).mpr
    push_cast; linarith
  obtain ⟨c,hc,hc'⟩ := exists_between ratio
  refine ⟨c,hc,?_⟩
  have ap : 0<A := by dsimp [A]; omega
  have ap' : (0:ℝ)<A := by exact_mod_cast ap
  filter_upwards [roth_growth_eventually (a:=B) (b:=A) ap qpos fam hc'] with N hn
  apply hn.trans
  exact_mod_cast rothNumberNat.monotone (show B*N/A ≤ ⌊lam*(N:ℝ)⌋₊ by
    apply Nat.le_floor
    apply le_of_mul_le_mul_right _ ap'
    have d : ((B*N/A:ℕ):ℝ)*(A:ℝ) ≤ (B:ℝ)*N := by exact_mod_cast Nat.div_mul_le_self (B*N) A
    calc
      _ ≤ (B:ℝ)*N := d
      _ ≤ (lam*(A:ℝ))*N := mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg N)
      _ = _ := by ring)

/-- Relative control of a child increment with a freely prescribed error fraction. -/
def Refines (a b x y : ℕ) : Prop :=
  ∀ T : ℕ, ∃ K C : ℕ, 0<K ∧ ∀ n : ℕ,
    T*(rothNumberNat (y*(K*n))-rothNumberNat (x*(K*n))) ≤
      rothNumberNat (a*(K*n))+C*(rothNumberNat (b*(K*n))-rothNumberNat (a*(K*n)))

/-- A suitable integral grid handles exact parent endpoints without an extra site. -/
theorem refines_child {x y : ℕ} (hx : 0<x) (hxy : x≤y) : Refines (x+y) (x+2*y) x y := by
  intro T
  obtain ⟨p,hp⟩ := (rothNumber_tendsto.eventually (eventually_ge_atTop (2*T))).exists
  let K := 2*(p+1)
  have hK : 2≤K := by dsimp [K]; omega
  refine ⟨K,T*(K*y),by omega,fun n => ?_⟩
  have grid := roth_plateau_transfer (x+y) (x+2*y) x y K n rfl (by omega) hxy hK
  simp only [Nat.mul_assoc] at grid
  rw [Nat.mul_left_comm K y n,Nat.mul_left_comm K x n,Nat.mul_left_comm K (x+y) n,
    Nat.mul_left_comm K (x+2*y) n] at grid
  have fit : 2*p ≤ (x+y)*K := by
    have : 1 ≤ x+y := by omega
    have h := Nat.mul_le_mul_right K this
    dsimp [K] at *
    omega
  have small : 2*T*rothNumberNat n ≤ rothNumberNat ((x+y)*(K*n)) := by
    rw [←Nat.mul_assoc]
    exact ((Nat.mul_le_mul_right _ hp).trans (roth_product_le p n)).trans
      (rothNumberNat.monotone (Nat.mul_le_mul_right n fit))
  let D := rothNumberNat ((x+2*y)*(K*n))-rothNumberNat ((x+y)*(K*n))
  change rothNumberNat (y*(K*n)) ≤ rothNumberNat (x*(K*n))+K*(y*D)+2*rothNumberNat n at grid
  have h := Nat.mul_le_mul_left T (show rothNumberNat (y*(K*n))-rothNumberNat (x*(K*n)) ≤
    K*(y*D)+2*rothNumberNat n by omega)
  rw [Nat.mul_add,←Nat.mul_assoc T 2,Nat.mul_comm T 2] at h
  change _ ≤ rothNumberNat ((x+y)*(K*n))+(T*(K*y))*D
  simpa only [Nat.mul_assoc] using h.trans (Nat.add_le_add_left small _ |>.trans_eq (Nat.add_comm _ _))

/-- Errors from two successive transfers are balanced by independently chosen outer and inner grids. -/
theorem refines_trans {a b x y p q : ℕ} (first : Refines a b x y) (next : Refines x y p q)
    (hx : x≤a) : Refines a b p q := by
  intro T
  obtain ⟨K₂,C₂,k₂,h₂⟩ := next (2*T)
  obtain ⟨K₁,C₁,k₁,h₁⟩ := first C₂
  refine ⟨K₁*K₂,C₁,Nat.mul_pos k₁ k₂,fun n => ?_⟩
  let m := (K₁*K₂)*n
  have A := h₁ (K₂*n)
  have B := h₂ (K₁*n)
  rw [show K₁*(K₂*n)=m by dsimp [m]; ring] at A
  rw [show K₂*(K₁*n)=m by dsimp [m]; ring] at B
  have mono := rothNumberNat.monotone (Nat.mul_le_mul_right m hx)
  change T*(rothNumberNat (q*m)-rothNumberNat (p*m)) ≤
    rothNumberNat (a*m)+C₁*(rothNumberNat (b*m)-rothNumberNat (a*m))
  rw [Nat.mul_assoc] at B
  omega

end Erdos142LeafFamily
