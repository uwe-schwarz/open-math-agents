import Erdos142MultiplicativeOverlap

/-! Moments of the cardinality of intersections of random copies from
a finite family of masks. All formulas count uniform samples exactly. -/
noncomputable section
namespace Erdos142IntersectionMoments
open Finset
open scoped Classical
variable {Ω X : Type*} [Fintype Ω] [Fintype X]

def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

def event (T : Finset Ω) : ℝ := (T.card : ℝ) / Fintype.card Ω

def sample (A : Ω → Finset X) {m : ℕ} (w : Fin m → Ω) : Finset X :=
  univ.filter (fun x => ∀ i, x ∈ A (w i))

def one (A : Ω → Finset X) (x : X) : Finset Ω := univ.filter (fun i => x ∈ A i)

def two (A : Ω → Finset X) (x y : X) : Finset Ω := (one A x) ∩ (one A y)

private theorem event_power (T : Finset Ω) (m : ℕ) :
    avg (fun w : Fin m → Ω => if ∀ i, w i ∈ T then 1 else 0) = (event T)^m := by
  have cnt : (univ.filter (fun w : Fin m → Ω => ∀ i, w i ∈ T)).card = T.card^m := by
    convert Fintype.card_piFinset_const T m using 2
    ext w
    simp [Fintype.mem_piFinset]
  simp only [avg,event,sum_boole,cnt,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_pow,div_pow]

private theorem avg_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem first (A : Ω → Finset X) (m : ℕ) :
    avg (fun w : Fin m → Ω => ((sample A w).card:ℝ)) = ∑ x, (event (one A x))^m := by
  have cnt (w : Fin m → Ω) : ((sample A w).card:ℝ) =
      ∑ x : X, (if ∀ i, w i ∈ one A x then 1 else 0 : ℝ) := by
    simp [sample,one,sum_boole]
  simp_rw [cnt]
  rw [avg_sum]
  exact sum_congr rfl (fun _ _ => event_power _ _)

theorem second (A : Ω → Finset X) (m : ℕ) :
    avg (fun w : Fin m → Ω => ((sample A w).card:ℝ)^2) =
      ∑ x, ∑ y, (event (two A x y))^m := by
  have cnt (w : Fin m → Ω) : ((sample A w).card:ℝ)^2 =
      ∑ x : X, ∑ y : X, (if ∀ i, w i ∈ two A x y then 1 else 0 : ℝ) := by
    have cnt₁ : ((sample A w).card:ℝ) = ∑ x : X, (if x ∈ sample A w then 1 else 0 : ℝ) := by simp
    rw [pow_two,cnt₁,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have eq : (∀ i, w i ∈ two A x y) ↔ x ∈ sample A w ∧ y ∈ sample A w := by
      simp [two,one,sample,forall_and]
    simp only [eq]
    by_cases hx : x ∈ sample A w <;> by_cases hy : y ∈ sample A w <;> simp [hx,hy]
  simp_rw [cnt,avg_sum]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => event_power _ _))

/-- Taylor's quadratic error for a power on a bounded nonnegative interval. -/
theorem power_upper (n : ℕ) {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xa : x ≤ a) (ya : y ≤ a) :
    x^(n+2) ≤ y^(n+2)+((n:ℝ)+2)*y^(n+1)*(x-y)+
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*a^n*(x-y)^2 := by
  induction n with
  | zero => norm_num; nlinarith only
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have aa : 0 ≤ a := hx.trans xa
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right xa (pow_nonneg aa n)) (sq_nonneg (x-y))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy ya (n+1)) (sq_nonneg (x-y))
    have t₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)/2 by positivity)
    have t₂ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)+2 by positivity)
    push_cast
    rw [show n+1+2=(n+2)+1 by omega,pow_succ x (n+2),pow_succ y (n+2)]
    simp only [pow_succ y (n+1),pow_succ a n] at *
    nlinarith only [h,t₁,t₂]

/-- A mask of constant size and uniform marginal α has exactly the
predicted squared-density mean for two-point events. -/
theorem two_sum [Nonempty Ω] (A : Ω → Finset X) {α : ℝ}
    (size : ∀ i, ((A i).card:ℝ) = Fintype.card X * α) :
    (∑ x, ∑ y, event (two A x y)) = (Fintype.card X:ℝ)^2 * α^2 := by
  have eq := second A 1
  have at_one (w : Fin 1 → Ω) : sample A w = A (w 0) := by ext; simp [sample,Fin.forall_fin_one]
  simp only [at_one,size,pow_one] at eq
  rw [←eq]
  simp [avg,nsmul_eq_mul,mul_pow]

/-- The variance in the size of an intersection is bounded by the
two-point overlap variance, times the quadratic Taylor coefficient.
This allows a growing number of intersections when the original
overlap variance is polynomially small. -/
theorem variance [Nonempty Ω] (A : Ω → Finset X) {α : ℝ}
    (hα : 0 ≤ α) (unit : α ≤ 1)
    (size : ∀ i, ((A i).card:ℝ)= Fintype.card X * α)
    (uniform : ∀ x, event (one A x)=α) (n : ℕ) :
    avg (fun w : Fin (n+2) → Ω => (((sample A w).card:ℝ) -
      Fintype.card X * α^(n+2))^2) ≤
    (((n:ℝ)+2)*((n:ℝ)+1)/2)*α^n *
      ∑ x, ∑ y, (event (two A x y)-α^2)^2 := by
  let q := fun x y => event (two A x y)
  let C := (((n:ℝ)+2)*((n:ℝ)+1)/2)*α^n
  let M := (Fintype.card X:ℝ)*α^(n+2)
  let K := ((n:ℝ)+2)*(α^2)^(n+1)
  have qsum : ∑ x, ∑ y, q x y = (Fintype.card X:ℝ)^2*α^2 := two_sum A size
  have point (x y : X) : q x y ^(n+2) ≤ (α^2)^(n+2) +
      K*(q x y-α^2) + C*(q x y-α^2)^2 := by
    apply power_upper
    · dsimp [q,event]; positivity
    · exact sq_nonneg _
    · rw [←uniform x]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_left :
        two A x y ⊆ one A x)) (Nat.cast_nonneg _)
    · nlinarith only [mul_nonneg hα (sub_nonneg.mpr unit)]
  have total := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => point x y))
  have psum : ∑ x, ∑ y, (q x y - α^2) = 0 := by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,qsum]
    ring
  simp only [sum_add_distrib,←mul_sum,psum,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul] at total
  have first' : avg (fun w : Fin (n+2) → Ω => ((sample A w).card:ℝ)) = M := by
    simp [first,uniform,M]
  have expand (f : (Fin (n+2) → Ω) → ℝ) :
      avg (fun x => (f x - M)^2) = avg (fun x => (f x)^2) - 2*avg f*M + M^2 := by
    have nz : (Fintype.card (Fin (n+2) → Ω):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [avg,sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  change avg (fun w : Fin (n+2) → Ω => (((sample A w).card:ℝ) - M)^2) ≤ _
  rw [expand (fun w => ((sample A w).card:ℝ)),first',second]
  change (∑ x, ∑ y, q x y ^(n+2)) - 2*M*M+M^2 ≤ _
  have eq : (Fintype.card X:ℝ)*((Fintype.card X:ℝ)*(α^2)^(n+2)) = M^2 := by
    simp [M,mul_pow,←pow_mul,pow_two (Fintype.card X:ℝ),Nat.mul_comm,mul_assoc]
  rw [eq] at total
  change (∑ x, ∑ y, q x y ^ (n+2)) - 2*M*M + M^2 ≤ C * ∑ x, ∑ y, (q x y-α^2)^2
  nlinarith only [total]

end Erdos142IntersectionMoments
