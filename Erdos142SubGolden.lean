import Erdos142GoldenGrowth
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! A finite height estimate for successive transfers of small Roth-number increments.
The height at the top of a chain is at most twice the child height at each level,
up to a multiple of the increment at the top. A finite digit product can exceed
this height and certify positive growth below the golden ratio. -/

open Filter
namespace Erdos142SubGolden
open Erdos142Partial

/-- The extra site in the upper endpoint permits an integral grid argument with
no remainder involving the Roth number of a unit cell. -/
def scales (u v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u,v)
  | j+1 =>
    let t := scales u v j
    (t.1+t.2, t.1+2*t.2+1)

private theorem ordered {u v : ℕ} (h : u ≤ v) (j : ℕ) :
    (scales u v j).1 ≤ (scales u v j).2 := by
  cases j with
  | zero => exact h
  | succ j => simp only [scales]; omega

theorem increment {u v : ℕ} (hu : u ≤ v) (n : ℕ) :
    rothNumberNat (v*n)-rothNumberNat (u*n) ≤ 
    (v-u)*(rothNumberNat ((u+2*v+1)*n)-rothNumberNat ((u+v)*n)) := by
  let R := fun i => rothNumberNat (i*n)
  let D := R (u+2*v+1)-R (u+v)
  have mono : Monotone R := fun _ _ h => rothNumberNat.monotone (Nat.mul_le_mul_right n h)
  have rd : R (u+v)+D=R (u+2*v+1) := Nat.add_sub_of_le (mono (by omega))
  have step (i : ℕ) (lo : u ≤ i) (hi : i<v) : R (i+1) ≤ R i+D := by
    let w := u+v-i
    have iw : i+w=u+v := by dsimp [w]; omega
    have wv : w ≤ v := by dsimp [w]; omega
    have cover : R (u+v) ≤ R i+R w := by
      have hh := rothNumberNat_add_le (i*n) (w*n)
      rwa [←Nat.add_mul,iw] at hh
    have fits : (i+1)*n+w*n+max ((i+1)*n) (w*n) ≤ (u+2*v+1)*n := by
      calc
        _ ≤ (i+1)*n+w*n+v*n := Nat.add_le_add_left (max_le
          (Nat.mul_le_mul_right n hi) (Nat.mul_le_mul_right n wv)) _
        _ = _ := by rw [←Nat.add_mul,←Nat.add_mul]; congr 1; omega
    have pack : R (i+1)+R w ≤ R (u+2*v+1) :=
      (roth_two_clusters ((i+1)*n) (w*n)).trans (rothNumberNat.monotone fits)
    omega
  have telescope (l : ℕ) (hl : u+l ≤ v) : R (u+l) ≤ R u+l*D := by
    induction l with
    | zero => simp
    | succ l ih =>
      have next := step (u+l) (by omega) (by omega)
      have prev := ih (by omega)
      rw [Nat.succ_mul, show u+(l+1)=u+l+1 by omega]
      omega
  have total := telescope (v-u) (by omega)
  rw [Nat.add_sub_of_le hu] at total
  change R v-R u ≤ (v-u)*D
  omega

/-- Every factor of two records a split of the parent interval. The constant
multiplying the remaining increment depends only on the finite chain. -/
theorem height {u v : ℕ} (hu : u ≤ v) (j : ℕ) : ∃ C : ℕ, ∀ n : ℕ,
    rothNumberNat ((scales u v j).1*n) ≤ 2^j*rothNumberNat (u*n) +
      C*(rothNumberNat ((scales u v j).2*n)-rothNumberNat ((scales u v j).1*n)) := by
  induction j with
  | zero => exact ⟨0,fun _ => by simp [scales]⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    let a := (scales u v j).1
    let b := (scales u v j).2
    refine ⟨(2*C+1)*(b-a),fun n => ?_⟩
    have ab : a ≤ b := ordered hu j
    let D := rothNumberNat ((a+2*b+1)*n)-rothNumberNat ((a+b)*n)
    let d := rothNumberNat (b*n)-rothNumberNat (a*n)
    have small : d ≤ (b-a)*D := increment ab n
    have size : rothNumberNat (a*n) ≤ 2^j*rothNumberNat (u*n)+C*d := hC n
    have eq : rothNumberNat (a*n)+d=rothNumberNat (b*n) :=
      Nat.add_sub_of_le (rothNumberNat.monotone (Nat.mul_le_mul_right n ab))
    have joined := rothNumberNat_add_le (a*n) (b*n)
    rw [←Nat.add_mul] at joined
    change rothNumberNat ((a+b)*n) ≤ 2^(j+1)*rothNumberNat (u*n)+((2*C+1)*(b-a))*D
    rw [pow_succ',Nat.mul_assoc (2*C+1)]
    calc
      _ ≤ 2*(2^j*rothNumberNat (u*n))+(2*C+1)*d := by nlinarith only [joined,size,eq]
      _ ≤ _ := by
        rw [Nat.mul_assoc 2]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _

/-- A progression-free pilot with more than two choices per level forces
strict growth at the dilation specified by the chain. -/
theorem growth_of_pilot {u v j m : ℕ} (hpos : 0<(scales u v j).1) (hu : u ≤ v)
    (fit : 2*m*u ≤ (scales u v j).1) (pilot : 2^j<rothNumberNat m) :
    ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
      c*rothNumberNat N ≤ rothNumberNat ((scales u v j).2*N/(scales u v j).1) := by
  let a := (scales u v j).1
  let b := (scales u v j).2
  obtain ⟨C,hC⟩ := height hu j
  let Q := (2^j+1)*(C+1)
  have qp : 0<Q := by dsimp [Q]; positivity
  have bounds (n : ℕ) : (Q+1)*rothNumberNat (a*n) ≤ Q*rothNumberNat (b*n) := by
    let X := rothNumberNat (a*n)
    let D := rothNumberNat (b*n)-X
    let Y := rothNumberNat (u*n)
    have low : (2^j+1)*Y ≤ X := calc
      _ ≤ rothNumberNat m*Y := Nat.mul_le_mul_right _ pilot
      _ ≤ rothNumberNat (2*m*(u*n)) := roth_product_le m (u*n)
      _ ≤ X := rothNumberNat.monotone (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right n fit)
    have upper : X ≤ 2^j*Y+C*D := hC n
    have yD : Y ≤ C*D := by nlinarith only [low,upper]
    have xD : X ≤ Q*D := calc
      _ ≤ 2^j*(C*D)+C*D := upper.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ yD) _)
      _ = (2^j+1)*C*D := by ring
      _ ≤ Q*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ C))
    have eq : X+D=rothNumberNat (b*n) :=
      Nat.add_sub_of_le (rothNumberNat.monotone (Nat.mul_le_mul_right n (ordered hu j)))
    change (Q+1)*X ≤ Q*rothNumberNat (b*n)
    rw [←eq]
    nlinarith only [xD]
  have qpos : (0:ℝ)<Q := by exact_mod_cast qp
  have hr : 1<((Q+1:ℕ):ℝ)/Q := (lt_div_iff₀ qpos).mpr (by push_cast; linarith)
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  exact ⟨c,hc,roth_growth_eventually hpos qp bounds hc'⟩

def baseScale : ℕ := 10^100

def lowerEnd : ℕ := (scales baseScale baseScale 90).1

def upperEnd : ℕ := (scales baseScale baseScale 90).2

/-- The exhibited rational dilation lies strictly below the golden ratio. -/
theorem sub_golden : upperEnd^2 < lowerEnd*upperEnd+lowerEnd^2 := by decide

/-- Strict relative growth at a specified rational dilation below the
golden ratio, for every sufficiently large integer length. -/
theorem sub_golden_growth : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*rothNumberNat N ≤ rothNumberNat (upperEnd*N/lowerEnd) := by
  apply growth_of_pilot (u:=baseScale) (v:=baseScale) (j:=90) (m:=451^14)
    (by decide) le_rfl (by decide)
  have sphere := Behrend.bound_aux' 14 226
  have count : ((2^90+1:ℕ):ℝ) ≤ ((226^14:ℕ):ℝ)/((14*226^2:ℕ):ℝ) := by norm_num
  change 2^90+1 ≤ rothNumberNat (451^14)
  exact Nat.cast_le.mp (count.trans sphere)

end Erdos142SubGolden
