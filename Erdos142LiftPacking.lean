import Erdos142SyncPacking
import Erdos142RealLayers

/-! CRT packing with arbitrary bounded real lifts of a fixed circle character. -/

noncomputable section
namespace Erdos142LiftPacking
open Finset Filter MeasureTheory Set Erdos142SyncPacking Erdos142CoprimeBoxes
  Erdos142FlexibleRadix Erdos142General Erdos142RealLayers

/-- Only values on the mask enter the packing; the lift need not be measurable. -/
structure Lift (T : Set ℝ) (M k : ℕ) (H : ℝ) (ψ : ℝ → ℝ) : Prop where
  bounds : ∀ y∈T, 0≤ψ y ∧ ψ y≤H
  congr : ∀ y∈T, ∃ z : ℤ, ψ y=(M:ℝ)*y+z
  affine : ∀ x d : ℝ, (∀ j<k, Int.fract (x+(j:ℝ)*d) ∈ T) →
    ∀ j : ℕ, j+2<k →
      ψ (Int.fract (x+(j:ℝ)*d))+ψ (Int.fract (x+((j+2:ℕ):ℝ)*d)) =
        2*ψ (Int.fract (x+((j+1:ℕ):ℝ)*d))

theorem Lift.extend {T : Set ℝ} {M L k : ℕ} {H : ℝ} {ψ : ℝ → ℝ}
    (lift : Lift T M L H ψ) (hL : 3≤L) (hk : L≤k) : Lift T M k H ψ := by
  refine ⟨lift.bounds,lift.congr,?_⟩
  intro x d hit j hj
  let s := min j (k-L)
  let t := j-s
  have eq : s+t=j := by dsimp [s,t]; omega
  have hk' : s+L≤k := by dsimp [s]; omega
  have ht : t+2<L := by dsimp [s,t]; omega
  have phase (i : ℕ) : (x+(s:ℝ)*d)+(i:ℝ)*d = x+((s+i:ℕ):ℝ)*d := by push_cast; ring
  have result := lift.affine (x+(s:ℝ)*d) d
    (fun i hi => (phase i).symm ▸ hit (s+i) (by omega)) t ht
  simpa only [phase,←Nat.add_assoc,eq] using result

def digit (ψ : ℝ → ℝ) (p : ℕ) (β : ℝ) (j : ℕ) : ℕ :=
  ⌊(p:ℝ)*ψ (point p β j)⌋₊

theorem real_congr {T : Set ℝ} {M k : ℕ} {H t : ℝ} {ψ : ℝ → ℝ}
    (lift : Lift T M k H ψ) (hit : Int.fract t∈T) :
    ∃ z : ℤ, ψ (Int.fract t)=(M:ℝ)*t+z := by
  obtain ⟨z,e⟩ := lift.congr _ hit
  refine ⟨z-M*⌊t⌋,?_⟩
  rw [e,Int.fract]
  push_cast
  ring

/-- The affine slope on a translated residue row is integral after rescaling.
Its congruence modulo the row modulus identifies the original progression step. -/
theorem digit_row {T : Set ℝ} {M k p : ℕ} {H : ℝ} {ψ : ℝ → ℝ} (lift : Lift T M k H ψ)
    (hk : 2≤k) (hp : 0<p) (β : ℝ) (a d : ℕ)
    (hits : ∀j<k, point p β (a+j*d)∈T) :
    ∃ z : ℤ, ∀ j<k, (digit ψ p β (a+j*d):ℤ) =
      (digit ψ p β a:ℤ)+(j:ℤ)*((M:ℤ)*d-(p:ℤ)*z) := by
  let origin := β+(a:ℝ)/p
  let step := (d:ℝ)/p
  let y (j : ℕ) := ψ (Int.fract (origin+(j:ℝ)*step))
  have phase (j : ℕ) : point p β (a+j*d) = Int.fract (origin+(j:ℝ)*step) := by
    rw [point_real p hp]; dsimp [origin,step]; congr 1; push_cast; ring
  have hit (j : ℕ) (hj : j<k) : Int.fract (origin+(j:ℝ)*step)∈T := phase j ▸ hits j hj
  have zero : Int.fract origin∈T := by simpa only [Nat.cast_zero,zero_mul,add_zero] using hit 0 (by omega)
  have one : Int.fract (origin+step)∈T := by simpa only [Nat.cast_one,one_mul] using hit 1 (by omega)
  obtain ⟨e₀,h₀⟩ := real_congr lift zero
  obtain ⟨e₁,h₁⟩ := real_congr lift one
  let z := e₀-e₁
  let v := (M:ℤ)*d-(p:ℤ)*z
  refine ⟨z,?_⟩
  have e : (p:ℝ)*(y 1-y 0)=(v:ℝ) := by
    simp only [y,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero,h₀,h₁,v,z]
    push_cast
    dsimp [step]
    field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne']
    ring
  have lin (j : ℕ) (hj : j<k) : y j=y 0+(j:ℝ)*(y 1-y 0) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _|j
      · simp
      rcases j with _|j
      · simp
      have e₂ : y j+y (j+2)=2*y (j+1) := lift.affine origin step hit j hj
      have p₀ := ih j (by omega) (by omega)
      have p₁ := ih (j+1) (by omega) (by omega)
      change y (j+2)=_
      push_cast at p₁ ⊢
      linarith only [e₂,p₀,p₁]
  have p0 : point p β a = Int.fract origin := point_real p hp β a
  have yz : y 0=ψ (point p β a) := by simp [y,p0]
  intro j hj
  have q : (p:ℝ)*ψ (point p β (a+j*d)) = (p:ℝ)*ψ (point p β a)+((j:ℤ)*v:ℤ) := by
    rw [phase]; change (p:ℝ)*y j=_
    rw [lin j hj,←yz]
    push_cast
    linear_combination (j:ℝ)*e
  have np : 0≤(p:ℝ)*ψ (point p β (a+j*d)) := mul_nonneg (Nat.cast_nonneg _) (lift.bounds _ (hits j hj)).1
  have n0 : 0≤(p:ℝ)*ψ (point p β a) := mul_nonneg (Nat.cast_nonneg _) (lift.bounds _ (p0 ▸ zero)).1
  change (⌊(p:ℝ)*ψ (point p β (a+j*d))⌋₊:ℤ)=
    (⌊(p:ℝ)*ψ (point p β a)⌋₊:ℤ)+(j:ℤ)*v
  rw [Int.natCast_floor_eq_floor np,Int.natCast_floor_eq_floor n0,q,Int.floor_add_intCast]

theorem transfer {T : Set ℝ} {M k : ℕ} {H B : ℝ} {ψ : ℝ → ℝ}
    (hk : 3≤k) (hM : 0<M) (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1)
    (lift : Lift T M k H ψ) (hB : 0≤B) (area : 1≤B*volume.real T) :
    Transfer (APFree k) (Admits k 2 0) B (4*⌈H⌉₊^2) 0 := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_prime_moduli M hM] with b hprime n N hn _ hfit
  obtain ⟨p,hp,hcop⟩ := hprime n hn
  let K := 4*⌈H⌉₊^2*n*b^2+1
  refine ⟨K,Nat.zero_lt_succ _,le_rfl,?_⟩
  intro S sub free
  obtain ⟨A,ha,hf,card⟩ := r_spec (by omega : 0<k) N
  refine ⟨A,ha,hf,?_⟩
  rw [card,pow_zero,mul_one]
  apply finite_moduli_of_digit (M:=M) (H:=⌈H⌉₊) hk T hm hu (digit ψ)
    (fun p β y => by simp only [digit,point,Nat.mod_mod]) _
    (fun _ hp β a d hits => digit_row lift (by omega) hp β a d hits) B hB area hfit p
    (fun i => Nat.zero_lt_of_lt (hp i).1) (fun i => ⟨(hp i).1.le,(hp i).2.1⟩) hcop _ S sub free
  · intro p _ β y hy
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_left ((lift.bounds _ hy).2.trans (Nat.le_ceil H)) (Nat.cast_nonneg _)
  · intro i
    obtain ⟨u,he⟩ := (hp i).2.2.2
    rw [he,Nat.add_comm]
    exact (Nat.coprime_add_mul_left_left 1 M u).mpr (Nat.coprime_one_left _)

theorem transfer_density {T : Set ℝ} {M k : ℕ} {H : ℝ} {ψ : ℝ → ℝ}
    (hk : 3≤k) (hM : 0<M) (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1)
    (lift : Lift T M k H ψ) (area : 0<volume.real T) :
    Transfer (APFree k) (Admits k 2 0) (1/volume.real T) (4*⌈H⌉₊^2) 0 := by
  apply transfer hk hM hm hu lift (by positivity)
  simp [area.ne']

end Erdos142LiftPacking
