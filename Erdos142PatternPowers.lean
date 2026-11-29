import Erdos142RadixValues
import Erdos142SignedScale

/-! Repeated no-carry digits turn a single polynomial-free alphabet into a
power-law estimate for intervals of every length. -/

noncomputable section
namespace Erdos142PatternPowers
open Finset Real Filter Erdos142FlexibleRadix

theorem words {k D b : ℕ} (hb : 0<b) {S : Finset ℕ} (hs : S⊆range b)
    (free : Admits k D 0 S) (n : ℕ) :
    ∃ A : Finset ℕ, A⊆range ((radix D 0*b)^n) ∧ Admits k D 0 A ∧ A.card=S.card^n := by
  classical
  let X := Fintype.piFinset (fun _ : Fin n => S)
  let f := Behrend.map (radix D 0*b) (n:=n)
  have hbase : b≤radix D 0*b := Nat.le_mul_of_pos_left _ (one_lt_radix D 0).le
  have small {x : Fin n → ℕ} (hx : x∈X) (i : Fin n) : x i<b :=
    mem_range.mp (hs (Fintype.mem_piFinset.mp hx i))
  refine ⟨X.image f,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Erdos142Eight.map_lt_pow (fun i => lt_of_lt_of_le (small hx i) hbase))
  · intro z fit hz
    have pick (j : ℕ) : ∃ x : Fin n → ℕ, j<k → x∈X ∧ f x=z j := by
      by_cases h : j<k
      · obtain ⟨x,hx,he⟩ := mem_image.mp (hz j h)
        exact ⟨x,fun _ => ⟨hx,he⟩⟩
      · exact ⟨0,fun hj => (h hj).elim⟩
    choose x hx using pick
    obtain ⟨P,Q,hP,hQ,val⟩ := lift_digits (a:=0) (s:=0) le_rfl hb x z fit
      (fun j hj => Behrend.mem_box.mpr (small (hx j hj).1)) (fun j hj => (hx j hj).2)
    have flat (i : Fin n) := free (fun j => x j i)
      ⟨P i,Q i,hP i,hQ i,fun j hj => val j hj i⟩
      (fun j hj => Fintype.mem_piFinset.mp (hx j hj).1 i)
    change ∀ j<k, z j=z 0
    intro j hj
    have eq : x j=x 0 := funext (fun i => flat i j hj)
    rw [← (hx j hj).2, ← (hx 0 (by omega)).2, eq]
  · rw [card_image_of_injOn]
    · simp [X]
    · apply Behrend.map_injOn.mono
      intro x hx i
      exact (small hx i).trans_le hbase

/-- A digit alphabet with at least R^s symbols gives cardinality at least
(N/R)^s in every interval length N, where R is the no-carry radix. -/
theorem at_length {k D b : ℕ} (hb : 0<b) {S : Finset ℕ} (hs : S⊆range b)
    (free : Admits k D 0 S) {s : ℝ} (hs0 : 0 ≤ s)
    (size : ((radix D 0*b:ℕ):ℝ)^s ≤ S.card) {N : ℕ} (hN : 0<N) :
    ∃ A : Finset ℕ, A⊆range N ∧ Admits k D 0 A ∧
      (N:ℝ)^s ≤ ((radix D 0*b:ℕ):ℝ)^s*A.card := by
  let R := radix D 0*b
  have hR : 1<R := lt_of_lt_of_le (one_lt_radix D 0) (Nat.le_mul_of_pos_right _ hb)
  let n := Nat.log R N
  obtain ⟨A,sub,ok,card⟩ := words hb hs free n
  refine ⟨A,sub.trans (range_mono (Nat.pow_log_le_self R hN.ne')),ok,?_⟩
  have high : (N:ℝ)≤(R:ℝ)^n*(R:ℝ) := by
    exact_mod_cast (show N≤R^n*R from (Nat.lt_pow_succ_log_self hR N).le.trans (by rw [pow_succ]))
  calc
    (N:ℝ)^s ≤ ((R:ℝ)^n*(R:ℝ))^s := rpow_le_rpow (by positivity) high hs0
    _ = (R:ℝ)^s*((R:ℝ)^s)^n := by
      rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by positivity),
        mul_comm (n:ℝ) s, rpow_mul_natCast (by positivity)]
      ring
    _ ≤ (R:ℝ)^s * A.card := by
      rw [card,Nat.cast_pow]
      gcongr

/-- A power-law cardinality bound supplies the last level of a Rankin construction. -/
theorem scale_of_power {P : Finset ℕ → Prop} {w K : ℝ} (hw : 0 ≤ w) (hK : 0<K)
    (h : ∀ N : ℕ, 0<N → ∃ A : Finset ℕ, A⊆range N ∧ P A ∧ (N:ℝ)^(1-w) ≤ K*A.card) :
    Erdos142SignedScale.Scale P 1 w w := by
  intro u v D hu hv hD huv
  have eq : u*w=v := by simpa using huv
  refine ⟨K*D^w,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht N hN hn
  have ht0 : 0<t := by linarith
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  obtain ⟨A,sub,ok,card⟩ := h N hN
  refine ⟨A,sub,ok,?_⟩
  simp only [pow_one] at hn
  have nr : (N:ℝ)^w ≤ D^w*t^w*exp (v*t) := calc
    _ ≤ (D*t*exp (u*t))^w := rpow_le_rpow hN0.le hn hw
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity),mul_rpow hD.le ht0.le,← exp_mul]
      rw [← eq]
      ring_nf
  simp only [Nat.cast_one,one_mul]
  calc
    (N:ℝ) = (N:ℝ)^(1-w)*(N:ℝ)^w := by rw [← rpow_add hN0,sub_add_cancel,rpow_one]
    _ ≤ (K*A.card)*(D^w*t^w*exp (v*t)) :=
      mul_le_mul card nr (rpow_nonneg hN0.le _) (mul_nonneg hK.le (Nat.cast_nonneg _))
    _ = _ := by ring

end Erdos142PatternPowers
