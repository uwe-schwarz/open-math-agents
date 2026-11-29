import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-! A supply of prime fields carrying every dyadic symmetry order up to
their own binary logarithm, without uniform primes in progressions. -/
noncomputable section
namespace Erdos142FermatFields
open Filter
open scoped Topology

def field (j : ℕ) := (Nat.fermatNumber (j+2)).minFac

theorem prime (j : ℕ) : (field j).Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one _)

theorem supply (j : ℕ) : 2^(j+4)∣field j-1 ∧ Nat.log 2 (field j)≤2^(j+2) := by
  let F := Nat.fermatNumber (j+2)
  have pv : field j∣F := Nat.minFac_dvd _
  obtain ⟨u,eq⟩ := Nat.fermat_primeFactors_one_lt (j+2) (field j) (by omega) (prime j) pv
  have le : field j≤F := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber (j+2); omega : 0<F) pv
  refine ⟨⟨u,by rw [eq]; simp [Nat.mul_comm]⟩,?_⟩
  have below : F<2^(2^(j+2)+1) := by
    have t : 1<(2:ℕ)^(2^(j+2)) := Nat.one_lt_pow (by positivity) (by decide)
    dsimp [F,Nat.fermatNumber]
    rw [pow_succ 2 (2^(j+2))]
    omega
  exact Nat.le_of_lt_succ ((Nat.log_lt_of_lt_pow (prime j).ne_zero) (le.trans_lt below))

theorem field_top : Tendsto field atTop atTop := by
  apply tendsto_atTop_mono (f:=fun j:ℕ => j) _ tendsto_id
  intro j
  have ge := Nat.le_of_dvd (by have := (prime j).two_le; omega : 0<field j-1) (supply j).1
  have ex : j+4<2^(j+4) := Nat.lt_two_pow_self
  omega

/-- Every order 2^s bounded by the field's binary logarithm occurs as the
order of a multiplicative element in this same field. -/
theorem realize {j s : ℕ} (fit : 2^s≤Nat.log 2 (field j)) :
    ∃g:ZMod (field j), IsPrimitiveRoot g (2^s) := by
  have inc : s≤j+2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (fit.trans (supply j).2)
  have dvd : 2^s∣field j-1 := (pow_dvd_pow 2 (by omega : s≤j+4)).trans (supply j).1
  letI : Fact (field j).Prime := ⟨prime j⟩
  letI : NeZero (field j-1) := ⟨by have := (prime j).two_le; omega⟩
  letI : HasEnoughRootsOfUnity (ZMod (field j)) (2^s) := HasEnoughRootsOfUnity.of_dvd _ dvd
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _

end Erdos142FermatFields
