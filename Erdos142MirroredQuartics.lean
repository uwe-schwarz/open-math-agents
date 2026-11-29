import Erdos142FlexibleRadix
import Mathlib.Tactic.ComputeDegree

/-! A quartic at seven or eight samples can realize every solution of one
explicit four-variable equation. Repeated terms count as part of the path. -/

namespace Erdos142MirroredQuartics
open Finset Polynomial Erdos142FlexibleRadix

theorem eight {U : Finset ℕ} (ok : Admits 8 4 0 U) {a b c d : ℕ}
    (ha : a∈U) (hb : b∈U) (hc : c∈U) (hd : d∈U)
    (eq : 5*a+5*c=9*b+d) : a=b ∧ a=c ∧ a=d := by
  let values : Fin 8 → ℕ := ![d,c,b,a,a,b,c,d]
  let z := fun j : ℕ => values ⟨j%8,Nat.mod_lt _ (by decide)⟩
  let y : ℝ[X] := C (1/8) * ((C 2*X-C 7)^2-C 1)
  let p : ℝ[X] := C (a:ℝ)+C ((b:ℝ)-a)*y+C (((c:ℝ)-3*b+2*a)/6)*y*(y-C 1)
  have deg : p.natDegree≤4 := by unfold p y; compute_degree
  have eqR : 5*(a:ℝ)+5*c=9*b+d := by exact_mod_cast eq
  have ev (j : ℕ) (hj : j<8) : (z j:ℝ)=p.eval (j:ℝ) := by
    interval_cases j <;> norm_num [p,y,z,values] <;> linarith
  have inside (j : ℕ) (hj : j<8) : z j∈U := by
    interval_cases j <;> simp_all [z,values]
  have flat := ok z ⟨p,0,deg,by simp,fun j hj => by simpa using ev j hj⟩ inside
  have e1 := flat 1 (by decide)
  have e2 := flat 2 (by decide)
  have e3 := flat 3 (by decide)
  change c=d at e1
  change b=d at e2
  change a=d at e3
  exact ⟨e3.trans e2.symm,e3.trans e1.symm,e3⟩

theorem seven {U : Finset ℕ} (ok : Admits 7 4 0 U) {a b c d : ℕ}
    (ha : a∈U) (hb : b∈U) (hc : c∈U) (hd : d∈U)
    (eq : 10*a+6*c=15*b+d) : a=b ∧ a=c ∧ a=d := by
  let values : Fin 7 → ℕ := ![d,c,b,a,b,c,d]
  let z := fun j : ℕ => values ⟨j%7,Nat.mod_lt _ (by decide)⟩
  let y : ℝ[X] := (X-C 3)^2
  let p : ℝ[X] := C (a:ℝ)+C ((b:ℝ)-a)*y+C (((c:ℝ)-4*b+3*a)/12)*y*(y-C 1)
  have deg : p.natDegree≤4 := by unfold p y; compute_degree
  have eqR : 10*(a:ℝ)+6*c=15*b+d := by exact_mod_cast eq
  have ev (j : ℕ) (hj : j<7) : (z j:ℝ)=p.eval (j:ℝ) := by
    interval_cases j <;> norm_num [p,y,z,values] <;> linarith
  have inside (j : ℕ) (hj : j<7) : z j∈U := by
    interval_cases j <;> simp_all [z,values]
  have flat := ok z ⟨p,0,deg,by simp,fun j hj => by simpa using ev j hj⟩ inside
  have e1 := flat 1 (by decide)
  have e2 := flat 2 (by decide)
  have e3 := flat 3 (by decide)
  change c=d at e1
  change b=d at e2
  change a=d at e3
  exact ⟨e3.trans e2.symm,e3.trans e1.symm,e3⟩

end Erdos142MirroredQuartics
