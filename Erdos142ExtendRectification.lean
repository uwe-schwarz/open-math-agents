import Erdos142SyncPacking

/-! An affine lift on every fixed-length window extends to the full orbit. -/

namespace Erdos142ExtendRectification
open Erdos142SyncPacking

/-- Three overlapping samples determine two consecutive steps.
Hence any rectification certificate remains valid at every longer length. -/
theorem extend {T : Set ℝ} {M L k : ℕ} (hL : 3≤L) (hk : L≤k)
    (rect : Rectifies T M L) : Rectifies T M k := by
  intro x d hit
  let y (j : ℕ) := Int.fract ((M:ℝ)*Int.fract (x+(j:ℝ)*d))
  obtain ⟨z,hz⟩ := rect x d (fun j hj => hit j (by omega))
  refine ⟨z,?_⟩
  have window (s : ℕ) (hs : s+L≤k) : ∃ a b : ℝ,
      ∀ j<L, y (s+j)=a+(j:ℝ)*b := by
    have arg (j : ℕ) : x+((s+j:ℕ):ℝ)*d=(x+(s:ℝ)*d)+(j:ℝ)*d := by push_cast; ring
    obtain ⟨w,hw⟩ := rect (x+(s:ℝ)*d) d (fun j hj => by
      rw [←arg]; exact hit _ (by omega))
    refine ⟨Int.fract ((M:ℝ)*(x+(s:ℝ)*d)),(M:ℝ)*d-w,?_⟩
    intro j hj
    change Int.fract ((M:ℝ)*Int.fract (x+((s+j:ℕ):ℝ)*d))=_
    rw [arg,hw j hj]
  have second (j : ℕ) (hj : j+2<k) : y (j+2)+y j=2*y (j+1) := by
    let s := min j (k-L)
    let t := j-s
    have hs : s+t=j := by dsimp [s,t]; omega
    have ht : t+2<L := by dsimp [s,t]; omega
    obtain ⟨a,b,hw⟩ := window s (by dsimp [s]; omega)
    have e (i : ℕ) (hi : i≤2) : y (j+i)=a+((t+i:ℕ):ℝ)*b := by
      simpa only [←Nat.add_assoc,hs] using hw (t+i) (by omega)
    have e0 := e 0 (by decide)
    simp only [Nat.add_zero] at e0
    rw [e0,e 1 (by decide),e 2 (by decide)]
    push_cast; ring
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    change y j=_
    by_cases short : j<L
    · exact hz j short
    · let t := j-2
      have he : t+2=j := by dsimp [t]; omega
      have eq := second t (by omega)
      have h0 : y t=Int.fract ((M:ℝ)*x)+(t:ℝ)*((M:ℝ)*d-z) := ih t (by omega) (by omega)
      have h1 : y (t+1)=Int.fract ((M:ℝ)*x)+((t+1:ℕ):ℝ)*((M:ℝ)*d-z) :=
        ih _ (by omega) (by omega)
      rw [←he]
      rw [h0,h1] at eq
      push_cast at *
      linarith

end Erdos142ExtendRectification
