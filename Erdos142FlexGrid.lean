import Erdos142FoldGrid

/-! Certificates for circle masks with arbitrary grid cells and an integral folding factor. -/

namespace Erdos142FlexGrid
open Erdos142FoldGrid

def Certificate (L M t : ℕ) (J : Finset ℕ) : Prop :=
  ∀ v A B : ℕ, 1≤v → v≤2*L → A<M*t*v → B<M*t*v →
    (∀ j<L, ((A+j*B)%(M*t*v))/v ∈ J) → ∀ j, j+2<L →
    (A+j*B)%(t*v)+(A+(j+2)*B)%(t*v)=2*((A+(j+1)*B)%(t*v))

private def cells (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs => band (i*v) ((i+1)*v) ||| cells v xs

private theorem bit_cells {v z : ℕ} (hv : 0<v) (xs : List ℕ) (h : z/v ∈ xs) :
    (cells v xs).testBit z = true := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    rw [cells,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with hi | hx
    · apply Or.inl
      rw [bit_band,←hi]
      exact ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul hv).mp (by omega)⟩
    · exact Or.inr (ih hx)

private def safe (n len s : ℕ) := ones (n-len*s) ||| band (len*(n-s)) n

private def pass (L M t v mask B : ℕ) : Bool :=
  let n := t*v
  let m := M*n
  let ok := starts m B (twice m mask) L
  let s := safe n (L-1) (B%n)
  allBelow (fun i =>
    let chunk := (ok >>> (i*n)) &&& ones n
    (chunk &&& s) == chunk) M

private def check (L M t : ℕ) (xs : List ℕ) : Bool :=
  allBelow (fun i =>
    let v := i+1
    let mask := cells v xs
    allBelow (pass L M t v mask) (M*t*v)) (2*L)

theorem of_check {L M t : ℕ} {xs : List ℕ} (ht : 0<t)
    (h : check L M t xs=true) : Certificate L M t xs.toFinset := by
  intro v A B hv hvL hA hB hits j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  let v := i+1
  let n := t*v
  let m := M*n
  let mask := cells v xs
  let ok := starts m B (twice m mask) L
  let s := safe n (L-1) (B%n)
  let chunk := (ok >>> (A/n*n)) &&& ones n
  have np : 0<n := Nat.mul_pos ht hv
  have am : A<m := by simpa only [m,n,v,Nat.mul_assoc] using hA
  have p := of_allBelow (of_allBelow h (i:=i) (by omega)) hB
  have pc : chunk &&& s = chunk :=
    of_decide_eq_true (of_allBelow p (i:=A/n) ((Nat.div_lt_iff_lt_mul np).mpr am))
  have good : ok.testBit A = true := by
    apply bit_starts am
    intro j hj
    have w := Nat.mod_lt (j*B) (show 0<m by omega)
    rw [bit_twice (by omega),Nat.mod_add_mod,Nat.add_comm (j*B)]
    apply bit_cells hv
    simpa only [m,n,v,Nat.mul_assoc,List.mem_toFinset] using hits j hj
  have an := Nat.mod_lt A np
  have decomp : A/n*n+A%n=A := by rw [Nat.mul_comm]; exact Nat.div_add_mod .. 
  have gc : chunk.testBit (A%n)=true := by
    simp [chunk,ones,an,good,decomp]
  have eq := congrArg (fun x : ℕ => x.testBit (A%n)) pc
  simp only [Nat.testBit_and,gc,Bool.true_and,s,safe,Nat.testBit_or,
    Bool.or_eq_true,ones,Nat.testBit_two_pow_sub_one,bit_band] at eq
  have dir : A%n+(L-1)*(B%n)<n ∨ (L-1)*(n-B%n)≤A%n := by
    rcases eq with a|b
    · exact Or.inl (Nat.add_lt_of_lt_sub (of_decide_eq_true a))
    · exact Or.inr b.1
  have step := unfolded np dir j hj
  have red (z : ℕ) : (2*(z%(2*n)))%(2*n)=2*(z%n) := by
    rw [Nat.mul_mod_mul_left,Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  simp only [red] at step
  change (A+j*B)%n+(A+(j+2)*B)%n=2*((A+(j+1)*B)%n)
  omega

end Erdos142FlexGrid
