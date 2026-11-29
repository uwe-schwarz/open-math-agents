import Erdos142LiftGrid
import Erdos142CellRectifier
import Erdos142LiftPacking

/-! A bounded integral correction on each occupied circle cell supports arbitrary affine lifts. -/

noncomputable section
namespace Erdos142CellAffine
open Finset Erdos142CellRectifier

def phase (q M : ℕ) (b : ℕ→ℕ) (y : ℝ) : ℝ := M*y+b ⌊(q:ℝ)*y⌋₊

private theorem index_eq {q : ℕ} (hq : 0<q) {u : ℝ} (hu : 0≤u) :
    ⌊(q:ℝ)*u⌋₊%q=⌊(q:ℝ)*Int.fract u⌋₊ := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have term : (q:ℝ)*u=(q:ℝ)*Int.fract u+((q*⌊u⌋₊:ℕ):ℝ) := by
    have e := Int.fract_add_floor u
    rw [←Int.natCast_floor_eq_floor hu,Int.cast_natCast] at e
    simpa only [Nat.cast_mul,mul_add] using (congrArg ((q:ℝ)*·) e).symm
  rw [term,Nat.floor_add_natCast (mul_nonneg qp.le (Int.fract_nonneg u)),Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  apply (Nat.floor_lt (mul_nonneg qp.le (Int.fract_nonneg u))).mpr
  exact mul_lt_of_lt_one_right qp (Int.fract_lt_one u)

private theorem index_mem_mask {q : ℕ} (hq : 0<q) {y : ℝ} {J : Finset ℕ} (hy : y∈mask q J) :
    ⌊(q:ℝ)*y⌋₊∈J := by
  obtain ⟨i,hi,hl,hr⟩ := Set.mem_iUnion₂.mp hy
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have lo := (div_le_iff₀ qp).mp hl
  have up := (lt_div_iff₀ qp).mp hr
  have eq : ⌊(q:ℝ)*y⌋₊=i := (Nat.floor_eq_iff (by
    rw [mul_comm]; exact (Nat.cast_nonneg i).trans lo)).mpr (by simpa only [mul_comm] using And.intro lo up)
  exact eq ▸ hi

theorem lift {L q M K : ℕ} {J : Finset ℕ} (b : ℕ→ℕ)
    (hL : 2≤L) (hq : 0<q) (sub : J⊆range q) (hb : ∀i∈J,b i≤K)
    (cert : Erdos142LiftGrid.Certificate L q M J b) :
    Erdos142LiftPacking.Lift (mask q J) M L ((M:ℝ)+K) (phase q M b) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨yp,y1⟩ := subset_unit hq sub hy
    have ub : (b ⌊(q:ℝ)*y⌋₊:ℝ)≤K := by exact_mod_cast hb _ (index_mem_mask hq hy)
    dsimp [phase]
    exact ⟨by positivity,add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) y1.le) ub⟩
  · intro y _
    exact ⟨b ⌊(q:ℝ)*y⌋₊,by simp [phase]⟩
  intro x d hit
  let u (j:ℕ) := Int.fract x+(j:ℝ)*Int.fract d
  have up (j : ℕ) : 0≤u j :=
    add_nonneg (Int.fract_nonneg x) (mul_nonneg (Nat.cast_nonneg j) (Int.fract_nonneg d))
  obtain ⟨v,hv,A,hA,B,hB,quot⟩ := grid_words hL hq x d
  let n := q*v
  have np : 0<n := Nat.mul_pos hq (mem_Icc.mp hv).1
  let s (j:ℕ) := A+j*B
  let C (j:ℕ) := (s j%n)/v
  let V (j:ℕ) := M*(s j%n)+n*b (C j)
  have ix (j : ℕ) (hj : j<L) : C j=⌊(q:ℝ)*Int.fract (u j)⌋₊ := by
    change (s j%(q*v))/v=_
    rw [Nat.mod_mul_left_div_self,show s j/v=⌊(q:ℝ)*u j⌋₊ from quot j hj,index_eq hq (up j)]
  have good : ∀j,j+2<L → V j+V (j+2)=2*V (j+1) := by
    apply cert v A B (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 (mem_range.mp hA) (mem_range.mp hB)
    intro j hj
    change C j∈J
    rw [ix j hj]
    apply index_mem_mask hq
    exact (reduced x d j) ▸ hit j hj
  have carry (j : ℕ) (hj : j<L) : ((s j/n:ℕ):ℤ)=⌊u j⌋ := by
    change ((s j/(q*v):ℕ):ℤ)=_
    rw [Nat.mul_comm q v,←Nat.div_div_eq_div_mul,show s j/v=⌊(q:ℝ)*u j⌋₊ from quot j hj,
      Nat.cast_mul_floor_div_cancel hq.ne',Int.natCast_floor_eq_floor (up j)]
  have line (j : ℕ) (hj : j<L) :
      (n:ℝ)*(phase q M b (Int.fract (u j)))=(V j:ℝ)+(M:ℝ)*(n*u j-s j) := by
    have car : ((s j/n:ℕ):ℝ)=(⌊u j⌋:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (carry j hj)
    have id : ((s j%n:ℕ):ℝ)+(n:ℝ)*⌊u j⌋=s j := by
      rw [←car]; exact_mod_cast Nat.mod_add_div (s j) n
    dsimp only [V,phase]
    push_cast
    rw [ix j hj]
    simp only [Int.fract]
    have z := congrArg ((M:ℝ)*·) id
    linarith
  intro j hj
  have e : (V j:ℝ)+V (j+2)=2*V (j+1) := by exact_mod_cast good j hj
  have r0 := line j (by omega)
  have r1 := line (j+1) (by omega)
  have r2 := line (j+2) hj
  rw [reduced x d j,reduced x d (j+1),reduced x d (j+2)]
  change phase q M b (Int.fract (u j))+phase q M b (Int.fract (u (j+2)))=
    2*phase q M b (Int.fract (u (j+1)))
  apply mul_left_cancel₀ (show (n:ℝ)≠0 by exact_mod_cast np.ne')
  rw [mul_add,r0,r2,mul_left_comm,r1]
  dsimp only [s,u] at *
  push_cast
  linarith only [e]

end Erdos142CellAffine
