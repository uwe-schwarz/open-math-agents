import Erdos142FlexGrid
import Erdos142StripWitness
import Erdos142SyncPacking

/-! A bounded finite residue-grid certificate rectifies every real progression
whose fractional parts lie in the specified union of half-open cells. -/

noncomputable section
namespace Erdos142CellRectifier
open Finset MeasureTheory Erdos142SyncPacking

def cell (q i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/q) (((i:ℝ)+1)/q)

def mask (q : ℕ) (J : Finset ℕ) : Set ℝ := ⋃i∈J, cell q i

theorem measurable (q : ℕ) (J : Finset ℕ) : MeasurableSet (mask q J) :=
  J.measurableSet_biUnion (fun _ _ => measurableSet_Ico)

theorem subset_unit {q : ℕ} (hq : 0<q) {J : Finset ℕ} (sub : J⊆range q) :
    mask q J⊆Set.Ico 0 1 := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  intro x hx
  obtain ⟨i,hi,⟨hl,hr⟩⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨le_trans (by positivity) hl,hr.trans_le ((div_le_one qp).mpr ?_)⟩
  exact_mod_cast mem_range.mp (sub hi)

theorem volume_real {q : ℕ} (hq : 0<q) (J : Finset ℕ) :
    volume.real (mask q J)=(J.card:ℝ)/q := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have dis : (J:Set ℕ).PairwiseDisjoint (cell q) := by
    intro i hi j hj h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have one {a b : ℕ} (ha : x∈cell q a) (hb : x∈cell q b) : a≤b := by
      have z := (div_lt_div_iff_of_pos_right qp).mp (ha.1.trans_lt hb.2)
      have lt : a<b+1 := by exact_mod_cast z
      omega
    exact h (Nat.le_antisymm (one hx hy) (one hy hx))
  rw [mask,measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ico) (fun _ _ => measure_Ico_lt_top.ne)]
  have one (i : ℕ) : volume.real (cell q i)=1/(q:ℝ) := by
    rw [cell,Real.volume_real_Ico,←sub_div]
    simp
  simp only [one,sum_const,nsmul_eq_mul,mul_one_div]

theorem reduced (x d : ℝ) (j : ℕ) :
    Int.fract (x+(j:ℝ)*d)=Int.fract (Int.fract x+(j:ℝ)*Int.fract d) := by
  apply Int.fract_eq_fract.mpr
  exact ⟨⌊x⌋+(j:ℤ)*⌊d⌋,by simp only [Int.fract,Int.cast_add,Int.cast_mul,Int.cast_natCast];ring⟩

theorem index_mem {q : ℕ} {J : Finset ℕ} (hq : 0<q) (sub : J⊆range q) {x : ℝ}
    (hx : 0≤x) (hit : Int.fract x ∈ mask q J) : ⌊(q:ℝ)*x⌋₊%q∈J := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨i,hi,hl,hr⟩ := Set.mem_iUnion₂.mp hit
  have p : ⌊(q:ℝ)*Int.fract x⌋₊=i := (Nat.floor_eq_iff (mul_nonneg qp.le (Int.fract_nonneg x))).mpr
    ⟨by simpa only [mul_comm] using (div_le_iff₀ qp).mp hl,
      by simpa only [mul_comm] using (lt_div_iff₀ qp).mp hr⟩
  have e : (q:ℝ)*x=(q:ℝ)*Int.fract x+((q*⌊x⌋₊:ℕ):ℝ) := by
    have h := Int.fract_add_floor x
    rw [←Int.natCast_floor_eq_floor hx,Int.cast_natCast] at h
    push_cast
    linarith only [congrArg ((q:ℝ)*·) h |> fun hp => (by simpa [mul_add] using hp :
      (q:ℝ)*Int.fract x+q*⌊x⌋₊=q*x)]
  rw [e,Nat.floor_add_natCast (mul_nonneg qp.le (Int.fract_nonneg x)),p,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (mem_range.mp (sub hi))]
  exact hi

private theorem affine {L : ℕ} (F : ℕ→ℤ)
    (rise : ∀j, j+2<L → F j+F (j+2)=2*F (j+1)) :
    ∀j, j<L → F j=F 0+(j:ℤ)*(F 1-F 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | j
    · simp
    rcases j with _ | j
    · simp
    have e := rise j (by omega)
    rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at e
    push_cast at *
    linarith

/-- A bounded grid orbit has the same full (unwrapped) integer cell labels as
the given real orbit. The common slope and intercept are preserved throughout. -/
theorem grid_words {L q : ℕ} (hL : 2≤L) (hq : 0<q) (x d : ℝ) :
    ∃ v∈Icc 1 (2*L), ∃A∈range (q*v), ∃B∈range (q*v),
      ∀j<L,(A+j*B)/v=⌊(q:ℝ)*(Int.fract x+(j:ℝ)*Int.fract d)⌋₊ := by
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  let X := Int.fract x
  let D := Int.fract d
  let u (j : ℕ) := X+(j:ℝ)*D
  have up (j : ℕ) : 0≤u j := add_nonneg (Int.fract_nonneg x) (mul_nonneg (Nat.cast_nonneg j) (Int.fract_nonneg d))
  let N (j : ℕ) := ⌊(q:ℝ)*u j⌋₊
  let li (j : Fin L) : ℤ := N j.val
  let ri (j : Fin L) : ℤ := li j+1
  obtain ⟨v,hv,A,hA,B,hB,row⟩ := (Erdos142StripWitness.feasible_iff_grid hL q li ri).mp (by
    refine ⟨q*X,q*D,⟨mul_nonneg qp.le (Int.fract_nonneg _),mul_lt_of_lt_one_right qp (Int.fract_lt_one _)⟩,
      ⟨mul_nonneg qp.le (Int.fract_nonneg _),mul_lt_of_lt_one_right qp (Int.fract_lt_one _)⟩,?_⟩
    intro j
    have lo := Nat.floor_le (mul_nonneg qp.le (up j.val))
    have hi := Nat.lt_floor_add_one ((q:ℝ)*u j.val)
    dsimp [li,ri,N,u] at *
    push_cast
    constructor <;> linarith)
  let s (j:ℕ) := A+j*B
  have quot (j : ℕ) (hj : j<L) : s j/v=N j := by
    obtain ⟨lo,hi⟩ := row ⟨j,hj⟩
    change (v:ℤ)*(N j:ℕ)≤(A:ℤ)+(j:ℤ)*B at lo
    change (A:ℤ)+(j:ℤ)*B<(v:ℤ)*((N j:ℕ)+1) at hi
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact_mod_cast lo
    · rw [mul_comm]; exact_mod_cast hi
  exact ⟨v,hv,A,hA,B,hB,quot⟩

/-- The strips selected by a real input fix its quotient by each folding-cell
width. Their bounded rational witness has the same list of quotients. -/
theorem rectifies {L M t : ℕ} {J : Finset ℕ}
    (hL : 2≤L) (hM : 0<M) (ht : 0<t) (sub : J⊆range (M*t))
    (cert : Erdos142FlexGrid.Certificate L M t J) :
    Rectifies (mask (M*t) J) M L := by
  intro x d hits
  let q := M*t
  have hq : 0<q := Nat.mul_pos hM ht
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  let X := Int.fract x
  let D := Int.fract d
  let u (j : ℕ) := X+(j:ℝ)*D
  have up (j : ℕ) : 0≤u j := add_nonneg (Int.fract_nonneg x) (mul_nonneg (Nat.cast_nonneg j) (Int.fract_nonneg d))
  let N (j : ℕ) := ⌊(q:ℝ)*u j⌋₊
  obtain ⟨v,hv,A,hA,B,hB,quot⟩ := grid_words hL hq x d
  let s (j:ℕ) := A+j*B
  change ∀j<L,s j/v=N j at quot
  have vp : 0<v := (mem_Icc.mp hv).1
  have good := cert v A B (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 (mem_range.mp hA) (mem_range.mp hB) (by
    intro j hj
    change s j%(q*v)/v∈J
    rw [Nat.mod_mul_left_div_self,quot j hj]
    apply index_mem hq sub (up j)
    exact (reduced x d j) ▸ hits j hj)
  let F (j : ℕ) : ℤ := ⌊(M:ℝ)*u j⌋
  have top (j : ℕ) (hj : j<L) : ((s j/(t*v):ℕ):ℤ)=F j := by
    rw [Nat.mul_comm t v,←Nat.div_div_eq_div_mul,quot j hj]
    have e : (q:ℝ)*u j=(M*u j)*(t:ℝ) := by dsimp [q]; push_cast;ring
    dsimp only [N,F]
    rw [e,Nat.mul_cast_floor_div_cancel ht.ne',Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (up j))]
  have residue (j : ℕ) (hj : j<L) :
      ((s j%(t*v):ℕ):ℤ)+(t*v:ℕ)*F j=s j := by
    rw [←top j hj]; exact_mod_cast Nat.mod_add_div (s j) (t*v)
  have rise (j : ℕ) (hj : j+2<L) : F j+F (j+2)=2*F (j+1) := by
    have r0 := residue j (by omega)
    have r1 := residue (j+1) (by omega)
    have r2 := residue (j+2) hj
    have e : ((s j%(t*v):ℕ):ℤ)+(s (j+2)%(t*v):ℕ)=2*(s (j+1)%(t*v):ℕ) := by exact_mod_cast good j hj
    have lin : (s j:ℤ)+s (j+2)=2*s (j+1) := by dsimp [s]; ring
    apply mul_left_cancel₀ (show ((t*v:ℕ):ℤ)≠0 by exact_mod_cast (Nat.mul_pos ht vp).ne')
    linarith only [r0,r1,r2,e,lin]
  let z : ℤ := F 1-F 0+(M:ℤ)*⌊d⌋
  refine ⟨z,?_⟩
  intro j hj
  rw [reduced x d j,Erdos142Synchronizer.fract_fold,←Erdos142Synchronizer.fract_fold M x]
  have Fzero : F 0=⌊(M:ℝ)*X⌋ := by simp [F,u]
  change (M:ℝ)*u j-(F j:ℝ)=(M:ℝ)*X-(⌊(M:ℝ)*X⌋:ℤ)+(j:ℝ)*((M:ℝ)*d-z)
  rw [←Fzero]
  rw [affine F rise j hj]
  dsimp only [u,D,z,X]
  simp only [Int.fract,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

end Erdos142CellRectifier
