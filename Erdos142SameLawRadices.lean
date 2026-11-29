import Erdos142OppositePhases

/-! One signed law at radix q detects compatible units at the given phase or
compatible doubles at both lifts of that phase. -/
namespace Erdos142SameLawRadices
open Erdos142CarryPalette Erdos142OppositePhases Finset

def residue (q s : ℕ) (X : Fin 3→ℕ) := diff (fun i=>(((X i+s)%q:ℕ):ℤ))

def carry (q s : ℕ) (X : Fin 3→ℕ) := residue q s X/(q:ℤ)

private theorem form {q : ℕ} (hq : 0<q) (s : ℕ) (X : Fin 3→ℕ) (m : ℤ)
    (hx : diff (fun i=>(X i:ℤ))=q*m) :
    residue q s X=q*carry q s X ∧ -1≤carry q s X ∧ carry q s X≤1 := by
  let b (i : Fin 3) : ℤ := ((X i+s)/q:ℕ)
  let r (i : Fin 3) : ℤ := ((X i+s)%q:ℕ)
  have rep (i : Fin 3) : (q:ℤ)*b i+r i=X i+s := by
    dsimp [b,r]; exact_mod_cast Nat.div_add_mod (X i+s) q
  have eq : residue q s X=q*(m-diff b) := by
    change diff r=q*(m-diff b)
    unfold diff at hx ⊢; linear_combination hx-2*rep 1+rep 0+rep 2
  have pos : (0:ℤ)<q := by exact_mod_cast hq
  have val : carry q s X=m-diff b := by rw [carry,eq,Int.mul_ediv_cancel_left _ pos.ne']
  have eq' := eq.trans (congrArg ((q:ℤ)*·) val.symm)
  have rr (i : Fin 3) : 0≤r i ∧ r i<q :=
    ⟨Int.natCast_nonneg _,by dsimp [r]; exact_mod_cast Nat.mod_lt _ hq⟩
  have a:=rr 0;have b:=rr 1;have c:=rr 2
  have bd : -2*(q:ℤ)<residue q s X ∧ residue q s X<2*q := by
    change -2*(q:ℤ)<diff r ∧ diff r<2*q
    unfold diff; omega
  refine ⟨eq',?_,?_⟩
  · by_contra! hh
    have := mul_le_mul_of_nonneg_left (show carry q s X≤ -2 by omega) pos.le
    nlinarith only [this,eq',bd.1]
  · by_contra! hh
    have := mul_le_mul_of_nonneg_left (show 2≤carry q s X by omega) pos.le
    nlinarith only [this,eq',bd.2]

/-- A double whose residue carry agrees with its sign lifts at every phase
congruent to s modulo q (hence at both phases modulo 2q). -/
theorem double_lifts {q : ℕ} (hq : 0<q) (s t : ℕ) (X : Fin 3→ℕ) (d : ℤ)
    (sg : d=1 ∨ d= -1) (hx : diff (fun i=>(X i:ℤ))=(2*q:ℕ)*d)
    (fav : residue q s X=q*d) : lifts (2*q) (s+t*q) X := by
  let r (i : Fin 3) : ℕ := (X i+s)%q
  let R (i : Fin 3) : ℕ := (X i+(s+t*q))%(2*q)
  let b (i : Fin 3) : ℤ := (R i/q:ℕ)
  have modr (i) : R i%q=r i := by
    dsimp [R,r]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 2),←Nat.add_assoc,Nat.add_mul_mod_self_right]
  have split (i) : (q:ℤ)*b i+r i=R i := by
    dsimp [b]; rw [←modr i]; exact_mod_cast Nat.div_add_mod (R i) q
  have bits (i) : 0≤b i ∧ b i≤1 := by
    refine ⟨Int.natCast_nonneg _,?_⟩
    have lim : R i<q*2 := by simpa [R,Nat.mul_comm] using (Nat.mod_lt (X i+(s+t*q)) (by omega : 0<2*q))
    have := Nat.div_lt_of_lt_mul lim
    dsimp [b]; omega
  obtain ⟨two,_,_⟩:=form (q:=2*q) (by omega) (s+t*q) X d hx
  let v := carry (2*q) (s+t*q) X
  have eq : (q:ℤ)*(2*v-d-diff b)=0 := by
    change diff (fun i=>(R i:ℤ))=(2*q:ℕ)*v at two
    change diff (fun i=>(r i:ℤ))=q*d at fav
    push_cast at two
    unfold diff at fav two ⊢
    linear_combination -two+fav-split 0+2*split 1-split 2
  have nu : (q:ℤ)≠0 := by exact_mod_cast hq.ne'
  have cancel := (mul_eq_zero.mp eq).resolve_left nu
  have x:=bits 0;have y:=bits 1;have z:=bits 2
  apply compatible (by omega) _ X d v hx two <;>
    unfold diff at cancel <;> rcases sg with rfl|rfl <;> omega

/-- Deficiency below two after the residue test is witnessed by a compatible
unit or by a double compatible at every lift of the same phase. -/
theorem pointwise {q : ℕ} (hq : 0<q) (s : ℕ) (X : Fin 3→ℕ) (m : ℤ) (nz : m≠0)
    (hx : diff (fun i=>(X i:ℤ))=q*m) :
    open scoped Classical in
    2 ≤ |m| - Int.sign m*carry q s X +
      (if |m|=1 ∧ lifts q s X then 2 else 0) +
      (if |m|=2 ∧ ∀t : ℕ,lifts (2*q) (s+t*q) X then 1 else 0) := by
  classical
  obtain ⟨base,lo,hi⟩:=form hq s X m hx
  by_cases sm : |m|≤2
  · obtain ⟨ml,mr⟩ := (abs_le.mp sm)
    interval_cases m
    · norm_num [show Int.sign 2=1 by decide] at base hx ⊢
      by_cases e : carry q s X= -1
      · have all (t : ℕ) := double_lifts hq s t X (-1) (Or.inr rfl)
          (by push_cast; linarith only [hx]) (by rw [base,e])
        simp [all,e]
      · split_ifs <;> omega
    · norm_num [show Int.sign 2=1 by decide] at base hx ⊢
      by_cases e : carry q s X≤0
      · have hit := compatible hq s X (-1) (carry q s X)
          (by simpa using hx) base (by omega) (by omega)
        change lifts q s X at hit
        simp [hit]; omega
      · split_ifs <;> omega
    · contradiction
    · norm_num [show Int.sign 2=1 by decide] at base hx ⊢
      by_cases e : 0≤carry q s X
      · have hit := compatible hq s X 1 (carry q s X)
          (by simpa using hx) base (by omega) (by omega)
        change lifts q s X at hit
        simp [hit]; omega
      · split_ifs <;> omega
    · norm_num [show Int.sign 2=1 by decide] at base hx ⊢
      by_cases e : carry q s X=1
      · have all (t : ℕ) := double_lifts hq s t X 1 (Or.inl rfl)
          (by push_cast; linarith only [hx]) (by rw [base,e])
        simp [all,e]
      · split_ifs <;> omega
  · rcases lt_or_gt_of_ne nz with neg|pos
    · rw [Int.sign_eq_neg_one_of_neg neg]; split_ifs <;> omega
    · rw [Int.sign_eq_one_of_pos pos]; split_ifs <;> omega

/-- The weighted inequality compares both radices for the same law. -/
theorem mass {ι : Type*} (I : Finset ι) (X : ι → Fin 3 → ℕ) (m : ι → ℤ)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) {q : ℕ} (hq : 0 < q) (s : ℕ)
    (nz : ∀ i ∈ I, m i ≠ 0)
    (defect : ∀ i ∈ I, diff (fun j => (X i j : ℤ)) = q * m i) :
    open scoped Classical in
    2 * (∑ i ∈ I, w i) ≤
      (∑ i ∈ I, w i * ((|m i| : ℤ) : ℝ)) -
      (∑ i ∈ I, w i * ((Int.sign (m i) * carry q s (X i) : ℤ) : ℝ)) +
      2 * (∑ i ∈ I, if |m i| = 1 ∧ lifts q s (X i) then w i else 0) +
      (∑ i ∈ I, if |m i| = 2 ∧ ∀ t : ℕ, lifts (2*q) (s+t*q) (X i)
        then w i else 0) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have pt := pointwise hq s (X i) (m i) (nz i hi) (defect i hi)
  have hr : (2 : ℝ) ≤ ((|m i| : ℤ) : ℝ) -
      ((Int.sign (m i) * carry q s (X i) : ℤ) : ℝ) +
      (if |m i| = 1 ∧ lifts q s (X i) then 2 else 0) +
      (if |m i| = 2 ∧ ∀ t : ℕ, lifts (2*q) (s+t*q) (X i) then 1 else 0) := by
    split_ifs at pt ⊢ <;> exact_mod_cast pt
  have hh := mul_le_mul_of_nonneg_left hr (hw i hi)
  split_ifs at hh ⊢ <;> linarith only [hh]

/-- The three low tags of the unaligned-unit construction. -/
def tag (i : Fin 3) : ℤ := ![7, 8, 12] i

/-- These tags constitute a cyclic cap. -/
theorem tag_cap : ∀ i j k : Fin 3, (tag i + tag k - 2 * tag j) % 15 = 0 →
    i = j ∧ k = j := by decide

/-- All cyclic units have positive defect and the opposite residue carry. -/
theorem tag_units : ∀ i j k : Fin 3,
    (tag i + tag k - 2 * tag j) % 15 = 3 ∨
    (tag i + tag k - 2 * tag j) % 15 = 12 →
    (tag i + tag k - 2 * tag j) % 15 = 3 ∧
    tag i % 3 + tag k % 3 - 2 * (tag j % 3) = -3 := by decide

end Erdos142SameLawRadices
