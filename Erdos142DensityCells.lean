import Mathlib.Tactic

/-! Density refinement on intervals divided into equal integer cells. -/

open Finset

namespace Erdos142DensityCells

/-- Number of elements of `S` in the interval of length `w` starting at `u`. -/
def mass (S : Finset ℕ) (u w : ℕ) : ℕ := (S ∩ Ico u (u+w)).card

theorem mass_le_width (S : Finset ℕ) (u w : ℕ) : mass S u w ≤ w := by
  simpa [mass] using card_le_card (inter_subset_right : S ∩ Ico u (u+w) ⊆ Ico u (u+w))

theorem mass_add (S : Finset ℕ) (u v w : ℕ) :
    mass S u (v+w) = mass S u v + mass S (u+v) w := by
  have hd := Ico_disjoint_Ico_consecutive u (u+v) (u+v+w)
  have hd' : Disjoint (S ∩ Ico u (u+v)) (S ∩ Ico (u+v) (u+v+w)) :=
    hd.mono inter_subset_right inter_subset_right
  unfold mass
  rw [← card_union_of_disjoint hd', ← inter_union_distrib_left,
    Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.add_assoc]

theorem sum_cell_mass (S : Finset ℕ) (u B w : ℕ) :
    ∑ i ∈ range B, mass S (u+i*w) w = mass S u (B*w) := by
  induction B with
  | zero => simp [mass]
  | succ B ih => rw [sum_range_succ, ih, Nat.succ_mul, mass_add]

private lemma heavier_cell (S : Finset ℕ) (u B w : ℕ) (hB : 0 < B)
    {p β step : ℝ} (hg : β + B*step ≤ p) (hs : 0 ≤ step)
    (hroot : p*(B*w : ℕ) ≤ mass S u (B*w))
    (hbad : ∃ j < B, (mass S (u+j*w) w : ℝ) < β*w) :
    ∃ i < B, (p+step)*w ≤ mass S (u+i*w) w := by
  obtain ⟨j,hj,hj'⟩ := hbad
  by_contra! hn
  let F (i : ℕ) := (mass S (u+i*w) w : ℝ)
  have hsum : ∑ i ∈ range B, F i = (mass S u (B*w) : ℝ) := by
    dsimp [F]
    exact_mod_cast sum_cell_mass S u B w
  have hjmem := mem_range.mpr hj
  have hother : (∑ i ∈ (range B).erase j, F i) ≤
      ∑ _i ∈ (range B).erase j, (p+step)*w := by
    apply sum_le_sum
    intro i hi
    exact (hn i (mem_range.mp (mem_of_mem_erase hi))).le
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hjmem, card_range] at hother
  have he := add_sum_erase (range B) F hjmem
  rw [hsum] at he
  have hcount : ((B-1 : ℕ) : ℝ) = B-1 := by rw [Nat.cast_sub hB, Nat.cast_one]
  rw [hcount] at hother
  have hbad' : F j < β*w := hj'
  have hgain := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg w : (0:ℝ) ≤ w)
  push_cast at hroot
  nlinarith [mul_nonneg hs (Nat.cast_nonneg w : (0:ℝ) ≤ w)]

/-- At each failed subdivision the density of some child rises by `step`.
A tree too deep for this increase to persist has a parent with all cells dense. -/
theorem exists_dense_cells (S : Finset ℕ) (B w depth : ℕ) (hB : 0 < B) (hw : 0 < w)
    {p β step : ℝ} (hstep : 0 ≤ step) (hg : β+B*step ≤ p)
    (htop : 1 < p+depth*step) (start : ℕ)
    (hroot : p*(B^depth*w : ℕ) ≤ mass S start (B^depth*w)) :
    ∃ u v : ℕ, start ≤ u ∧ w ≤ v ∧ u+B*v ≤ start+B^depth*w ∧
      ∀ i < B, β*v ≤ mass S (u+i*v) v := by
  induction depth generalizing start p with
  | zero =>
    simp at htop hroot
    have hcap : (mass S start w : ℝ) ≤ w := by exact_mod_cast mass_le_width S start w
    have hw' : (0:ℝ) < w := by exact_mod_cast hw
    nlinarith [mul_pos (sub_pos.mpr htop) hw']
  | succ d ih =>
    let v := B^d*w
    have hlen : B^(d+1)*w = B*v := by dsimp [v]; ring
    rw [hlen] at hroot ⊢
    by_cases hall : ∀ i < B, β*v ≤ mass S (start+i*v) v
    · refine ⟨start,v,le_rfl,?_,le_rfl,hall⟩
      exact Nat.le_mul_of_pos_left w (pow_pos hB _)
    · push Not at hall
      obtain ⟨i,hi,hi'⟩ := heavier_cell S start B v hB hg hstep hroot hall
      have hg' : β+B*step ≤ p+step := by linarith
      have htop' : 1 < p+step+d*step := by push_cast at htop; linarith
      obtain ⟨x,y,hx,hy,hend,hcells⟩ := ih hg' htop' (start+i*v) hi'
      refine ⟨x,y,by omega,hy,?_,hcells⟩
      have hclose := Nat.mul_le_mul_right v (show i+1 ≤ B from hi)
      rw [Nat.succ_mul] at hclose
      change x+B*y ≤ start+i*v+v at hend
      omega

/-- At every sufficiently large length, an interval of comparable length has all
`B` equal cells of density at least `β`, whenever global density is at least `α`. -/
theorem eventually_dense_cells (B : ℕ) (hB : 2 ≤ B) {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, α*(N : ℝ) ≤ mass S 0 N →
      ∃ u v : ℕ, 0 < v ∧ N ≤ C*v ∧ u+B*v ≤ N ∧
        ∀ i < B, β*v ≤ mass S (u+i*v) v := by
  let p := (α+β)/2
  have hp : β < p := by dsimp [p]; linarith
  have hpa : p < α := by dsimp [p]; linarith
  have hp₀ : 0 ≤ p := hβ.trans hp.le
  let step := (p-β)/(B:ℝ)
  have hB₀ : 0 < B := by omega
  have hB' : (0:ℝ) < B := by exact_mod_cast hB₀
  have hs : 0 < step := div_pos (sub_pos.mpr hp) hB'
  have hg : β+B*step ≤ p := by dsimp [step]; field_simp; nlinarith
  obtain ⟨d,hd⟩ := exists_nat_gt ((1-p)/step)
  have htop : 1 < p+d*step := by have := (div_lt_iff₀ hs).mp hd; linarith
  let Q := B^d
  have hQ : 0 < Q := pow_pos hB₀ _
  obtain ⟨K,hK⟩ := exists_nat_gt ((Q:ℝ)/(α-p))
  refine ⟨2*Q,Q+K,?_⟩
  intro N hN S hmass
  let w := N/Q
  have hw : 0 < w := Nat.div_pos (by omega) hQ
  have hlen : Q*w+N%Q=N := Nat.div_add_mod N Q
  have hrem := Nat.mod_lt N hQ
  have hK' : (K:ℝ) ≤ N := by exact_mod_cast (by omega : K ≤ N)
  have hloss := (div_lt_iff₀ (sub_pos.mpr hpa)).mp (hK.trans_le hK')
  have hcut := mass_add S 0 (Q*w) (N%Q)
  rw [hlen,zero_add] at hcut
  have htail : mass S (Q*w) (N%Q) ≤ Q := (mass_le_width _ _ _).trans hrem.le
  have hdrop : (mass S 0 N : ℝ) ≤ (mass S 0 (Q*w) : ℝ)+Q := by
    exact_mod_cast (by omega : mass S 0 N ≤ mass S 0 (Q*w)+Q)
  have hprefix : (Q*w:ℕ) ≤ N := by omega
  have hrel := mul_le_mul_of_nonneg_left (show ((Q*w:ℕ):ℝ) ≤ N by exact_mod_cast hprefix) hp₀
  have hbase : p*(Q*w:ℕ) ≤ mass S 0 (Q*w) := by nlinarith only [hloss,hdrop,hmass,hrel]
  obtain ⟨u,v,_,hwv,hend,hcells⟩ := exists_dense_cells S B w d hB₀ hw hs.le hg htop 0 hbase
  have hQw : Q ≤ Q*w := Nat.le_mul_of_pos_right _ hw
  have hQv := Nat.mul_le_mul_left Q hwv
  refine ⟨u,v,hw.trans_le hwv,?_,?_,hcells⟩
  · rw [Nat.mul_assoc]; omega
  · exact (by simpa only [zero_add] using hend : u+B*v ≤ Q*w).trans hprefix

end Erdos142DensityCells
