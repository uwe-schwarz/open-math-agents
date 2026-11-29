import Erdos142GeneralPacking

/-! # Digit sets depending on the source residue class

The two digits at the ends of a midpoint with carry one lie over
opposite source parities. Separate tests for these carries and for
progressions within a single digit set certify the packing.
-/

namespace Erdos142ParityDigits
open Erdos142General Finset

def MidFree (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=2*y → x=y

private def piece (M x : ℕ) (T : Finset ℕ) := T.image (fun t => M*x+t)

theorem packing {k N M : ℕ} (hk : 3≤k) (A : Finset ℕ)
    (sub : A ⊆ range N) (free : APFree k A)
    (T : ℕ → Finset ℕ) (fit : ∀ x, T x ⊆ range M) (cap : ∀ x, MidFree (T x))
    (safe : ∀ x y z, ∀ a ∈ T x, ∀ b ∈ T y, ∀ c ∈ T z,
      (M*x+a)+(M*z+c)=2*(M*y+b) → x+z=2*y) :
    ∑ x ∈ A, (T x).card ≤ r k (M*N) := by
  classical
  let B := A.biUnion (fun x => piece M x (T x))
  have band {x b} (hb : b∈piece M x (T x)) : M*x ≤ b ∧ b < M*(x+1) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have := mem_range.mp (fit x ht)
    rw [Nat.mul_add_one]
    omega
  have disj : (A : Set ℕ).PairwiseDisjoint (fun x => piece M x (T x)) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro b hb₁ hb₂
    obtain ⟨h₁,h₂⟩ := band hb₁
    obtain ⟨h₃,h₄⟩ := band hb₂
    rcases lt_or_gt_of_ne ne with h|h
    · exact (Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left M h) h₃)) h₂
    · exact (Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left M h) h₁)) h₄
  have card : B.card=∑ x ∈ A, (T x).card := by
    dsimp [B]
    rw [card_biUnion disj]
    apply sum_congr rfl
    intro x _
    apply card_image_of_injective
    exact fun _ _ eq => Nat.add_left_cancel eq
  rw [←card]
  apply le_r
  · intro b hb
    obtain ⟨x,hx,hb⟩ := mem_biUnion.mp hb
    exact mem_range.mpr (lt_of_lt_of_le (band hb).2 (Nat.mul_le_mul_left M (mem_range.mp (sub hx))))
  · intro a d h
    have wit (j : ℕ) : ∃ x t : ℕ, j<k → x∈A ∧ t∈T x ∧ M*x+t=a+j*d := by
      by_cases hj : j<k
      · obtain ⟨x,hx,ht⟩ := mem_biUnion.mp (h j hj)
        obtain ⟨t,ht,eq⟩ := mem_image.mp ht
        exact ⟨x,t,fun _=>⟨hx,ht,eq⟩⟩
      · exact ⟨0,0,fun h' => (hj h').elim⟩
    choose x t data using wit
    have memx (j) (hj : j<k) := (data j hj).1
    have memt (j) (hj : j<k) := (data j hj).2.1
    have eqn (j) (hj : j<k) := (data j hj).2.2
    have mid (j) (hj : j+2<k) : x j+x (j+2)=2*x (j+1) := by
      apply safe _ _ _ _ (memt j (by omega)) _ (memt (j+1) (by omega)) _ (memt (j+2) hj)
      rw [eqn j (by omega),eqn (j+1) (by omega),eqn (j+2) hj]
      ring
    have mono : x 0 ≤ x 1 := by
      by_contra! hh
      have hi := Nat.mul_le_mul_left M hh
      have lt := mem_range.mp (fit (x 1) (memt 1 (by omega)))
      have h₀ := eqn 0 (by omega)
      have h₁ := eqn 1 (by omega)
      rw [Nat.mul_succ] at hi
      simp at h₀ h₁
      omega
    let e := x 1-x 0
    have linear (j) (hj : j<k) : x j=x 0+j*e := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _|_|j
        · simp
        · simp [e]; omega
        · have hm := mid j hj
          rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at hm
          change x (j+2)=x 0+(j+2)*e
          rw [Nat.add_mul] at hm ⊢
          simp only [one_mul, two_mul] at hm ⊢
          omega
    have he := free (x 0) e (fun j hj => linear j hj ▸ memx j hj)
    have const (j) (hj : j<k) : x j=x 0 := by simpa [he] using linear j hj
    have f₀ := eqn 0 (by omega)
    have f₁ := eqn 1 (by omega)
    have f₂ := eqn 2 (by omega)
    have t₀ := memt 0 (by omega)
    have t₁ := memt 1 (by omega)
    have t₂ := memt 2 (by omega)
    rw [const 1 (by omega)] at f₁ t₁
    rw [const 2 (by omega)] at f₂ t₂
    simp at f₀ f₁ f₂
    have := cap _ _ t₀ _ t₁ _ t₂ (by omega)
    omega

def CrossFree (M : ℕ) (E O : Finset ℕ) : Prop :=
  ∀ e ∈ E, ∀ o ∈ O, ∀ b ∈ E ∪ O, e+o ≠ 2*b+M ∧ e+o+M ≠ 2*b

def parityTag (E O : Finset ℕ) (x : ℕ) := if x%2=0 then E else O

private theorem cross_symm {M E O} (h : CrossFree M E O) : CrossFree M O E := by
  intro o ho e he b hb
  simpa [add_comm o e] using h e he o ho b (by simpa [union_comm] using hb)

theorem parity_packing {k N M : ℕ} (hk : 3≤k) (E O : Finset ℕ)
    (he : E ⊆ range M) (ho : O ⊆ range M) (ce : MidFree E) (co : MidFree O)
    (cross : CrossFree M E O) :
    (E.card+O.card)*r k N ≤ 2*r k (M*N) := by
  classical
  obtain ⟨A,hA,hF,hsize⟩ := r_spec (k:=k) (by omega) N
  have cost (S T : Finset ℕ) (hs : S ⊆ range M) (ht : T ⊆ range M)
      (fs : MidFree S) (ft : MidFree T) (hc : CrossFree M S T) :
      ∑ x ∈ A, (parityTag S T x).card ≤ r k (M*N) := by
    have fit (x) : parityTag S T x ⊆ range M := by
      unfold parityTag; split <;> assumption
    apply packing hk A hA hF _ fit (fun x => by unfold parityTag; split <;> assumption)
    intro x y z a ha b hb c hcr eq
    have la := mem_range.mp (fit _ ha)
    have lb := mem_range.mp (fit _ hb)
    have lc := mem_range.mp (fit _ hcr)
    have num : M*(x+z)+(a+c)=M*(2*y)+2*b := by nlinarith only [eq]
    have gap₁ : x+z≤2*y+1 := by
      by_contra! hh
      have hh' := Nat.mul_le_mul_left M (show 2*y+2≤x+z by omega)
      rw [Nat.mul_add] at hh'
      omega
    have gap₂ : 2*y≤x+z+1 := by
      by_contra! hh
      have hh' := Nat.mul_le_mul_left M (show x+z+2≤2*y by omega)
      rw [Nat.mul_add] at hh'
      omega
    have bm : b∈S∪T := by
      unfold parityTag at hb
      split at hb
      · exact mem_union_left _ hb
      · exact mem_union_right _ hb
    by_contra hn
    have altern : (x%2=0 ∧ z%2≠0) ∨ (x%2≠0 ∧ z%2=0) := by omega
    have forbidden : a+c ≠ 2*b+M ∧ a+c+M ≠ 2*b := by
      rcases altern with ⟨hx,hz⟩|⟨hx,hz⟩
      · exact hc _ (by simpa [parityTag,hx] using ha) _ (by simpa [parityTag,hz] using hcr) _ bm
      · exact (add_comm c a) ▸ hc c (by simpa [parityTag,hz] using hcr) a
            (by simpa [parityTag,hx] using ha) _ bm
    rcases (show x+z=2*y+1 ∨ 2*y=x+z+1 by omega) with h|h
    · rw [h,Nat.mul_add] at num
      omega
    · rw [show M*(2*y)=M*(x+z)+M by rw [h,Nat.mul_succ]] at num
      omega
  have h₁ := cost E O he ho ce co cross
  have h₂ := cost O E ho he co ce (cross_symm cross)
  have hadd := Nat.add_le_add h₁ h₂
  rw [←sum_add_distrib] at hadd
  have hs (x) : (parityTag E O x).card+(parityTag O E x).card=E.card+O.card := by
    by_cases hx : x%2=0 <;> simp [parityTag,hx,add_comm]
  simp_rw [hs] at hadd
  simpa [hsize,Nat.mul_comm, two_mul] using hadd

theorem six {k : ℕ} (hk : 3≤k) (N : ℕ) :
    5*r k N ≤ 2*r k (6*N) := by
  let E : Finset ℕ := {0,4,5}
  let O : Finset ℕ := {3,5}
  exact parity_packing (k:=k) (N:=N) (M:=6) hk E O (by decide) (by decide)
    (by unfold MidFree; decide +revert) (by unfold MidFree; decide +revert)
    (by unfold CrossFree; decide +revert)

theorem thirteen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    9*r k N ≤ 2*r k (13*N) := by
  let E : Finset ℕ := {1,2,5,7,10,11}
  let O : Finset ℕ := {1,3,11}
  have h := parity_packing (k:=k) (N:=N) (M:=13) hk E O (by decide) (by decide)
    (by unfold MidFree; decide +revert) (by unfold MidFree; decide +revert)
    (by unfold CrossFree; decide +revert)
  exact h


theorem fifteen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    5*r k N ≤ r k (15*N) := by
  let E : Finset ℕ := {0,3,4,10,11,14}
  let O : Finset ℕ := {0,6,8,14}
  have h := parity_packing (k:=k) (N:=N) (M:=15) hk E O (by decide) (by decide)
    (by unfold MidFree; decide +revert) (by unfold MidFree; decide +revert)
    (by unfold CrossFree; decide +revert)
  change 10*r k N ≤ 2*r k (15*N) at h
  omega

theorem seventeen {k : ℕ} (hk : 3≤k) (N : ℕ) :
    11*r k N ≤ 2*r k (17*N) := by
  let E : Finset ℕ := {1,6,10,12,15,16}
  let O : Finset ℕ := {8,10,11,15,16}
  exact parity_packing (k:=k) (N:=N) (M:=17) hk E O (by decide) (by decide)
    (by unfold MidFree; decide +revert) (by unfold MidFree; decide +revert)
    (by unfold CrossFree; decide +revert)

end Erdos142ParityDigits
