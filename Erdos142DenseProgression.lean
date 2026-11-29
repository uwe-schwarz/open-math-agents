import Erdos142GeneralPacking
import Erdos142FourierRegularity

/-! # Uniform cap density on long arithmetic progressions at a selected scale -/

namespace Erdos142DenseProgression

open Finset Erdos142General Erdos142FourierRegularity

/-- The indices in a finite progression with common difference greater than zero
map into the specified interval. -/
def Fits (N a q n : ℕ) : Prop := 0<q ∧ a+(n-1)*q<N

private theorem slice_free {k a q m : ℕ} {S : Finset ℕ} (cap : APFree k S) (hq : 0<q) :
    APFree k (slice S a q m) := by
  intro x d line
  have z := cap (a+x*q) (d*q) (by
    intro j hj
    obtain ⟨_,hit⟩ := mem_filter.mp (line j hj)
    convert hit using 1
    ring)
  rcases Nat.mul_eq_zero.mp z with l|r
  · exact l
  · omega

/-- Under an explicit power comparison, some progression at least as dense
as the starting one controls the occupancy of every progression at the next
smaller scale, throughout the original ambient interval. -/
theorem finite {k b h m N : ℕ} {A : Finset ℕ} (ac : APFree k A)
    (s a q : ℕ) (fit : Fits N a q (b^s*m))
    (budget : (h*b)^s*r k m < (h+1)^s*(slice A a q (b^s*m)).card) :
    ∃ i<s, ∃ u v, Fits N u v (b^(i+1)*m) ∧
      (b^(i+1)*m)*(slice A a q (b^s*m)).card ≤ (b^s*m)*(slice A u v (b^(i+1)*m)).card ∧
      ∀ c d, Fits N c d (b^i*m) →
        h*b*(slice A c d (b^i*m)).card ≤ (h+1)*(slice A u v (b^(i+1)*m)).card := by
  induction s generalizing a q with
  | zero =>
    simp only [pow_zero,one_mul] at budget
    have z : (slice A a q m).card ≤ r k m :=
      le_r (show slice A a q m ⊆ range m from filter_subset ..) (slice_free ac fit.1)
    exact (Nat.not_lt_of_ge z budget).elim
  | succ s ih =>
    let V := (slice A a q (b^(s+1)*m)).card
    by_cases good : ∀ c d, Fits N c d (b^s*m) →
        h*b*(slice A c d (b^s*m)).card ≤ (h+1)*V
    · exact ⟨s,Nat.lt_succ_self _,a,q,fit,le_rfl,good⟩
    push Not at good
    obtain ⟨c,d,chart,rise⟩ := good
    let W := (slice A c d (b^s*m)).card
    change (h+1)*V<h*b*W at rise
    change (h*b)^(s+1)*r k m < (h+1)^(s+1)*V at budget
    have inc : (h*b)^s*r k m < (h+1)^s*W := by
      apply Nat.lt_of_mul_lt_mul_left (a:=h*b)
      calc
        h*b*((h*b)^s*r k m) = (h*b)^(s+1)*r k m := by rw [pow_succ];ring
        _ < (h+1)^(s+1)*V := budget
        _ ≤ (h+1)^s*(h*b*W) := by
          simpa only [pow_succ,Nat.mul_assoc] using (Nat.mul_le_mul_left ((h+1)^s) rise.le)
        _ = h*b*((h+1)^s*W) := by ring
    obtain ⟨i,il,u,v,uv,pop,uniform⟩ := ih c d chart inc
    change (b^(i+1)*m)*W ≤ (b^s*m)*(slice A u v (b^(i+1)*m)).card at pop
    have extract : V≤b*W := by
      by_contra! contrary
      have mul := Nat.mul_le_mul_left h contrary.le
      nlinarith only [rise,mul]
    refine ⟨i,by omega,u,v,uv,?_,uniform⟩
    change (b^(i+1)*m)*V ≤ (b^(s+1)*m)*(slice A u v (b^(i+1)*m)).card
    calc
      _ ≤ (b^(i+1)*m)*(b*W) := Nat.mul_le_mul_left _ extract
      _ = b*((b^(i+1)*m)*W) := by ring
      _ ≤ _ := by simpa only [pow_succ'] using
        (show b*((b^(i+1)*m)*W)≤(b*b^s*m)*(slice A u v (b^(i+1)*m)).card by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left b pop)

/-- Start with the cap in the entire interval. -/
theorem interval_uniform {k b h m s : ℕ} {A : Finset ℕ} (hb : 0 < b) (hm : 0 < m)
    (inside : A⊆range (b^s*m)) (ac : APFree k A)
    (budget : (h*b)^s*r k m < (h+1)^s*A.card) :
    ∃ i<s, ∃ u v, Fits (b^s*m) u v (b^(i+1)*m) ∧
      (b^(i+1)*m)*A.card≤(b^s*m)*(slice A u v (b^(i+1)*m)).card ∧
      ∀ c d, Fits (b^s*m) c d (b^i*m) →
        h*b*(slice A c d (b^i*m)).card ≤ (h+1)*(slice A u v (b^(i+1)*m)).card := by
  have iden : slice A 0 1 (b^s*m)=A := by
    ext x
    simp only [Erdos142FourierRegularity.slice,mem_filter,Nat.mul_one,Nat.zero_add]
    exact ⟨And.right,fun ha=>⟨inside ha,ha⟩⟩
  have pos : 0<b^s*m := by positivity
  have fit : Fits (b^s*m) 0 1 (b^s*m) := ⟨by decide,by omega⟩
  have bd : (h*b)^s*r k m < (h+1)^s*(slice A 0 1 (b^s*m)).card := by rwa [iden]
  simpa only [iden] using finite ac s 0 1 fit bd

end Erdos142DenseProgression
