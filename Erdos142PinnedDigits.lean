import Erdos142CantorPruning

/-! The cyclic column pattern and the ordinary endpoint representation used
to prescribe a sparse collection of compulsory sites. -/
namespace Erdos142PinnedDigits
open Finset Erdos142CantorPruning

def guards : Finset (ZMod 28) := {0, 17, 19, 20, 25, 26}

def freeTags : Finset (ZMod 28) := {1, 16}

theorem guard_cover :
    ((guards ×ˢ guards).image (fun p => 2 * p.1 - p.2)) = univ \ freeTags := by decide

theorem cap_tags : ∀ a ∈ guards ∪ freeTags, ∀ b ∈ guards ∪ freeTags,
    2*a-b ∈ guards ∪ freeTags → a = b := by decide

def guards37 : Finset (ZMod 37) := {4, 5, 8, 9, 15, 18, 34}

def free37 : Finset (ZMod 37) := {17, 20, 24}

theorem guard_cover37 :
    ((guards37 ×ˢ guards37).image (fun p => 2*p.1-p.2)) = univ \ free37 := by decide

theorem cap_tags37 : ∀ a ∈ guards37 ∪ free37, ∀ b ∈ guards37 ∪ free37,
    2*a-b ∈ guards37 ∪ free37 → a=b := by decide

/-- The binary ternary cube supplies both sites of an endpoint completion
below the target itself, so the same construction works in every prefix. -/
theorem endpoint (j : ℕ) : ∀ y < 3^j, ∃ b ∈ cube j, ∃ c ∈ cube j,
    b ≤ y ∧ c ≤ y ∧ 2*b = y+c := by
  induction j with
  | zero =>
    intro y hy
    have ey : y=0 := by simpa using hy
    exact ⟨0,by decide,0,by decide,by omega,by omega,by omega⟩
  | succ j ih =>
    intro y hy
    rw [pow_succ] at hy
    have lo {x : ℕ} (mem : x ∈ cube j) : x ∈ cube (j+1) := mem_union_left _ mem
    have hi {x : ℕ} (mem : x ∈ cube j) : 3^j+x ∈ cube (j+1) :=
      mem_union_right _ (mem_image_of_mem _ mem)
    by_cases one : y < 3^j
    · obtain ⟨b,hb,c,hc,bb,cc,eq⟩ := ih y one
      exact ⟨b,lo hb,c,lo hc,bb,cc,eq⟩
    by_cases two : y < 2*3^j
    · obtain ⟨b,hb,c,hc,bb,cc,eq⟩ := ih (y-3^j) (by omega)
      exact ⟨3^j+b,hi hb,3^j+c,hi hc,by omega,by omega,by omega⟩
    · obtain ⟨b,hb,c,hc,bb,cc,eq⟩ := ih (y-2*3^j) (by omega)
      exact ⟨3^j+b,hi hb,c,lo hc,by omega,by omega,by omega⟩

theorem endpoint_prefix {L j : ℕ} (length : L ≤ 3^j) {y : ℕ} (hy : y < L) :
    ∃ b ∈ (cube j).filter (· < L), ∃ c ∈ (cube j).filter (· < L), 2*b = y+c := by
  obtain ⟨b,hb,c,hc,bb,cc,eq⟩ := endpoint j y (hy.trans_le length)
  exact ⟨b,mem_filter.mpr ⟨hb,bb.trans_lt hy⟩,c,mem_filter.mpr ⟨hc,cc.trans_lt hy⟩,eq⟩

end Erdos142PinnedDigits
