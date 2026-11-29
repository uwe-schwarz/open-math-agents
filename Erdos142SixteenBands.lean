import Erdos142BandPaths

/-! A six-band circle mask of measure 503/700 for sixteen-term progressions. -/

namespace Erdos142SixteenBands
open Erdos142LiftGrid

def runs : List Run :=
  [⟨0,88,5⟩,⟨110,210,4⟩,⟨245,315,3⟩,⟨329,420,2⟩,⟨490,525,1⟩,⟨560,679,0⟩]

def cells : Finset ℕ := (Finset.range 700).filter (fun i => ∃ r∈runs, r.lo ≤ i ∧ i < r.hi)

def correction (i : ℕ) : ℕ :=
  if i<88 then 5 else if i<210 then 4 else if i<315 then 3 else if i<420 then 2
  else if i<525 then 1 else 0

theorem subset_cells : cells⊆Finset.range 700 := Finset.filter_subset .. 

theorem card_cells : cells.card=503 := by decide +kernel

theorem tag_bound (i : ℕ) : correction i ≤ 5 := by unfold correction; split_ifs <;> decide

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem first_0_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_0_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_0_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_0_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_0_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_0_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_0_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_0_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_0_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_0_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_0_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_0_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨0,88,5⟩ ⟨560,679,0⟩ 1=true := by decide +kernel
private theorem first_1_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_1_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_1_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_1_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_1_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_1_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_1_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_1_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_1_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_1_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_1_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_1_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨110,210,4⟩ ⟨560,679,0⟩ 1=true := by decide +kernel
private theorem first_2_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_2_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_2_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_2_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_2_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_2_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_2_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_2_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_2_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_2_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_2_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_2_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨245,315,3⟩ ⟨560,679,0⟩ 1=true := by decide +kernel
private theorem first_3_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_3_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_3_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_3_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_3_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_3_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_3_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_3_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_3_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_3_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_3_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_3_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨329,420,2⟩ ⟨560,679,0⟩ 1=true := by decide +kernel
private theorem first_4_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_4_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_4_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_4_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_4_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_4_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_4_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_4_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_4_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_4_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_4_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_4_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨490,525,1⟩ ⟨560,679,0⟩ 1=true := by decide +kernel
private theorem first_5_0_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨0,88,5⟩ 0=true := by decide +kernel
private theorem first_5_0_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨0,88,5⟩ 1=true := by decide +kernel
private theorem first_5_1_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨110,210,4⟩ 0=true := by decide +kernel
private theorem first_5_1_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨110,210,4⟩ 1=true := by decide +kernel
private theorem first_5_2_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨245,315,3⟩ 0=true := by decide +kernel
private theorem first_5_2_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨245,315,3⟩ 1=true := by decide +kernel
private theorem first_5_3_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨329,420,2⟩ 0=true := by decide +kernel
private theorem first_5_3_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨329,420,2⟩ 1=true := by decide +kernel
private theorem first_5_4_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨490,525,1⟩ 0=true := by decide +kernel
private theorem first_5_4_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨490,525,1⟩ 1=true := by decide +kernel
private theorem first_5_5_0 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨560,679,0⟩ 0=true := by decide +kernel
private theorem first_5_5_1 : Erdos142BandPaths.branch 14 700 6 runs ⟨560,679,0⟩ ⟨560,679,0⟩ 1=true := by decide +kernel

theorem certified : Certificate 16 700 6 cells correction := by
  apply Erdos142BandPaths.of_check (runs:=runs) (fun _ h => (Finset.mem_filter.mp h).2) (by decide)
  apply Erdos142BandPaths.check_of_branches (n:=14) (by decide)
  intro a ha b hb w hw
  simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl
  · exact first_0_0_0
  · exact first_0_0_1
  · exact first_0_1_0
  · exact first_0_1_1
  · exact first_0_2_0
  · exact first_0_2_1
  · exact first_0_3_0
  · exact first_0_3_1
  · exact first_0_4_0
  · exact first_0_4_1
  · exact first_0_5_0
  · exact first_0_5_1
  · exact first_1_0_0
  · exact first_1_0_1
  · exact first_1_1_0
  · exact first_1_1_1
  · exact first_1_2_0
  · exact first_1_2_1
  · exact first_1_3_0
  · exact first_1_3_1
  · exact first_1_4_0
  · exact first_1_4_1
  · exact first_1_5_0
  · exact first_1_5_1
  · exact first_2_0_0
  · exact first_2_0_1
  · exact first_2_1_0
  · exact first_2_1_1
  · exact first_2_2_0
  · exact first_2_2_1
  · exact first_2_3_0
  · exact first_2_3_1
  · exact first_2_4_0
  · exact first_2_4_1
  · exact first_2_5_0
  · exact first_2_5_1
  · exact first_3_0_0
  · exact first_3_0_1
  · exact first_3_1_0
  · exact first_3_1_1
  · exact first_3_2_0
  · exact first_3_2_1
  · exact first_3_3_0
  · exact first_3_3_1
  · exact first_3_4_0
  · exact first_3_4_1
  · exact first_3_5_0
  · exact first_3_5_1
  · exact first_4_0_0
  · exact first_4_0_1
  · exact first_4_1_0
  · exact first_4_1_1
  · exact first_4_2_0
  · exact first_4_2_1
  · exact first_4_3_0
  · exact first_4_3_1
  · exact first_4_4_0
  · exact first_4_4_1
  · exact first_4_5_0
  · exact first_4_5_1
  · exact first_5_0_0
  · exact first_5_0_1
  · exact first_5_1_0
  · exact first_5_1_1
  · exact first_5_2_0
  · exact first_5_2_1
  · exact first_5_3_0
  · exact first_5_3_1
  · exact first_5_4_0
  · exact first_5_4_1
  · exact first_5_5_0
  · exact first_5_5_1

end Erdos142SixteenBands
