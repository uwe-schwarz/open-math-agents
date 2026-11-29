import Erdos142LiftGrid

/-! A union of six bands admitting a bounded integral lift for sixteen-term progressions. -/

namespace Erdos142SixteenLift
open Erdos142LiftGrid

def runs : List Run := [⟨0,4,5⟩,⟨6,11,4⟩,⟨13,18,3⟩,⟨19,23,2⟩,⟨28,30,1⟩,⟨31,39,0⟩]

def cells : Finset ℕ := [0,1,2,3,6,7,8,9,10,13,14,15,16,17,19,20,21,22,28,29,31,32,33,34,35,36,37,38].toFinset

def correction (i : ℕ) : ℕ :=
  if i<4 then 5 else if i<11 then 4 else if i<18 then 3 else if i<23 then 2
  else if i<30 then 1 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem certified : Certificate 16 40 6 cells correction :=
  of_check (rs:=runs) (by decide) (by decide) (by decide +kernel)

end Erdos142SixteenLift
