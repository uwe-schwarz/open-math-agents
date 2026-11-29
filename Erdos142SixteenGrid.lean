import Erdos142FlexGrid

/-! A folded circle mask found by finite search for sixteen-term progressions. -/

namespace Erdos142FlexGrid

def sixteenCells : List ℕ :=
  [1,2,3,4,5,6,8,9,10,14,16,17,18,19,20,22,23,24,25,28,29,30,31,32,33,34,36,37,38]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sixteen : Certificate 16 6 7 sixteenCells.toFinset :=
  of_check (by decide) (by decide +kernel)

end Erdos142FlexGrid
