import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! Small cyclic cap with eleven reserved-for-counting tags covering every
nonzero three-site midpoint defect.  The remaining six columns are available
for the six scalar copies of a cyclic extremizer. -/
namespace Erdos142DefectTag
open Finset

def freeTags : Finset ℕ := {1,2,14,19,23,29,40,47,64,73,98}
def reserveTags : Finset ℕ := {28,53,62,68,70,90}
def tags := freeTags ∪ reserveTags
def defect (x y z : ℕ) := (x+z+202-2*y)%101

private def pairCheck (d : ℕ→ℕ→ℕ→ℕ) (T : List ℕ) : Bool :=
  T.all fun x => T.all fun y => T.all fun z => decide (d x y z ≠ 0 ∨ x=y ∧ y=z)

private def cover (d : ℕ→ℕ→ℕ→ℕ) (T : List ℕ) : List ℕ :=
  T.flatMap fun x => T.flatMap fun y => T.filterMap fun z =>
    if x≠y ∧ x≠z ∧ y≠z then some (d x y z) else none

private def F : List ℕ := [1,2,14,19,23,29,40,47,64,73,98]
private def H : List ℕ := [28,53,62,68,70,90]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem check_cap : pairCheck defect (F++H)=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_coverage : (List.range 101).all (fun r => r==0 || (cover defect F).contains r)=true := by
  decide

theorem cap {x y z : ℕ} (hx : x∈tags) (hy : y∈tags) (hz : z∈tags)
    (eq : defect x y z=0) : x=y ∧ y=z := by
  have mem (a : ℕ) : a∈tags ↔ a∈F++H := by
    simp [tags,freeTags,reserveTags,F,H]
    tauto
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_cap x ((mem x).mp hx)) y ((mem y).mp hy)) z ((mem z).mp hz)
  simpa [eq] using h

theorem coverage {r : ℕ} (hr : r<101) (h0 : r≠0) :
    ∃x∈freeTags, ∃y∈freeTags, ∃z∈freeTags, x≠y ∧ x≠z ∧ y≠z ∧ defect x y z=r := by
  have h := List.all_eq_true.mp check_coverage r (List.mem_range.mpr hr)
  have has : r∈cover defect F := by simpa [h0] using h
  simp only [cover,List.mem_flatMap,List.mem_filterMap] at has
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := has
  split_ifs at he with ne
  · have mem (a : ℕ) : a∈F → a∈freeTags := by simp [F,freeTags]
    exact ⟨x,mem _ hx,y,mem _ hy,z,mem _ hz,ne.1,ne.2.1,ne.2.2,Option.some.inj he⟩

namespace Second

def freeTags : Finset ℕ := {7,8,12,34,41,46,50,52,79,94,100}
def reserveTags : Finset ℕ := {1,28,62,68,82,87}
def tags := freeTags ∪ reserveTags
def defect (x y z : ℕ) := (x+z+206-2*y)%103

private def F : List ℕ := [7,8,12,34,41,46,50,52,79,94,100]
private def H : List ℕ := [1,28,62,68,82,87]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem check_cap : pairCheck defect (F++H)=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_coverage : (List.range 103).all (fun r => r==0 || (cover defect F).contains r)=true := by
  decide

theorem cap {x y z : ℕ} (hx : x∈tags) (hy : y∈tags) (hz : z∈tags)
    (eq : defect x y z=0) : x=y ∧ y=z := by
  have mem (a : ℕ) : a∈tags ↔ a∈F++H := by
    simp [tags,freeTags,reserveTags,F,H]
    tauto
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_cap x ((mem x).mp hx)) y ((mem y).mp hy)) z ((mem z).mp hz)
  simpa [eq] using h

theorem coverage {r : ℕ} (hr : r<103) (h0 : r≠0) :
    ∃x∈freeTags, ∃y∈freeTags, ∃z∈freeTags, x≠y ∧ x≠z ∧ y≠z ∧ defect x y z=r := by
  have h := List.all_eq_true.mp check_coverage r (List.mem_range.mpr hr)
  have has : r∈cover defect F := by simpa [h0] using h
  simp only [cover,List.mem_flatMap,List.mem_filterMap] at has
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := has
  split_ifs at he with ne
  · have mem (a : ℕ) : a∈F → a∈freeTags := by simp [F,freeTags]
    exact ⟨x,mem _ hx,y,mem _ hy,z,mem _ hz,ne.1,ne.2.1,ne.2.2,Option.some.inj he⟩

end Second

end Erdos142DefectTag
