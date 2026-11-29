import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Tactic

/-! # The cost of visits excluded from optimal periodic words

On a finite history graph use integer edge deficits from a rational
maximum density. Every closed walk has nonnegative total deficit. If no
zero-deficit closed walk uses a marked edge, then the number of marked
edges on any periodic trajectory is at most the number of states times
its total deficit. This applies to an arbitrary class of windows that can
be recognized from a single transition.
-/

namespace Erdos142WindowToll
open Quiver

variable {X : Type*} [Quiver X]

/-- An additive integer statistic of a path. -/
def total (cost : ∀{x y : X}, (x ⟶ y)→ℤ) {x : X} : ∀{y : X}, Path x y→ℤ
  | _, .nil => 0
  | _, .cons p e => total cost p + cost e

theorem total_comp (cost : ∀{x y : X}, (x ⟶ y)→ℤ)
    {x y z : X} (p : Path x y) (q : Path y z) :
    total cost (p.comp q)=total cost p+total cost q := by
  induction q with
  | nil => simp [total]
  | cons q e ih => simp only [Path.comp_cons,total,ih,add_assoc]

private def node {x y : X} (p : Path x y) (n : ℕ) : X := p.vertices[n]?.getD x

private theorem junction {x y z : X} (p : Path x y) (q : Path y z) :
    node (p.comp q) p.length=y := by
  unfold node
  have h : p.length<(p.comp q).vertices.length := by simp
  rw [List.getElem?_eq_getElem h]
  exact p.vertices_comp_get_length_eq q

/-- Removing a nonempty proper closed subwalk from a long periodic trajectory
leaves a second shorter closed walk. The three pieces retain their endpoints. -/
private theorem split [Fintype X] {x : X} (p : Path x x) (long : Fintype.card X<p.length) :
    ∃ (y : X) (u : Path x y) (v : Path y y) (w : Path y x),
      p=u.comp (v.comp w) ∧ 0<v.length ∧ v.length<p.length := by
  classical
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin p.length => node p i.val) (by simpa using long)
  have choices : ∃i j : ℕ, i<j ∧ j<p.length ∧ node p i=node p j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,j.isLt,eq⟩
    · exact ⟨j,i,gt,i.isLt,eq.symm⟩
  obtain ⟨i,j,ij,jp,matchAt⟩ := choices
  obtain ⟨y,u,rest,splitU,ui⟩ := p.exists_eq_comp_of_le_length (ij.trans jp).le
  have length := congrArg Path.length splitU
  rw [Path.length_comp] at length
  obtain ⟨z,v,w,splitV,vl⟩ := rest.exists_eq_comp_of_le_length (n:=j-i) (by omega)
  have atI : node p i=y := by rw [splitU,←ui,junction]
  have atJ : node p j=z := by
    rw [splitU,splitV,←Path.comp_assoc,
      show j=(u.comp v).length by rw [Path.length_comp]; omega,junction]
  have same : y=z := atI.symm.trans (matchAt.trans atJ)
  cases same
  exact ⟨y,u,v,w,by rw [splitU,splitV],by omega,by omega⟩

private theorem upper_length (mark : ∀{x y : X}, (x ⟶ y)→ℤ)
    (unit : ∀{x y : X} (e : x ⟶ y), mark e≤1) {x y : X} (p : Path x y) :
    total mark p≤p.length := by
  induction p with
  | nil => simp [total]
  | cons p e ih =>
    simp only [total,Path.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,unit e]

/-- Every occurrence of a marked transition can be charged against the
integer deficit of the periodic word. The hypotheses need be checked only
on closed walks of length at most the number of states. -/
theorem toll [Fintype X] (cost mark : ∀{x y : X}, (x ⟶ y)→ℤ)
    (unit : ∀{x y : X} (e : x ⟶ y), mark e≤1)
    (nonnegative : ∀{x : X} (p : Path x x), p.length≤Fintype.card X → 0≤total cost p)
    (optimal : ∀{x : X} (p : Path x x), p.length≤Fintype.card X →
      total cost p=0 → total mark p≤0) {x : X} (p : Path x x) :
    total mark p≤(Fintype.card X:ℤ)*total cost p := by
  generalize nEq : p.length=n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases short : n≤Fintype.card X
    · have size := nEq.trans_le short
      have zero := nonnegative p size
      by_cases tight : total cost p=0
      · simpa only [tight,mul_zero] using optimal p size tight
      · have one : 1≤total cost p := by omega
        have larger := mul_le_mul_of_nonneg_left one (Int.natCast_nonneg (Fintype.card X))
        have len : (p.length:ℤ)≤Fintype.card X := by exact_mod_cast size
        exact (upper_length mark unit p).trans (len.trans (by simpa using larger))
    · obtain ⟨y,u,v,w,parts,positive,proper⟩ := split p (by omega)
      have lens := congrArg Path.length parts
      simp only [Path.length_comp] at lens
      have vbound := ih v.length (by omega) v rfl
      have rest := ih (u.comp w).length (by rw [Path.length_comp]; omega) (u.comp w) rfl
      simp only [total_comp] at rest
      rw [parts]
      simp only [total_comp,mul_add]
      linarith only [vbound,rest]

/-- Either an optimal short closed walk uses the specified event, or all
periodic trajectories pay the stated deficit bound. -/
theorem dichotomy [Fintype X] (cost mark : ∀{x y : X}, (x ⟶ y)→ℤ)
    (unit : ∀{x y : X} (e : x ⟶ y), mark e≤1)
    (nonnegative : ∀{x : X} (p : Path x x), p.length≤Fintype.card X → 0≤total cost p) :
    (∃ (x : X) (p : Path x x), p.length≤Fintype.card X ∧ total cost p=0 ∧ 0<total mark p) ∨
    (∀{x : X} (p : Path x x), total mark p≤(Fintype.card X:ℤ)*total cost p) := by
  classical
  by_cases yes : ∃ (x : X) (p : Path x x), p.length≤Fintype.card X ∧ total cost p=0 ∧ 0<total mark p
  · exact Or.inl yes
  · exact Or.inr (toll cost mark unit nonnegative
      (fun {x} p short eq => le_of_not_gt (fun hit => yes ⟨x,p,short,eq,hit⟩)))

end Erdos142WindowToll
