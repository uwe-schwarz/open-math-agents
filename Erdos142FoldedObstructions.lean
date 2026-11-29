import Erdos142OddWalks
import Erdos142ExteriorPeriod
import Erdos142BohrUpper

/-! Midpoint obstructions forced inside projections of a genuine interval cap
when its cardinality fails to double. -/
namespace Erdos142General.FoldedObstructions

open Finset ParityLift

/-- A cyclic cap can repeat twice before its period becomes the step of an
ordinary three-term progression. -/
private theorem half_bound {d : ℕ} [NeZero d] (cop : Nat.Coprime 2 d) (U : Finset (ZMod d))
    (bip : (midpointGraph U).IsBipartite) : (U.card:ℝ)≤(r 3 (4*d):ℝ)/2 := by
  let e := ZMod.chineseRemainder cop
  obtain ⟨c,hc⟩ := (bipartite_iff cop U).mp bip
  have hd := NeZero.pos d
  have f := (free_lift_iff e (by decide : 2≤3) U c).mpr hc
  have per := boundedFree f (by omega : 2*d-1<2*d)
  have count := Erdos142ExteriorPeriod.crop (by decide : 2≤3) (by omega : 0<2*d) _ per
    (by omega : 4*d≤(3-1)*(2*d))
  rw [card_lift] at count
  have fact : 2*d*(2*U.card)≤2*d*r 3 (4*d) := by convert count using 1; ring
  have bound := Nat.le_of_mul_le_mul_left fact (by omega : 0<2*d)
  exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (Nat.mul_comm .. ▸ bound : U.card*2≤_))

private theorem residues {d x y : ℕ} (hx : x<2*d) (hy : y<2*d)
    (eq : x ≡ y [MOD d]) : x=y ∨ x+d=y ∨ y+d=x := by
  have rep {t : ℕ} (ht : t<2*d) : t=t%d ∨ t=t%d+d := by
    by_cases td : t<d
    · exact Or.inl (Nat.mod_eq_of_lt td).symm
    · have te : t%d=t-d := by
        conv_lhs => lhs; rw [show t=(t-d)+d by omega]
        simp [Nat.mod_eq_of_lt (show t-d<d by omega)]
      exact Or.inr (by omega)
  have rx := rep hx
  have ry := rep hy
  change x%d=y%d at eq
  omega

/-- Initial sites of a colliding pair when folding modulo d. -/
def duplicates (A : Finset ℕ) (d : ℕ) := A.filter (fun x => x+d∈A)

theorem projection_size {n d : ℕ} (A : Finset ℕ) (fit : A⊆range n) (width : n≤2*d) :
    A.card≤(A.image (fun a : ℕ => (a:ZMod d))).card+(duplicates A d).card := by
  classical
  let U := A.filter (fun x => x+d∉A)
  have inj : Set.InjOn (fun a : ℕ => (a:ZMod d)) (U : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨xa,xn⟩ := mem_filter.mp hx
    obtain ⟨ya,yn⟩ := mem_filter.mp hy
    have lx := mem_range.mp (fit xa)
    have ly := mem_range.mp (fit ya)
    rcases residues (by omega : x<2*d) (by omega : y<2*d)
      ((ZMod.natCast_eq_natCast_iff ..).mp eq) with same|same|same
    · exact same
    · exact (xn (same ▸ ya)).elim
    · exact (yn (same ▸ xa)).elim
  have sub : U⊆A := filter_subset .. 
  have cardle := card_le_card (image_subset_image (f:=fun a : ℕ => (a:ZMod d)) sub)
  rw [card_image_of_injOn inj] at cardle
  have both := card_filter_add_card_filter_not (s:=A) (fun x => x+d∈A)
  change (duplicates A d).card+U.card=A.card at both
  omega

/-- Across a run of odd moduli, every original site collides at most as often
as the extremum on an interval of the run length. -/
theorem sum_duplicates {k : ℕ} (b H : ℕ) (A : Finset ℕ) (af : APFree k A) :
    (∑ j∈range H, (duplicates A (b+2*j)).card)≤A.card*r k H := by
  classical
  have each (x : ℕ) : ((range H).filter (fun j => x+(b+2*j)∈A)).card≤r k H := by
    apply le_r (filter_subset ..)
    intro a d terms
    have hd := af (x+b+2*a) (2*d) (by
      intro j hj
      convert (mem_filter.mp (terms j hj)).2 using 1; ring)
    omega
  calc
    _ = ∑ x∈A, ((range H).filter (fun j => x+(b+2*j)∈A)).card := by
      simp only [duplicates,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _∈A, r k H := sum_le_sum (fun x _ => each x)
    _ = _ := by simp

/-- The obstruction family uses only residues actually occupied in the
original interval. The loss term counts exactly the possible double fibers. -/
theorem at_modulus {n d R : ℕ} [NeZero d] (cop : Nat.Coprime 2 d)
    (A : Finset ℕ) (fit : A⊆range n) (width : n≤2*d) {q : ℝ} (hq : 1≤q)
    (room : (A.card:ℝ)<q^R) :
    ∃ F, WitnessFamily (A.image (fun x : ℕ => (x:ZMod d))) R F ∧
      (A.card:ℝ)≤(duplicates A d).card+q*((r 3 (4*d):ℝ)/2)+(4*R+3)*F.card := by
  let B := A.image (fun x : ℕ => (x:ZMod d))
  have small : (B.card:ℝ)<q^R := lt_of_le_of_lt (by exact_mod_cast card_image_le) room
  obtain ⟨F,hF,count⟩ := packing_bound (half_bound cop) hq B small
  refine ⟨F,hF,?_⟩
  have ps : (A.card:ℝ)≤B.card+(duplicates A d).card := by exact_mod_cast projection_size A fit width
  linarith

/-- Summed over a whole interval of moduli, an ordinary doubling deficit
forces disjoint short odd walks within the actual source projections. -/
theorem across_moduli {n b R : ℕ} (odd : Odd b) (H : ℕ) (A : Finset ℕ)
    (fit : A⊆range n) (free : APFree 3 A) (width : n≤2*b) {q : ℝ} (hq : 1≤q)
    (room : (A.card:ℝ)<q^R) :
    ∃ F : (j : ℕ) → Finset (Finset (ZMod (b+2*j))),
      (∀ j∈range H, WitnessFamily (A.image (fun x : ℕ => (x:ZMod (b+2*j)))) R (F j)) ∧
      (H:ℝ)*A.card≤A.card*r 3 H+(H:ℝ)*q*((r 3 (4*b+8*H):ℝ)/2)+
        (4*R+3)*∑ j∈range H, ((F j).card:ℝ) := by
  classical
  have per (j : ℕ) := by
    have od : Odd (b+2*j) := odd.add_even (even_two_mul j)
    have p : 0<b+2*j := by obtain ⟨a,ha⟩ := od; omega
    let _ : NeZero (b+2*j) := ⟨p.ne'⟩
    exact at_modulus (R:=R) (Nat.coprime_two_left.mpr od) A fit (by omega : n≤2*(b+2*j)) hq room
  choose F fam nums using per
  refine ⟨F,fun j _ => fam j,?_⟩
  have pt (j : ℕ) (hj : j∈range H) :
      (A.card:ℝ)≤(duplicates A (b+2*j)).card+q*((r 3 (4*b+8*H):ℝ)/2)+(4*R+3)*(F j).card := by
    have jl := mem_range.mp hj
    have inc : (r 3 (4*(b+2*j)):ℝ)≤r 3 (4*b+8*H) := by
      exact_mod_cast r_mono 3 (by omega : 4*(b+2*j)≤4*b+8*H)
    have nn : 0≤q := by linarith
    nlinarith only [nums j,mul_le_mul_of_nonneg_left inc nn]
  have summed := sum_le_sum (s:=range H) pt
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at summed
  have dup : (∑ j∈range H, ((duplicates A (b+2*j)).card:ℝ))≤(A.card:ℝ)*r 3 H := by
    exact_mod_cast sum_duplicates b H A free
  linarith

/-- With any choice of representatives from the interval cap, each odd walk
forces a nonzero integer defect of absolute value 2d in its own support. -/
theorem wrap_in_support {n d : ℕ} (cop : Nat.Coprime 2 d) (A : Finset ℕ)
    (fit : A⊆range n) (free : APFree 3 A) (width : n≤2*d) (U : Finset (ZMod d))
    (repr : ZMod d → ℕ) (inA : ∀ u∈U, repr u∈A) (lifted : ∀ u∈U, (repr u:ZMod d)=u)
    {w : ZMod d} (walk : (midpointGraph U).Walk w w) (odd : Odd walk.length) :
    ∃ x∈U, ∃ y∈U, ∃ z∈U, x≠z ∧ x+z=y+y ∧
      (repr x+repr z=2*repr y+2*d ∨ 2*repr y=repr x+repr z+2*d) := by
  classical
  by_contra none
  have bip : (midpointGraph U).IsBipartite := by
    let c (x : ZMod d) : Fin 2 := ⟨repr x%2,Nat.mod_lt _ (by decide)⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro x z ⟨hx,hz,ne,y,hy,mid⟩ eq
    have par : repr x%2=repr z%2 := congrArg Fin.val eq
    have dmod : repr x+repr z ≡ 2*repr y [MOD d] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa [lifted _ hx,lifted _ hy,lifted _ hz,two_mul] using mid
    have pmod : repr x+repr z ≡ 2*repr y [MOD 2] := by
      change (repr x+repr z)%2=(2*repr y)%2
      omega
    have eqmod := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨pmod,dmod⟩
    have sz (u) (hu : u∈U) : repr u<n := mem_range.mp (fit (inA u hu))
    have bx := sz x hx
    have by' := sz y hy
    have bz := sz z hz
    rcases residues (by omega : repr x+repr z<2*(2*d)) (by omega : 2*repr y<2*(2*d))
        eqmod with exactEq|pos|neg
    · have eqxy := (Erdos142BohrUpper.apFree_three_iff A).mp free (inA x hx) (inA y hy) (inA z hz)
        (by omega)
      have eqxz : repr x=repr z := by omega
      exact ne ((lifted x hx).symm.trans ((congrArg (fun j : ℕ => (j:ZMod d)) eqxz).trans (lifted z hz)))
    · exact none ⟨x,hx,y,hy,z,hz,ne,mid,Or.inr pos.symm⟩
    · exact none ⟨x,hx,y,hy,z,hz,ne,mid,Or.inl neg.symm⟩
  exact (Nat.not_even_iff_odd.mpr odd)
    (SimpleGraph.isBipartite_iff_forall_walk_even_length.mp bip w walk)

end Erdos142General.FoldedObstructions
