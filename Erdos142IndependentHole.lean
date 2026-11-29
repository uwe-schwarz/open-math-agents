import Mathlib

/-! A site reserved for an independent insertion excludes a doubled
pair on either side, including in layouts with arbitrarily many components. -/
namespace Erdos142IndependentHole
open Finset
open scoped Classical

/-- Number of odd roots plus the same count after division by four.
This is exactly the number of positive integers at most n of even
two-adic valuation. -/
def capacity (n : ℕ) : ℕ :=
  if n=0 then 0 else (n+1)/2+capacity (n/4)
termination_by n
decreasing_by omega

private theorem halve_odd {n : ℕ} (not_four : n%4≠0) :
    (if n%2=1 then n else n/2)%2=1 := by split_ifs <;> omega

/-- An arbitrary set of positive distances with no pair x, 2x has at most
one site per odd-root pair at each power of four. -/
theorem ray (S : Finset ℕ) (n : ℕ) (lo : ∀x∈S,0<x) (hi : ∀x∈S,x≤n)
    (avoid : ∀x∈S,2*x∉S) : S.card≤capacity n := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases nz : n=0
    · have e : S=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx=>by
        have := lo x hx; have := hi x hx; omega)
      simp [e,nz,capacity]
    have small : n/4<n := by omega
    let U := S.filter (fun x=>x%4≠0)
    let V := S.filter (fun x=>x%4=0)
    let root (x : ℕ) := if x%2=1 then x else x/2
    let index (x : ℕ) := root x/2
    have roots (x : ℕ) (hx : x∈U) : root x%2=1 ∧ root x≤n := by
      obtain ⟨inS,mod4⟩ := mem_filter.mp hx
      have upper := hi x inS
      exact ⟨halve_odd mod4,by dsimp [root]; split_ifs <;> omega⟩
    have rib : U.image index⊆range ((n+1)/2) := by
      intro i h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨odd,upper⟩ := roots x hx
      exact mem_range.mpr (by dsimp [index]; omega)
    have rinj : Set.InjOn index U := by
      intro x hx y hy eq
      obtain ⟨oddx,_⟩ := roots x hx
      obtain ⟨oddy,_⟩ := roots y hy
      have rxy : root x=root y := by dsimp only [index] at eq; omega
      obtain ⟨xs,x4⟩ := mem_filter.mp hx
      obtain ⟨ys,y4⟩ := mem_filter.mp hy
      have ex := avoid x xs
      have ey := avoid y ys
      dsimp only [root] at rxy
      split_ifs at rxy with a b b
      · exact rxy
      · by_contra; exact ex ((show 2*x=y by omega) ▸ ys)
      · by_contra; exact ey ((show 2*y=x by omega) ▸ xs)
      · omega
    have ub := card_le_card rib
    rw [card_image_of_injOn rinj,card_range] at ub
    let T := V.image (fun x=>x/4)
    have val (x) (hx : x∈T) : 0<x ∧ x≤n/4 ∧ 4*x∈S := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨hit,h4⟩ := mem_filter.mp ha
      have := lo _ hit
      have := hi _ hit
      exact ⟨by omega,by omega,by rwa [show 4*(a/4)=a by omega]⟩
    have tab := ih _ small T (fun x hx=>(val x hx).1) (fun x hx=>(val x hx).2.1) (by
      intro x hx hx2
      exact avoid _ (val x hx).2.2 ((show 2*(4*x)=4*(2*x) by ring) ▸ (val _ hx2).2.2))
    have vInj : Set.InjOn (fun x : ℕ=>x/4) V := by
      intro x hx y hy e
      change x/4=y/4 at e
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      omega
    have Vcard : T.card=V.card := card_image_of_injOn vInj
    rw [Vcard] at tab
    have total : U.card+V.card=S.card := by
      simpa only [U,V,not_not] using card_filter_add_card_filter_not
        (s:=S) (p:=fun x=>x%4≠0)
    rw [capacity]; simp only [nz,ite_false]
    omega

/-- The rounding error is at most one per base-four digit. -/
theorem capacity_bound (j n : ℕ) (small : n<4^j) : 3*capacity n≤2*n+j := by
  induction j generalizing n with
  | zero =>
    have nn : n=0 := by simpa using small
    simp [nn,capacity]
  | succ j ih =>
    by_cases nz : n=0
    · simp [nz,capacity]
    · have lo : n/4<4^j := by rw [pow_succ] at small; omega
      have prev := ih _ lo
      rw [capacity]; simp only [nz,ite_false]
      omega

/-- If c is a completely independent new site, the other allowed sites
occupy at most two thirds of the interval, up to logarithmic endpoint error.
Only the progressions with c as an endpoint are needed. -/
theorem hole {L c j : ℕ} (hc : c<L) (small : L<4^j) (W : Finset ℕ) (inside : W⊆range L)
    (clear : ∀x∈W,∀y∈W,x+c≠2*y) : 3*W.card≤2*(L-1)+2*j := by
  let A := W.filter (fun x=>x<c)
  let B := W.filter (fun x=>c≤x)
  have split : A.card+B.card=W.card := by
    simpa only [A,B,not_lt] using card_filter_add_card_filter_not (s:=W) (p:=fun x=>x<c)
  have off : c∉W := fun h=>clear c h c h (by omega)
  let S := A.image (fun x=>c-x)
  let T := B.image (fun x=>x-c)
  have lc (x) (hx : x∈S) : 0<x ∧ x≤c ∧ c-x∈W := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,ac⟩ := mem_filter.mp ha
    exact ⟨by omega,by omega,by simpa only [Nat.sub_sub_self ac.le] using ha⟩
  have rc (x) (hx : x∈T) : 0<x ∧ x≤L-1-c ∧ c+x∈W := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,ac⟩ := mem_filter.mp ha
    have := mem_range.mp (inside ha)
    have ne : a≠c := fun e=>off (e ▸ ha)
    exact ⟨by omega,by omega,by simpa only [Nat.add_sub_of_le ac] using ha⟩
  have left := ray S c (fun x hx=>(lc x hx).1) (fun x hx=>(lc x hx).2.1) (by
    intro x hx hd
    have onex := lc x hx
    have twox := lc (2*x) hd
    exact clear _ twox.2.2 _ onex.2.2 (by omega))
  have right := ray T (L-1-c) (fun x hx=>(rc x hx).1) (fun x hx=>(rc x hx).2.1) (by
    intro x hx hd
    exact clear _ (rc (2*x) hd).2.2 _ (rc x hx).2.2 (by omega))
  have sEq : S.card=A.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    change c-x=c-y at e
    have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
  have tEq : T.card=B.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    change x-c=y-c at e
    have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
  have leftError := capacity_bound j c (by omega)
  have rightError := capacity_bound j (L-1-c) (by omega)
  omega

end Erdos142IndependentHole
