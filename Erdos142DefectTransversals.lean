import Erdos142SumsetModel

/-! A single integer chart detects vertex-disjoint triples at nonzero
midpoint defects in every dilate of a short interval in a prime field. -/
noncomputable section
namespace Erdos142DefectTransversals
open Finset Erdos142General Erdos142SumsetModel
open scoped Classical

def window (p t : ℕ) [NeZero p] (u : ZMod p) := univ.filter (fun d : ZMod p=>d≠0 ∧ u*d∈short p t)

def defect {p : ℕ} (x y z : ℕ) : ZMod p := ((x+z:ℕ):ZMod p)-((2*y:ℕ):ZMod p)

def Covers {p : ℕ} (A : Finset ℕ) (marks : ZMod p→Finset ℕ) : Prop :=
  ∀ x∈A, ∀ y∈A, ∀ z∈A, x+z≠2*y →
    x∈marks (defect x y z) ∨ y∈marks (defect x y z) ∨ z∈marks (defect x y z)

/-- For a specified multiplier, deleting transversals only at resonant
nonzero defects gives a cap in an interval of length ceil(p/t). -/
theorem chart {k N p t H : ℕ} [NeZero p] (hk : 3≤k) (hp : 2*N≤p)
    (ht : 0<t) (len : p≤H*t) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A)
    (marks : ZMod p→Finset ℕ) (protect : Covers A marks) (u : ZMod p) :
    A.card ≤ r k H + ∑ d∈window p t u,(marks d).card := by
  let bad := (window p t u).biUnion marks
  let B := A \ bad
  let g (x : ℕ) := (u*x).val/t
  have sub : B⊆A := sdiff_subset
  have reflect (x) (hx : x∈B) (y) (hy : y∈B) (z) (hz : z∈B) (e : g x+g z=2*g y) :
      x+z=2*y := by
    by_contra ne
    have low (v) (hv : v∈B) : v<N := mem_range.mp (fit (sub hv))
    have nz : defect (p:=p) x y z≠0 := by
      intro h
      obtain eq := congrArg ZMod.val (sub_eq_zero.mp h)
      apply ne
      have a := low x hx
      have b := low y hy
      have c := low z hz
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x+z<p by omega),
        Nat.mod_eq_of_lt (show 2*y<p by omega)] using eq
    have hit : defect x y z∈window p t u := mem_filter.mpr ⟨mem_univ _,nz,rounded ht u e⟩
    have clear (v) (hv : v∈B) : v∉marks (defect (p:=p) x y z) :=
      fun h=>(mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨_,hit,h⟩)
    rcases protect x (sub hx) y (sub hy) z (sub hz) ne with h|h|h
    · exact clear _ hx h
    · exact clear _ hy h
    · exact clear _ hz h
  have inj : Set.InjOn g ↑B := by
    intro x hx y hy eq
    have h := reflect _ hx _ hy _ hy (by rw [eq]; omega)
    omega
  have hf : APFree k B := fun a d hits=>cap a d (fun j hj=>sub (hits j hj))
  have inside : B.image g⊆range H := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr ((u*x).val_lt.trans_le len))
  have b := le_r inside (free_image hk hf reflect)
  rw [card_image_of_injOn inj] at b
  have lost := card_le_card_sdiff_add_card (s:=A) (t:=bad)
  exact lost.trans (Nat.add_le_add b card_biUnion_le)

theorem window_card {p : ℕ} [Fact p.Prime] (t : ℕ) {u : ZMod p} (hu : u≠0) :
    (window p t u).card≤4*t+2 := by
  apply le_trans _ (short_card p t)
  apply card_le_card_of_injOn (fun d=>u*d)
  · exact fun d hd=>(mem_filter.mp hd).2.2
  · exact fun _ _ _ _ eq=>mul_left_cancel₀ hu eq

/-- Every nonzero field multiplier puts a large transversal in its short
window whenever a chart of the specified length holds too few sites. -/
theorem large_cover {k N p t H m : ℕ} [Fact p.Prime] (hk : 3≤k) (hp : 2*N≤p)
    (ht : 0<t) (len : p≤H*t) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A)
    (marks : ZMod p→Finset ℕ) (protect : Covers A marks)
    (gap : r k H+(4*t+2)*m<A.card) (u : ZMod p) (hu : u≠0) :
    ∃ d∈window p t u, m<(marks d).card := by
  by_contra! small
  have sum : (∑ d∈window p t u,(marks d).card)≤(4*t+2)*m := calc
    _ ≤ ∑ _d∈window p t u,m := sum_le_sum small
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (window_card t hu)
  exact (Nat.not_le_of_lt gap) ((chart hk hp ht len A fit cap marks protect u).trans
    (Nat.add_le_add_left sum _))

/-- Counting incidences as the multiplier varies gives a lower bound on
the sum of the transversal sizes over the nonzero defects. -/
theorem averaged {k N p t H : ℕ} [Fact p.Prime] (hk : 3≤k) (hp : 2*N≤p)
    (ht : 0<t) (len : p≤H*t) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A)
    (marks : ZMod p→Finset ℕ) (protect : Covers A marks) :
    p*A.card≤p*r k H+(4*t+2)*∑ d∈(univ:Finset (ZMod p)).erase 0,(marks d).card := by
  let S := (univ:Finset (ZMod p)).erase 0
  have ct {d : ZMod p} (hd : d≠0) :
      (∑ u : ZMod p, if u*d∈short p t then (marks d).card else 0)
        = (short p t).card*(marks d).card := by
    rw [←Equiv.sum_comp (Equiv.mulRight₀ d hd).symm]
    simp [Equiv.mulRight₀,hd]
  have row (u : ZMod p) : (∑ d∈window p t u,(marks d).card) =
      ∑ d∈S,if u*d∈short p t then (marks d).card else 0 := by
    have eq : window p t u=S.filter (fun d=>u*d∈short p t) := by ext d; simp [window,S]
    rw [eq,sum_filter]
  have total := sum_le_sum (s:=(univ:Finset (ZMod p))) (fun u _=>chart hk hp ht len A fit cap marks protect u)
  simp only [row,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id] at total
  rw [sum_comm] at total
  apply total.trans
  apply Nat.add_le_add_left
  calc
    _ = ∑ d∈S,(short p t).card*(marks d).card :=
      sum_congr rfl (fun d hd=>ct (mem_erase.mp hd).1)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (short_card p t)

end Erdos142DefectTransversals
