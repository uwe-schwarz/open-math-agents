import Erdos142StrideSpectrum
import Mathlib.Data.ZMod.ValMinAbs

/-! # Escape from approximate lists of arithmetic strides -/
namespace Erdos142StrideMenus
open Finset Erdos142General Erdos142DirectionSupport Erdos142StrideSpectrum
open scoped Classical

variable {p : ℕ} [NeZero p]

private theorem rep (a : ℤ) : Erdos142StrideSpectrum.dist (a:ZMod p)≤a.natAbs := by
  cases a with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,Int.natAbs_natCast,Erdos142StrideSpectrum.dist]
    exact (min_le_left ..).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le ..)
  | negSucc n =>
    simp only [Int.cast_negSucc,Int.natAbs_negSucc]
    change Erdos142StrideSpectrum.dist (-((n+1:ℕ):ZMod p))≤n+1
    rw [Erdos142StrideSpectrum.dist,←ZMod.valMinAbs_natAbs_eq_min,ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left ..).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le ..)

/-- Simultaneously straighten a bounded menu broadened by W sites. The
nonzero readout is a natural multiplier at most q^J. -/
theorem align {J q S W : ℕ} (qs : p≤q*S) (sp : 0<S) (centers : Fin J→ℕ) :
    ∃u : ℕ, 0<u ∧ u≤q^J ∧ ∀d : ℕ, (∃i, ((d:ℤ)-centers i).natAbs≤W) →
      Erdos142StrideSpectrum.dist ((u:ZMod p)*(d:ZMod p))≤S+q^J*W := by
  classical
  let t (a : ℕ) (i : Fin J) := ((a:ZMod p)*(centers i:ZMod p)).val
  let f (a : Fin (q^J+1)) (i : Fin J) : Fin q := ⟨t a.val i/S,
    (Nat.div_lt_iff_lt_mul sp).mpr ((ZMod.val_lt _).trans_le qs)⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have diff : ∃a b : Fin (q^J+1), a.val<b.val ∧ f a=f b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨a,b,lt,eq⟩
    · exact ⟨b,a,gt,eq.symm⟩
  obtain ⟨x,y,xy,same⟩ := diff
  let u := y.val-x.val
  have up : 0<u := by dsimp [u]; omega
  have ub : u≤q^J := by have := y.isLt; dsimp [u]; omega
  refine ⟨u,up,ub,?_⟩
  intro d near
  obtain ⟨i,hi⟩ := near
  have quot : t y.val i/S=t x.val i/S := (congrArg Fin.val (congrFun same i)).symm
  have nearT : ((t y.val i:ℤ)-t x.val i).natAbs≤S := by
    have lo := Nat.mod_add_div (t x.val i) S
    have hi := Nat.mod_add_div (t y.val i) S
    rw [quot] at hi
    have smallx := Nat.mod_lt (t x.val i) sp
    have smally := Nat.mod_lt (t y.val i) sp
    omega
  let z : ℤ := (t y.val i:ℤ)-t x.val i + (u:ℤ)*((d:ℤ)-centers i)
  have zmod : (z:ZMod p)=(u:ZMod p)*(d:ZMod p) := by
    dsimp [z,t]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have eq : (u:ZMod p)=(y.val:ZMod p)-(x.val:ZMod p) := Nat.cast_sub xy.le
    rw [eq]; ring
  rw [←zmod]
  apply (rep z).trans
  have bound := Int.natAbs_add_le ((t y.val i:ℤ)-t x.val i) ((u:ℤ)*((d:ℤ)-centers i))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at bound
  exact bound.trans (Nat.add_le_add nearT (Nat.mul_le_mul ub hi))

/-- No J macroscopic centers capture all but a small fraction of the
progressions, even with an independent error of W sites at each stride. -/
theorem escape [Fact p.Prime] {k N h Q m K J q S W : ℕ}
    (hk : 3≤k) (hm : 0 < m) (hh : 0<h) (hp : h≤p) (room : 2*N≤p*Q)
    (B : Finset ℕ) (fit : B⊆range N) (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q*h)<7*B.card*r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card)
    (qs : p≤q*S) (sp : 0<S) (lp : q^J<p)
    (narrow : 4*K*(k-1)*m*(S+q^J*W)≤h) (centers : Fin J→ℕ) :
    B.card ≤ 2*K*k*((progressions k N B).filter
      (fun w => ∀i, W<((w.2:ℤ)-centers i).natAbs)).card := by
  classical
  obtain ⟨u,upos,ub,squeeze⟩ := align (W:=W) qs sp centers
  have uNe : (u:ZMod p)≠0 := by
    intro eq
    have v := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (ub.trans_lt lp),ZMod.val_zero] at v
    omega
  have inj : Function.Injective (fun x : ZMod p => (u:ZMod p)*x) := fun _ _ e => mul_left_cancel₀ uNe e
  have z := far_steps hk hm hh hp room _ inj B fit budget gap expand narrow
  apply z.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨inside,far⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨inside,fun i => ?_⟩
  by_contra! close
  exact (Nat.not_lt_of_ge (squeeze w.2 ⟨i,close⟩)) far

end Erdos142StrideMenus
