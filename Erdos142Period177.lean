import Erdos142PaddingEnvelope

/-! A bounded-step word whose density exceeds 4/13 at cutoff twelve. -/

namespace Erdos142Period177
open Finset Erdos142General Erdos142General.Periodic

private def finiteWord (p bits : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter (fun x=>bits.testBit x.val)

private def accepts (p D bits : ℕ) := ∀a : Fin p, ∀d : Fin (D+1),
    bits.testBit a.val → bits.testBit ((a.val+d.val)%p) →
    bits.testBit ((a.val+2*d.val)%p) → d.val=0

private theorem valid {p D bits : ℕ} [NeZero p] (tested : accepts p D bits) :
    CyclicFree 3 D p (finiteWord p bits) := by
  intro a d hd line
  have hit (j : ℕ) (hj : j<3) : bits.testBit ((a.val+j*d)%p) := by
    have val : (a+((j*d:ℕ):ZMod p)).val=(a.val+j*d)%p := by
      rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
    simpa only [finiteWord,mem_filter,mem_univ,true_and,val] using line j hj
  exact tested ⟨a.val,a.val_lt⟩ ⟨d,by omega⟩
    (by simpa [Nat.mod_eq_of_lt a.val_lt] using hit 0 (by decide))
    (by simpa using hit 1 (by decide)) (hit 2 (by decide))

private theorem lower {p D : ℕ} [NeZero p] (bits c : ℕ)
    (size : (finiteWord p bits).card=c) (tested : accepts p D bits) :
    (c:ℝ)/p≤rho 3 D := by
  simpa only [size] using of_period (NeZero.pos p) (valid tested)

/-- Bit i records occupation of residue i. -/
def bits : ℕ := 0x9940c6823440530b18063432808b1058c0a6410b1a1

abbrev word : Finset (ZMod 177) := finiteWord 177 bits

set_option maxRecDepth 8000 in
private theorem size : word.card=56 := by decide +kernel

set_option maxRecDepth 8000 in
private theorem check : accepts 177 12 bits := by unfold accepts; decide +kernel

theorem free : CyclicFree 3 12 177 word := valid check

theorem density : (56:ℝ)/177≤rho 3 12 := by
  simpa only [size,Nat.cast_ofNat] using of_period (by decide : 0<177) free

private def ternary := (range 41).filter (fun i=>(0x1b0d800361b:ℕ).testBit i)

set_option maxRecDepth 8000 in
private theorem forty_one : 16≤r 3 41 := by
  have num : ternary.card=16 := by decide +kernel
  have test : ∀x∈ternary,∀y∈ternary,∀z∈ternary,x+z=y+y → x=y := by decide +kernel
  rw [←num]
  apply le_r (S:=ternary) (show ternary⊆range 41 from filter_subset _ _)
  intro a d h
  have one : a∈ternary := by simpa only [Nat.zero_mul,Nat.add_zero] using h 0 (by decide)
  have two : a+d∈ternary := by simpa only [Nat.one_mul] using h 1 (by decide)
  have three := h 2 (by decide)
  have eqn := test _ one _ two _ three (by omega)
  omega

/-- The optimized periodic envelope is at least 168/19 at sixteen sites.
Small cutoffs use explicit cyclic caps. The large cutoffs use the sixteen
ternary digit sums from the interval of length 41. -/
theorem sixteen : (168:ℝ)/19 ≤ Erdos142PaddingEnvelope.upper 3 16 := by
  apply le_ciInf
  intro D
  change _ ≤ (16+(D:ℝ))*rho 3 D
  have trial {t p c : ℕ} (h : (c:ℝ)/p≤rho 3 t) (fit : D≤t)
      (bound : (168:ℝ)/19≤(16+(D:ℝ))*(c/p)) : (168:ℝ)/19≤(16+(D:ℝ))*rho 3 D :=
    bound.trans (mul_le_mul_of_nonneg_left (h.trans (antitone_cutoff (by decide) fit)) (by positivity))
  by_cases a : D≤2
  · apply trial (p:=3) (c:=2) (lower 0x3 2 (by decide +kernel) (by unfold accepts; decide +kernel)) a
    have := Nat.cast_nonneg (α:=ℝ) D
    linarith
  by_cases b : D≤3
  · apply trial (p:=4) (c:=2) (lower 0x3 2 (by decide +kernel) (by unfold accepts; decide +kernel)) b
    norm_num [show D=3 by omega]
  by_cases c : D≤8
  · apply trial (p:=9) (c:=4) (lower 0x1b 4 (by decide +kernel) (by unfold accepts; decide +kernel)) c
    have h : (4:ℝ)≤D := by exact_mod_cast (show 4≤D by omega)
    linarith
  by_cases f : D≤10
  · apply trial (p:=11) (c:=4) (lower 0x1b 4 (by decide +kernel) (by unfold accepts; decide +kernel)) f
    have h : (9:ℝ)≤D := by exact_mod_cast (show 9≤D by omega)
    linarith
  by_cases g : D≤11
  · apply trial (p:=12) (c:=4) (lower 0x1b 4 (by decide +kernel) (by unfold accepts; decide +kernel)) g
    norm_num [show D=11 by omega]
  by_cases small : D≤14
  · apply trial (p:=19) (c:=6) (lower 0xd00b 6 (by decide +kernel) (by unfold accepts; decide +kernel)) small
    have h : (12:ℝ)≤D := by exact_mod_cast (show 12≤D by omega)
    linarith
  have pad := unrestricted_lower (k:=3) (n:=41) (D:=D) (by decide) (by omega)
  push_cast at pad
  have lo : (16:ℝ)/(41+D)≤rho 3 D :=
    (div_le_div_of_nonneg_right (by exact_mod_cast forty_one) (by positivity)).trans pad
  have h : (15:ℝ)≤D := by exact_mod_cast (show 15≤D by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (show 0≤16+(D:ℝ) by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end Erdos142Period177
