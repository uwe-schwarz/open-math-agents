import Erdos142Period177
import Erdos142WindowPressure
import Erdos142WindowTollFour

/-! # A window reward improves on every unweighted cutoff at nine sites -/

namespace Erdos142WindowTollExample

open Finset Erdos142General Erdos142General.Periodic Erdos142WindowPressure

/-- The count in the small explicit certificate agrees with ordinary offsets. -/
private theorem agree {p : ℕ} (W : Finset (ZMod p)) (x : ZMod p) :
    (window W 9 x).card=Erdos142WindowTollFour.window W x := by
  change ((range 9).filter fun i : ℕ => x+(i:ZMod p)∈W).card=
    ∑i : Fin 9,(decide (x+(i.val:ZMod p)∈W)).toNat
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (decide (x+(i:ZMod p)∈W)).toNat) 9,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : x+(i:ZMod p)∈W <;> simp [hi]

/-- A five-site window earns a reward of 1/9 with no increase in the
periodic optimum. -/
theorem certified : Upper 3 4 9 5 (1/9) (4/9) := by
  intro p _ W free
  have h := Erdos142WindowTollFour.count W free
  have eqn : marked W 9 5 = univ.filter (fun x : ZMod p=>5≤Erdos142WindowTollFour.window W x) := by
    ext x; simp only [marked,mem_filter,mem_univ,true_and,agree]
  rw [←eqn] at h
  have req : 9*(W.card:ℝ)+(marked W 9 5).card≤4*p := by exact_mod_cast h
  linarith

private theorem ternary : 8≤r 3 14 := by
  let C : Finset ℕ := {0,1,3,4,9,10,12,13}
  have fit : C⊆range 14 := by decide +kernel
  have test : ∀x∈C,∀y∈C,∀z∈C,x+z=y+y → x=y := by decide +kernel
  have card : C.card=8 := by decide +kernel
  rw [←card]
  apply le_r fit
  intro a d h
  have t₀ : a∈C := by simpa using h 0 (by decide)
  have t₁ : a+d∈C := by simpa using h 1 (by decide)
  have t₂ := h 2 (by decide)
  have eqn := test _ t₀ _ t₁ _ t₂ (by omega)
  omega

private theorem two : (2:ℝ)/3≤rho 3 2 := by
  let W : Finset (ZMod 3) := {0,1}
  have check : ∀a:ZMod 3, ∀d : Fin 3,
      (∀j:Fin 3,a+((j.val*d.val:ℕ):ZMod 3)∈W) → d.val=0 := by decide +kernel
  have free : CyclicFree 3 2 3 W := fun a d hd h => check a ⟨d,by omega⟩ (fun j => h _ j.isLt)
  have card : W.card=2 := by decide +kernel
  simpa only [card,Nat.cast_ofNat] using of_period (by decide : 0<3) free

private theorem three : (1:ℝ)/2≤rho 3 3 := by
  let W : Finset (ZMod 4) := {0,1}
  have check : ∀a:ZMod 4, ∀d : Fin 4,
      (∀j:Fin 3,a+((j.val*d.val:ℕ):ZMod 4)∈W) → d.val=0 := by decide +kernel
  have free : CyclicFree 3 3 4 W := fun a d hd h => check a ⟨d,by omega⟩ (fun j => h _ j.isLt)
  have card : W.card=2 := by decide +kernel
  have lower := of_period (by decide : 0<4) free
  rw [card] at lower
  norm_num at lower ⊢
  exact lower

theorem unweighted : Erdos142PaddingEnvelope.upper 3 9=(52:ℝ)/9 := by
  apply le_antisymm
  · have upper := Erdos142PaddingEnvelope.le_line (k:=3) (by decide) (x:=9) (by norm_num) 4
    simpa only [Erdos142PaddingEnvelope.line,Erdos142WindowTollFour.optimum,Nat.cast_ofNat] using
      (upper.trans (by norm_num [Erdos142PaddingEnvelope.line,Erdos142WindowTollFour.optimum] :
        Erdos142PaddingEnvelope.line 3 4 9≤52/9))
  apply le_ciInf
  intro D
  change (52:ℝ)/9≤(9+(D:ℝ))*rho 3 D
  by_cases small : D≤2
  · have h := two.trans (antitone_cutoff (k:=3) (by decide) small)
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    have := Nat.cast_nonneg (α:=ℝ) D
    linarith
  by_cases mid : D=3
  · subst D
    norm_num
    linarith [three]
  have tryCap := unrestricted_lower (k:=3) (n:=14) (D:=D) (by decide) (by omega)
  push_cast at tryCap
  have lo : (8:ℝ)/(14+D)≤rho 3 D :=
    (div_le_div_of_nonneg_right (by exact_mod_cast ternary) (by positivity)).trans tryCap
  have hD : (4:ℝ)≤D := by exact_mod_cast (show 4≤D by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (show 0≤9+(D:ℝ) by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

/-- The new strict bound follows from the rewarded periodic certificate with
one required start, without using the finite enumeration for r(3,9). -/
theorem separation : (r 3 9:ℝ)≤17/3 ∧ (17:ℝ)/3<Erdos142PaddingEnvelope.upper 3 9 := by
  constructor
  · have alt := alternative (h:=0) (by decide) (by decide) (by norm_num) certified
    have zero : r 3 0=0 := by
      obtain ⟨A,fit,_,size⟩ := r_spec (k:=3) (by decide) 0
      have emp : A=∅ := Finset.subset_empty.mp (by simpa using fit)
      simpa [emp] using size.symm
    rcases alt with small | bound
    · rw [zero] at small
      have intBound : r 3 9≤4 := by omega
      have realBound : (r 3 9:ℝ)≤4 := by exact_mod_cast intBound
      linarith
    · rw [eligible_card] at bound
      norm_num at bound ⊢
      linarith
  · rw [unweighted]
    norm_num

/-- The five-site reward even beats every concave majorant of the unrestricted
numbers. Two explicit finite caps fix the relevant lower chord. -/
theorem concave_majorant (F : ℝ → ℝ) (concave : ConcaveOn ℝ (Set.Ici 0) F)
    (major : ∀ n : ℕ, (r 3 n:ℝ)≤F n) : (52:ℝ)/9≤F 9 := by
  let C : Finset ℕ := {0,1,3,4}
  have sub : C⊆range 5 := by decide +kernel
  have test : ∀x∈C,∀y∈C,∀z∈C,x+z=y+y → x=y := by decide +kernel
  have card : C.card=4 := by decide +kernel
  have size : 4≤r 3 5 := by
    rw [←card]; apply le_r sub
    intro a d h
    have t₀ : a∈C := by simpa using h 0 (by decide)
    have t₁ : a+d∈C := by simpa using h 1 (by decide)
    have h' := test _ t₀ _ t₁ _ (h 2 (by decide)) (by omega)
    omega
  have five : (4:ℝ)≤F 5 := (show (4:ℝ)≤r 3 5 by exact_mod_cast size).trans (major 5)
  have fourteen : (8:ℝ)≤F 14 := (show (8:ℝ)≤r 3 14 by exact_mod_cast ternary).trans (major 14)
  have line := concave.2 (show (5:ℝ)∈Set.Ici 0 by norm_num)
    (show (14:ℝ)∈Set.Ici 0 by norm_num) (show 0≤(5:ℝ)/9 by norm_num)
    (show 0≤(4:ℝ)/9 by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at line
  linarith

/-- The unweighted envelope exceeds nine at length seventeen. -/
theorem unweighted_seventeen : 9<Erdos142PaddingEnvelope.upper 3 17 := by
  have b := r_ternary 3 (by decide : 3≤3) 14
  have h42 : 16≤r 3 42 := by
    norm_num at b
    have := ternary
    omega
  have major := Erdos142PaddingEnvelope.majorizes (k:=3) (n:=42) (by decide) (by decide)
  have h42' : (16:ℝ)≤Erdos142PaddingEnvelope.upper 3 42 :=
    (show (16:ℝ)≤r 3 42 by exact_mod_cast h42).trans major
  have convex := Erdos142PaddingEnvelope.chord (k:=3) (x:=16) (y:=42) (a:=25/26) (b:=1/26)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at convex
  linarith [Erdos142Period177.sixteen]

/-- The integer-valued improvement at length seventeen uses the separate
finite potential computation for the cutoff-twelve empty-window reward. -/
theorem seventeen_of_empty (up : EmptyUpper 3 12 10 (1/8) (67/208)) : r 3 17≤8 := by
  have h := empty_bound (n:=17) (by decide) (by decide) (by decide) (by norm_num) up
  have lt : (r 3 17:ℝ)<9 := by norm_num at h; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

end Erdos142WindowTollExample
