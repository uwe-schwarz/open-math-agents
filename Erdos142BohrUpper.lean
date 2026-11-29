import Erdos142BohrStep
import Erdos142BohrIteration
import Erdos142GeneralPacking
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Transfer a quantitative Roth bound in prime cyclic groups to integer intervals. -/

namespace Erdos142BohrUpper

open Finset

def CapBound (C : ℝ) (s : ℕ) : Prop :=
  ∀ P : ℕ, P.Prime → 2 < P → ∀ A : Finset (ZMod P), A.Nonempty →
    ThreeAPFree (A : Set (ZMod P)) → Real.log P ≤ C * ((P : ℝ) / A.card)^s

private theorem cast_inj {P a b : ℕ} (ha : a < P) (hb : b < P)
    (eq : (a : ZMod P) = b) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val eq

theorem cyclic_embedding {N P : ℕ} (hP : 2*N ≤ P) {S : Finset ℕ}
    (sub : S ⊆ range N) (free : ThreeAPFree (S : Set ℕ)) :
    let A := S.image (fun n : ℕ => (n : ZMod P))
    A.card = S.card ∧ ThreeAPFree (A : Set (ZMod P)) := by
  have small {a : ℕ} (ha : a ∈ S) : a < N := mem_range.mp (sub ha)
  constructor
  · apply card_image_of_injOn
    intro a ha b hb eq
    exact cast_inj (by have := small ha; omega) (by have := small hb; omega) eq
  · intro a ha b hb c hc eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    have eu : u < N := small hu
    have ev : v < N := small hv
    have ew : w < N := small hw
    have h := cast_inj (show u+w<P by omega) (show v+v<P by omega)
      (by simpa only [Nat.cast_add] using eq)
    exact congrArg (fun n : ℕ => (n : ZMod P)) (free hu hv hw h)

theorem exists_prime_cap (N : ℕ) (hN : 0<N) :
    ∃ P : ℕ, P.Prime ∧ 2*N < P ∧ P ≤ 4*N ∧ ∃ A : Finset (ZMod P),
      A.Nonempty ∧ A.card = rothNumberNat N ∧ ThreeAPFree (A : Set (ZMod P)) := by
  obtain ⟨P,hP,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  obtain ⟨S,hS,sz,free⟩ := rothNumberNat_spec N
  let A := S.image (fun n : ℕ => (n : ZMod P))
  obtain ⟨hA,fr⟩ := cyclic_embedding hl.le hS free
  change A.card = S.card at hA
  rw [sz] at hA
  have hpos : 0 < rothNumberNat N := by
    have one : 1 ≤ rothNumberNat 1 := by decide
    exact one.trans (rothNumberNat.monotone hN)
  exact ⟨P,hP,hl,by omega,A,card_pos.mp (by omega),hA,fr⟩

theorem roth_mul_log_pow_le {C : ℝ} {s : ℕ} (hC : 0 ≤ C) (cap_bound : CapBound C s)
    (N : ℕ) :
    Real.log N * ((rothNumberNat N : ℝ) / N)^s ≤ 4^s*C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hC]
  obtain ⟨P,hP,hl,hu,A,hnA,hA,fr⟩ := exists_prime_cap N hN
  have hpos : 0 < rothNumberNat N := hA ▸ card_pos.mpr hnA
  have hR : 0 < (rothNumberNat N : ℝ) := by exact_mod_cast hpos
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog := cap_bound P hP (by omega) A hnA fr
  rw [hA] at hlog
  have hNP : (N : ℝ) ≤ P := by exact_mod_cast (show N ≤ P by omega)
  have hPN : (P : ℝ) ≤ 4*N := by exact_mod_cast (show P ≤ 4*N by omega)
  have bound : Real.log N ≤ C * ((4*N : ℝ) / rothNumberNat N)^s := by
    calc
      Real.log N ≤ Real.log P := Real.log_le_log hNr hNP
      _ ≤ _ := hlog
      _ ≤ _ := by gcongr
  calc
    _ ≤ (C * ((4*N : ℝ) / rothNumberNat N)^s) * ((rothNumberNat N : ℝ) / N)^s :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by
      rw [mul_assoc,← mul_pow]
      have e : (4*N : ℝ) / rothNumberNat N * ((rothNumberNat N : ℝ)/N) = 4 := by
        field_simp
      rw [e, mul_comm]

theorem roth_le_div_log_rpow {C : ℝ} {s : ℕ} (hC : 0 ≤ C) (hs : 0<s)
    (cap_bound : CapBound C s) {N : ℕ} (hN : 2 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 4*C^((s:ℝ)⁻¹)*N / (Real.log N)^((s:ℝ)⁻¹) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have bound := roth_mul_log_pow_le hC cap_bound N
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mpr
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hs) (by positivity)
  simp only [mul_pow, Real.rpow_inv_natCast_pow hl.le hs.ne',
    Real.rpow_inv_natCast_pow hC hs.ne']
  rw [div_pow] at bound
  have := (div_le_iff₀ (pow_pos hn s)).mp (by simpa only [←mul_div_assoc] using bound)
  linarith

theorem apFree_three_iff (S : Finset ℕ) :
    Erdos142General.APFree 3 S ↔ ThreeAPFree (S : Set ℕ) := by
  constructor
  · intro h a ha b hb c hc eq
    have ordered {u v w : ℕ} (uv : u ≤ v) (hu : u∈S) (hv : v∈S) (hw : w∈S)
        (he : u+w=v+v) : u = v := by
      have d := h u (v-u) (by
        intro j hj
        interval_cases j
        · simpa using hu
        · simpa [show u+(v-u)=v by omega] using hv
        · simpa [show u+2*(v-u)=w by omega] using hw)
      omega
    rcases le_total a b with hab|hba
    · exact ordered hab ha hb hc eq
    · have := ordered (show c ≤ b by omega) hc hb ha (by omega)
      omega
  · intro h a d seq
    have ha : a∈S := by simpa using seq 0 (by decide)
    have hb : a+d∈S := by simpa using seq 1 (by decide)
    have hc := seq 2 (by decide)
    have := h ha hb hc (by omega)
    omega

theorem r_three_eq_roth (N : ℕ) : Erdos142General.r 3 N = rothNumberNat N := by
  obtain ⟨S,hS,fr,sz⟩ := Erdos142General.r_spec (by decide : 0<3) N
  obtain ⟨T,hT,szT,frT⟩ := rothNumberNat_spec N
  apply le_antisymm
  · rw [← sz]
    exact ((apFree_three_iff S).mp fr).le_addRothNumber hS
  · rw [← szT]
    exact Erdos142General.le_r hT ((apFree_three_iff T).mpr frT)

theorem r_three_le_div_log_rpow {C : ℝ} {s : ℕ} (hC : 0 ≤ C) (hs : 0<s)
    (cap_bound : CapBound C s) {N : ℕ} (hN : 2 ≤ N) :
    (Erdos142General.r 3 N : ℝ) ≤ 4*C^((s:ℝ)⁻¹)*N / (Real.log N)^((s:ℝ)⁻¹) := by
  simpa only [r_three_eq_roth] using roth_le_div_log_rpow hC hs cap_bound hN


/-- Explicit cyclic Roth bound from the regular Bohr-set iteration. -/
theorem prime_cap_bound : CapBound (10^25) 5 := by
  intro P pp hp A hn hf
  let : Fact P.Prime := ⟨pp⟩
  let a : ℝ := A.card/P
  have ha : 0<a := div_pos (by exact_mod_cast card_pos.mpr hn) (by exact_mod_cast pp.pos)
  let reg : Finset (ZMod P) → ℝ → Prop := fun Γ r => Erdos142BohrStep.Regular Γ r (a^2/10000)
  have base : reg ∅ 1 := Erdos142BohrStep.regular_empty _ _ (by positivity)
  have step : Erdos142BohrIteration.Step A a reg :=
    Erdos142BohrStep.one_step hp A hf a ha
  have bound := Erdos142BohrIteration.log_bound A ha le_rfl reg base step
  simpa [a, div_eq_mul_inv, mul_pow] using bound

/-- Roth's bound with an explicit fifth root of the logarithm. -/
theorem roth_bohr_upper {N : ℕ} (hN : 2 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 400000*N/(Real.log N)^((5:ℝ)⁻¹) := by
  have c : ((10^25:ℝ)^((5:ℝ)⁻¹))=100000 := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
    calc
      _ = (10:ℝ)^25 := by simpa only [Nat.cast_ofNat] using
            Real.rpow_inv_natCast_pow (x:=(10:ℝ)^25) (n:=5) (by positivity) (by decide)
      _ = _ := by norm_num
  have h := roth_le_div_log_rpow (by positivity) (by decide) prime_cap_bound hN
  norm_num [c] at h ⊢
  exact h

theorem r_three_bohr_upper {N : ℕ} (hN : 2 ≤ N) :
    (Erdos142General.r 3 N : ℝ) ≤ 400000*N/(Real.log N)^((5:ℝ)⁻¹) := by
  simpa only [r_three_eq_roth] using roth_bohr_upper hN

end Erdos142BohrUpper
