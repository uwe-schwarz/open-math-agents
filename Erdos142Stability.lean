import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic

/-!
# Stability of the three-term progression-free extremal number

A sublinear increase in the interval length changes the Roth number by a factor
that tends to one. The product inequality used below appears in Fox and Pohoata,
*Sets without k-term progressions can have many shorter progressions*, (2.2).
The finite dyadic estimate bounds the loss of density on doubling the interval
repeatedly, uniformly in the starting length.
-/

open Filter Asymptotics Finset

namespace Erdos142Partial

private theorem digits_eq {base x y a b : ℕ} (hx : x < base) (hy : y < base)
    (h : x + base * a = y + base * b) : x = y ∧ a = b := by
  have hbase : 0 < base := Nat.zero_lt_of_lt hx
  constructor
  · simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using congrArg (· % base) h
  · simpa [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
      using congrArg (· / base) h

/-- Place two extremal sets in the low and high digits of a number in base `2*h`.
Midpoint equations split into independent digit equations because low digit sums never carry. -/
theorem roth_product_le (h m : ℕ) :
    rothNumberNat h * rothNumberNat m ≤ rothNumberNat (2 * h * m) := by
  obtain ⟨A, hA, cardA, freeA⟩ := rothNumberNat_spec h
  obtain ⟨B, hB, cardB, freeB⟩ := rothNumberNat_spec m
  let pack (p : ℕ × ℕ) := p.1 + (2 * h) * p.2
  let S := (A ×ˢ B).image pack
  have low {x : ℕ} (hx : x ∈ A) : x < h := mem_range.mp (hA hx)
  have inj : Set.InjOn pack (↑(A ×ˢ B)) := by
    rintro ⟨x, a⟩ hxa ⟨y, b⟩ hyb heq
    have hx := low (mem_product.mp hxa).1
    have hy := low (mem_product.mp hyb).1
    obtain ⟨rfl, rfl⟩ := digits_eq (by omega : x < 2 * h) (by omega : y < 2 * h) heq
    rfl
  have freeS : ThreeAPFree (S : Set ℕ) := by
    intro u hu v hv w hw heq
    obtain ⟨⟨x, a⟩, hxa, rfl⟩ := mem_image.mp hu
    obtain ⟨⟨y, b⟩, hyb, rfl⟩ := mem_image.mp hv
    obtain ⟨⟨z, c⟩, hzc, rfl⟩ := mem_image.mp hw
    obtain ⟨hx, ha⟩ := mem_product.mp hxa
    obtain ⟨hy, hb⟩ := mem_product.mp hyb
    obtain ⟨hz, hc⟩ := mem_product.mp hzc
    have hxz := Nat.add_lt_add (low hx) (low hz)
    have hyy := Nat.add_lt_add (low hy) (low hy)
    have regroup : x + z + (2 * h) * (a + c) = y + y + (2 * h) * (b + b) := by
      simpa only [pack, Nat.mul_add, add_assoc, add_left_comm, add_comm] using heq
    obtain ⟨hlo, hhi⟩ := digits_eq (by omega : x + z < 2 * h)
      (by omega : y + y < 2 * h) regroup
    exact congrArg pack (Prod.ext (freeA hx hy hz hlo) (freeB ha hb hc hhi))
  refine ThreeAPFree.le_rothNumberNat S freeS ?_ ?_
  · intro n hn
    obtain ⟨⟨x, a⟩, hxa, rfl⟩ := mem_image.mp hn
    obtain ⟨hx, ha⟩ := mem_product.mp hxa
    have hx' := low hx
    have ha' := mem_range.mp (hB ha)
    change x + (2 * h) * a < (2 * h) * m
    calc
      _ < (2 * h) * (a + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ha'
  · rw [Finset.card_image_of_injOn inj, Finset.card_product, cardA, cardB]

/-- The multiplicative form also covers zero-length intervals and avoids division by zero. -/
theorem increment_mul_le (N h m : ℕ) (hm : 2 * h * m ≤ N) :
    (rothNumberNat (N + h) - rothNumberNat N) * rothNumberNat m ≤ rothNumberNat N := by
  have hadd := rothNumberNat_add_le N h
  calc
    _ ≤ rothNumberNat h * rothNumberNat m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ rothNumberNat (2 * h * m) := roth_product_le h m
    _ ≤ _ := rothNumberNat.monotone hm

/-- Behrend's three-dimensional construction gives arbitrarily large Roth numbers. -/
theorem rothNumber_tendsto :
    Filter.Tendsto (fun n : ℕ => rothNumberNat n) Filter.atTop Filter.atTop := by
  apply rothNumberNat.monotone.tendsto_atTop_atTop
  intro m
  let d := 3 * (m + 1)
  refine ⟨(2 * d - 1) ^ 3, ?_⟩
  have h := Behrend.bound_aux (d := d) (n := 3) (by dsimp [d]; omega) (by decide)
  have hdim : 3 - 2 = 1 := by decide
  rw [hdim, pow_one] at h
  have hm : (m : ℝ) ≤ (d : ℝ) / 3 := by
    dsimp [d]
    push_cast
    linarith
  exact_mod_cast hm.trans h

/-- A product estimate on the increment gives stability under sublinear changes
of the interval length. The proof uses a fixed multiplier at each precision. -/
theorem roth_stable_under_sublinear_shift (h : ℕ → ℕ)
    (small : (fun n => (h n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n => (rothNumberNat (n + h n) : ℝ)) ~[atTop] (fun n => (rothNumberNat n : ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  obtain ⟨m, hm⟩ := (rothNumber_tendsto.eventually (eventually_ge_atTop K)).exists
  have hcRm : 1 ≤ c * (rothNumberNat m : ℝ) := by
    have hcast : (K : ℝ) ≤ rothNumberNat m := by exact_mod_cast hm
    have := (div_lt_iff₀ hc).mp (hK.trans_le hcast)
    linarith
  have hden : (0 : ℝ) < 2 * (m + 1 : ℕ) := by positivity
  filter_upwards [small.bound (one_div_pos.mpr hden)] with n hn
  simp only [Real.norm_natCast] at hn
  have hmul : (h n : ℝ) * (2 * (m + 1 : ℕ)) ≤ n := by
    calc
      _ ≤ (1 / (2 * ((m + 1 : ℕ) : ℝ)) * n) * (2 * (m + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_right hn hden.le
      _ = _ := by field_simp
  have hscale : 2 * h n * m ≤ n := by
    have hnat : h n * (2 * (m + 1)) ≤ n := by exact_mod_cast hmul
    nlinarith
  have hmono := rothNumberNat.monotone (Nat.le_add_right n (h n))
  have hbound := increment_mul_le n (h n) m hscale
  have hreal : ((rothNumberNat (n + h n) : ℝ) - rothNumberNat n) * rothNumberNat m ≤
      rothNumberNat n := by
    rw [← Nat.cast_sub hmono]
    exact_mod_cast hbound
  have hdiff : (0 : ℝ) ≤ (rothNumberNat (n + h n) : ℝ) - rothNumberNat n := by
    exact sub_nonneg.mpr (by exact_mod_cast hmono)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hdiff, Nat.abs_cast]
  calc
    _ = ((rothNumberNat (n + h n) : ℝ) - rothNumberNat n) * 1 := by ring
    _ ≤ ((rothNumberNat (n + h n) : ℝ) - rothNumberNat n) * (c * rothNumberNat m) :=
      mul_le_mul_of_nonneg_left hcRm hdiff
    _ = c * (((rothNumberNat (n + h n) : ℝ) - rothNumberNat n) * rothNumberNat m) := by ring
    _ ≤ c * rothNumberNat n := mul_le_mul_of_nonneg_left hreal hc.le

/-- Subadditivity bounds the Roth number on a union of equal-length intervals. -/
private theorem roth_blocks_le (m N : ℕ) :
    rothNumberNat (m * N) ≤ m * rothNumberNat N := by
  induction m with
  | zero => simp [rothNumberNat_zero]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

/-- The change in the Roth number after `j + 1` doublings is bounded at every
starting length. Writing the scale as a successor avoids truncated subtraction. -/
theorem roth_dyadic_scale_bounds (j N : ℕ) :
    ((2 : ℝ) ^ j * Real.exp (-4 * Real.sqrt (Real.log ((2 : ℝ) ^ j)))) * rothNumberNat N ≤
        rothNumberNat (2 ^ (j + 1) * N) ∧
      (rothNumberNat (2 ^ (j + 1) * N) : ℝ) ≤ (2 : ℝ) ^ (j + 1) * rothNumberNat N := by
  constructor
  · have hB := Behrend.roth_lower_bound (N := 2 ^ j)
    push_cast at hB
    have hP := roth_product_le (2 ^ j) N
    rw [← pow_succ'] at hP
    exact (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)).trans (by exact_mod_cast hP)
  · exact_mod_cast roth_blocks_le (2 ^ (j + 1)) N

end Erdos142Partial
