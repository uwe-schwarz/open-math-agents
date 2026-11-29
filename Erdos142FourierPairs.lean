import Erdos142FourierIncrement
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Counting-measure Fourier bounds for pruning exceptional midpoint sums. -/

namespace Erdos142FourierPairs

open Finset ZMod
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

noncomputable def conv (f g : ZMod q → ℂ) (t : ZMod q) : ℂ :=
  ∑ a, f a * g (t-a)

noncomputable def energy (f : ZMod q → ℂ) : ℝ :=
  ∑ t, ‖f t‖ ^ 2

noncomputable def indicator (S : Finset (ZMod q)) (x : ZMod q) : ℂ :=
  if x ∈ S then 1 else 0

theorem dft_conv (f g : ZMod q → ℂ) (k : ZMod q) :
    dft (conv f g) k = dft f k * dft g k := by
  rw [mul_comm (dft f k) (dft g k)]
  simp only [dft_apply, conv, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← Equiv.sum_comp (Equiv.addRight a)
    (fun x : ZMod q => stdAddChar (-(x*k)) * (f a * g (x-a)))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add,
    AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

private noncomputable def adj (f : ZMod q → ℂ) (x : ZMod q) : ℂ := conj (f (-x))

private theorem dft_adj (f : ZMod q → ℂ) (k : ZMod q) :
    dft (adj f) k = conj (dft f k) := by
  simp only [dft_apply, adj, smul_eq_mul, map_sum, map_mul]
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro x
  simp only [Equiv.neg_apply, neg_mul, neg_neg]
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

theorem energy_dft (f : ZMod q → ℂ) : energy (dft f) = (q : ℝ) * energy f := by
  have h := congrFun (dft_dft (conv f (adj f))) 0
  rw [dft_apply_zero] at h
  simp only [dft_conv, dft_adj, Complex.mul_conj', smul_eq_mul, neg_zero] at h
  apply Complex.ofReal_injective
  simpa only [energy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, conv, adj, zero_sub, neg_neg, Complex.mul_conj'] using h

/-- Convolution against a function whose Fourier coefficients are bounded by U
has squared operator norm at most U² for counting measure. -/
theorem energy_conv_le {f g : ZMod q → ℂ} {U : ℝ}
    (hf : ∀ k, ‖dft f k‖ ≤ U) :
    energy (conv f g) ≤ U^2 * energy g := by
  have h : energy (dft (conv f g)) ≤ U^2 * energy (dft g) := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [dft_conv, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf k) 2) (sq_nonneg _)
  rw [energy_dft, energy_dft] at h
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  apply (le_of_mul_le_mul_left · hq)
  simpa only [mul_left_comm (q : ℝ)] using h

theorem conv_comm (f g : ZMod q → ℂ) : conv f g = conv g f := by
  apply (dft (N := q)).injective
  ext1 k
  rw [dft_conv, dft_conv, mul_comm]

private theorem energy_add_le (f g : ZMod q → ℂ) :
    energy (f+g) ≤ 2 * (energy f + energy g) := by
  simp only [energy, Pi.add_apply, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro k _
  nlinarith only [sq_nonneg (‖f k‖-‖g k‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f k) (g k)) 2]

/-- Replacing both inputs by their model densities incurs two Fourier errors. -/
theorem energy_pair_error {f g F G : ZMod q → ℂ} {U L : ℝ}
    (hf : ∀ k, ‖dft (f-F) k‖ ≤ U) (hg : ∀ k, ‖dft (g-G) k‖ ≤ U)
    (heg : energy g ≤ L) (heF : energy F ≤ L) :
    energy (conv f g - conv F G) ≤ 4 * U^2 * L := by
  have hid : conv f g - conv F G = conv (f-F) g + conv (g-G) F := by
    rw [conv_comm (g-G) F]
    ext1 k
    simp only [conv, Pi.sub_apply, Pi.add_apply, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hid]
  apply (energy_add_le _ _).trans
  have h₁ := (energy_conv_le (g := g) hf).trans
    (mul_le_mul_of_nonneg_left heg (sq_nonneg U))
  have h₂ := (energy_conv_le (g := F) hg).trans
    (mul_le_mul_of_nonneg_left heF (sq_nonneg U))
  linarith

private theorem energy_sum_le {n : ℕ} (F : Fin n → ZMod q → ℂ) :
    energy (fun t => ∑ j, F j t) ≤ n * ∑ j, energy (F j) := by
  unfold energy
  rw [sum_comm]
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j : Fin n => ‖F j k‖)))

/-- Uniform Fourier control of a left cell and three right cells gives an L²
bound for the error in their combined number of pairs. -/
theorem three_pair_energy {f F : ZMod q → ℂ} {g G : Fin 3 → ZMod q → ℂ} {U L : ℝ}
    (hf : ∀ k, ‖dft (f-F) k‖ ≤ U) (hg : ∀ j k, ‖dft (g j-G j) k‖ ≤ U)
    (heg : ∀ j, energy (g j) ≤ L) (heF : energy F ≤ L) :
    energy (fun t => ∑ j, (conv f (g j) t - conv F (G j) t)) ≤ 36 * U^2 * L := by
  apply (energy_sum_le (fun j => conv f (g j) - conv F (G j))).trans
  have h : (∑ j : Fin 3, energy (conv f (g j)-conv F (G j))) ≤ ∑ _j : Fin 3, 4*U^2*L :=
    sum_le_sum (fun j _ => energy_pair_error hf (hg j) (heg j) heF)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at *
  linarith

/-- The sum of the squared error on any queried set of bad residues bounds its cardinality. -/
theorem exceptional_energy {D : Finset (ZMod q)} {err : ZMod q → ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hD : ∀ t ∈ D, a ≤ ‖err t‖) :
    (D.card : ℝ) * a^2 ≤ energy err := by
  calc
    _ = ∑ _t ∈ D, a^2 := by simp
    _ ≤ ∑ t ∈ D, ‖err t‖^2 :=
      sum_le_sum (fun t ht => pow_le_pow_left₀ ha (hD t ht) 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

/-- The number of ordered left-right pairs with the specified sum. -/
def pairCount (A B : Finset (ZMod q)) (t : ZMod q) : ℕ :=
  (A.filter fun a => t-a ∈ B).card

noncomputable def model (p : ℝ) (I : Finset (ZMod q)) (x : ZMod q) : ℂ :=
  (p : ℂ) * indicator I x

theorem conv_indicator (A B : Finset (ZMod q)) (t : ZMod q) :
    conv (indicator A) (indicator B) t = (pairCount A B t : ℂ) := by
  classical
  simp only [conv, indicator, pairCount, Finset.card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  simp [← Finset.sum_filter]
  congr 1
  ext a
  simp [and_comm]

theorem conv_model (p r : ℝ) (A B : Finset (ZMod q)) (t : ZMod q) :
    conv (model p A) (model r B) t = ((p*r : ℝ) : ℂ) * pairCount A B t := by
  rw [← conv_indicator]
  simp only [model, conv, Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl (fun a _ => by ring)

theorem energy_model (p : ℝ) (I : Finset (ZMod q)) :
    energy (model p I) = (I.card : ℝ)*p^2 := by
  classical
  have hpoint (x : ZMod q) : ‖model p I x‖^2 = if x ∈ I then p^2 else 0 := by
    by_cases hx : x ∈ I <;> simp [model, indicator, hx, Real.norm_eq_abs]
  simp only [energy, hpoint, ← sum_filter]
  simp

theorem energy_indicator (I : Finset (ZMod q)) :
    energy (indicator I) = I.card := by
  have h : model 1 I = indicator I := by funext x; simp [model]
  simpa [h] using energy_model (1 : ℝ) I

/-- All but at most 144 η² L / δ⁴ queried residues have at least δ² L/2
ordered pairs. The covering assumption counts the possible pairs in the full cells;
it accommodates three right cells with different densities. -/
theorem three_cells_prune {A I : Finset (ZMod q)} {B J : Fin 3 → Finset (ZMod q)}
    {T : Finset (ZMod q)} {η δ p L : ℝ} {r : Fin 3 → ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hp : δ ≤ p) (hp₁ : p ≤ 1) (hr : ∀ j, δ ≤ r j)
    (hI : (I.card : ℝ) ≤ L) (hB : ∀ j, ((B j).card : ℝ) ≤ L)
    (hf : ∀ k, ‖dft (indicator A - model p I) k‖ ≤ η*L)
    (hg : ∀ j k, ‖dft (indicator (B j) - model (r j) (J j)) k‖ ≤ η*L)
    (hcover : ∀ t ∈ T, L ≤ ∑ j, (pairCount I (J j) t : ℝ)) :
    ((T.filter fun t => (∑ j, (pairCount A (B j) t : ℝ)) < δ^2*L/2).card : ℝ) ≤
      144*η^2*L/δ^4 := by
  classical
  let D := T.filter fun t => (∑ j, (pairCount A (B j) t : ℝ)) < δ^2*L/2
  let err := fun t => ∑ j, (conv (indicator A) (indicator (B j)) t -
    conv (model p I) (model (r j) (J j)) t)
  have henergy : energy err ≤ 36*(η*L)^2*L := by
    apply three_pair_energy hf hg
    · exact fun j => (energy_indicator _).le.trans (hB j)
    · rw [energy_model]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (by linarith : 0 ≤ 1+p)] : p^2 ≤ 1)).trans hI
  have herr (t : ZMod q) (ht : t ∈ D) : δ^2*L/2 ≤ ‖err t‖ := by
    obtain ⟨htT, hlow⟩ := mem_filter.mp ht
    have hmodel : δ^2 * L ≤ ∑ j, p*r j*(pairCount I (J j) t : ℝ) := by
      calc
        _ ≤ δ^2 * ∑ j, (pairCount I (J j) t : ℝ) :=
          mul_le_mul_of_nonneg_left (hcover t htT) (sq_nonneg _)
        _ = _ := by rw [mul_sum]
        _ ≤ _ := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
          (by simpa [pow_two] using mul_le_mul hp (hr j) hδ.le (hδ.le.trans hp))
          (Nat.cast_nonneg _))
    have hre : (err t).re = (∑ j, (pairCount A (B j) t : ℝ)) -
        ∑ j, p*r j*(pairCount I (J j) t : ℝ) := by
      simp [err, conv_indicator, conv_model, Complex.re_sum, sum_sub_distrib, Complex.mul_re]
    have hrle : -(err t).re ≤ ‖err t‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [hre] at hrle
    linarith
  have h := (exceptional_energy (D := D) (by positivity) herr).trans henergy
  change (D.card : ℝ) ≤ _
  apply (le_div_iff₀ (by positivity : 0 < δ^4)).mpr
  apply (le_of_mul_le_mul_right · (by positivity : 0 < L^2/4))
  nlinarith only [h]

/-- Coordinates in the right three-cell window run from 0 to 3L−1.
The left window has coordinates 0 to L−1. -/
def cell (L : ℕ) (j : Fin 3) : Finset (ZMod (8*L)) :=
  (range L).image (fun x : ℕ => ((j.val*L+x : ℕ) : ZMod (8*L)))

/-- The target sum for the midpoint with local coordinate u. -/
def target (L u : ℕ) : ZMod (8*L) := ((L+2*u : ℕ) : ZMod (8*L))

private theorem cell_card {L : ℕ} [NeZero L] (j : Fin 3) : (cell L j).card = L := by
  have hL := NeZero.pos L
  have hj : j.val ≤ 2 := by omega
  have hjL := Nat.mul_le_mul_right L hj
  rw [cell, card_image_of_injOn, card_range]
  intro x hx y hy heq
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega : j.val*L+x<8*L),
    ZMod.val_natCast_of_lt (by omega : j.val*L+y<8*L)] at hv
  omega

theorem target_injective {L : ℕ} (D : Finset ℕ) (hD : D ⊆ range L) :
    Set.InjOn (target L) ↑D := by
  intro x hx y hy heq
  have hx' := mem_range.mp (hD hx)
  have hy' := mem_range.mp (hD hy)
  have hv := congrArg ZMod.val heq
  change (((L+2*x : ℕ) : ZMod (8*L))).val = (((L+2*y : ℕ) : ZMod (8*L))).val at hv
  rw [ZMod.val_natCast_of_lt (by omega : L+2*x<8*L),
    ZMod.val_natCast_of_lt (by omega : L+2*y<8*L)] at hv
  omega

/-- Each of the L left sites has a reflected right site in one of the three cells. -/
theorem three_neighbor_cover {L : ℕ} [NeZero L] (u : ℕ) (hu : u < L) :
    L ≤ ∑ j : Fin 3, pairCount (cell L 0) (cell L j) (target L u) := by
  have hL := NeZero.pos L
  let P (j : Fin 3) := (cell L 0).filter (fun a => target L u - a ∈ cell L j)
  have hsub : cell L 0 ⊆ univ.biUnion P := by
    intro z hz
    obtain ⟨x, hx, hxz⟩ := mem_image.mp hz
    have hx' := mem_range.mp hx
    have heq : (x : ZMod (8*L)) = z := by simpa using hxz
    let b := L+2*u-x
    have hb : b < 3*L := by dsimp [b]; omega
    let j : Fin 3 := ⟨b/L, (Nat.div_lt_iff_lt_mul hL).mpr hb⟩
    have hs : j.val*L+(b%L) = b := by
      simpa only [j, mul_comm, add_comm] using Nat.mod_add_div b L
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hz, ?_⟩⟩
    apply mem_image.mpr
    refine ⟨b%L, mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
    rw [hs, ← heq]
    change ((L+2*u-x : ℕ) : ZMod (8*L)) = ((L+2*u : ℕ) : ZMod (8*L)) - (x : ZMod (8*L))
    exact Nat.cast_sub (by omega)
  exact (cell_card (L := L) (0 : Fin 3)).symm.le.trans ((card_le_card hsub).trans card_biUnion_le)

/-- Natural-coordinate form for three neighboring right cells in the modulus 8L. -/
theorem three_neighbor_cells_prune {L : ℕ} [NeZero L]
    {A : Finset (ZMod (8*L))} {B : Fin 3 → Finset (ZMod (8*L))}
    {η δ p : ℝ} {r : Fin 3 → ℝ}
    (hδ : 0 < δ) (hp : δ ≤ p) (hp₁ : p ≤ 1) (hr : ∀ j, δ ≤ r j)
    (hB : ∀ j, B j ⊆ cell L j)
    (hf : ∀ k, ‖dft (indicator A - model p (cell L 0)) k‖ ≤ η*L)
    (hg : ∀ j k, ‖dft (indicator (B j) - model (r j) (cell L j)) k‖ ≤ η*L) :
    (((range L).filter fun u => (∑ j, (pairCount A (B j) (target L u) : ℝ)) <
      δ^2*L/2).card : ℝ) ≤ 144*η^2*L/δ^4 := by
  classical
  let T := (range L).image (target L)
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hc : ∀ t ∈ T, (L : ℝ) ≤ ∑ j, (pairCount (cell L 0) (cell L j) t : ℝ) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact_mod_cast three_neighbor_cover u (mem_range.mp hu)
  have hh := three_cells_prune hL hδ hp hp₁ hr (by simp [cell_card])
    (fun j => by exact_mod_cast (card_le_card (hB j)).trans (cell_card j).le) hf hg hc
  dsimp only [T] at hh
  rw [filter_image, card_image_of_injOn (target_injective _ (filter_subset _ _))] at hh
  exact hh

/-- Shifting a cell to its position in the three-cell window preserves every
Fourier coefficient in absolute value. -/
theorem norm_dft_translate (f : ZMod q → ℂ) (b k : ZMod q) :
    ‖dft (fun x => f (x-b)) k‖ = ‖dft f k‖ := by
  have h : dft (fun x => f (x-b)) k = stdAddChar (-(b*k)) * dft f k := by
    simp only [dft_apply, smul_eq_mul, mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun x : ZMod q => stdAddChar (-(x*k))*f (x-b))]
    apply sum_congr rfl
    intro a _
    simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
    ring
  rw [h, norm_mul, AddChar.norm_apply, one_mul]

omit [NeZero q] in
/-- Each deleted left endpoint and each deleted right endpoint destroys at most
one representation of a fixed target sum in a pair of cells. -/
theorem pairCount_delete (A B E F : Finset (ZMod q)) (t : ZMod q) :
    pairCount A B t ≤ pairCount (A \ E) (B \ F) t + E.card + F.card := by
  classical
  let K := (A \ E).filter (fun a => t-a ∈ B \ F)
  let D := F.image (fun b => t-b)
  have hsub : (A.filter fun a => t-a ∈ B) ⊆ (K ∪ E) ∪ D := by
    intro a ha
    obtain ⟨haA,hbB⟩ := mem_filter.mp ha
    by_cases he : a ∈ E
    · exact mem_union_left _ (mem_union_right _ he)
    by_cases hf : t-a ∈ F
    · exact mem_union_right _ (mem_image.mpr ⟨t-a,hf,by simp⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨haA,he⟩, mem_sdiff.mpr ⟨hbB,hf⟩⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le K E
  have hd : D.card ≤ F.card := card_image_le
  change _ ≤ K.card + E.card + F.card
  unfold pairCount
  omega

/-- After pruning at most δ²L/16 exceptional residues per cell, each retained
midpoint still has a pair of retained endpoints. -/
theorem exists_pair_after_delete {L : ℕ} [NeZero L]
    {A E : Finset (ZMod (8*L))} {B F : Fin 3 → Finset (ZMod (8*L))} {δ : ℝ}
    (hδ : 0 < δ) {u : ℕ}
    (hgood : δ^2*L/2 ≤ ∑ j, (pairCount A (B j) (target L u) : ℝ))
    (hE : (E.card : ℝ) ≤ δ^2*L/16) (hF : ∀ j, ((F j).card : ℝ) ≤ δ^2*L/16) :
    ∃ j : Fin 3, ∃ a ∈ A \ E, target L u - a ∈ B j \ F j := by
  classical
  by_contra! h
  have hzero (j : Fin 3) : pairCount (A \ E) (B j \ F j) (target L u) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact h j a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hj (j : Fin 3) : (pairCount A (B j) (target L u) : ℝ) ≤ 2*(δ^2*L/16) := by
    have hk := pairCount_delete A (B j) E (F j) (target L u)
    rw [hzero, zero_add] at hk
    have hk' : (pairCount A (B j) (target L u) : ℝ) ≤ E.card + ((F j).card : ℝ) :=
      by exact_mod_cast hk
    linarith [hF j]
  have hsum := sum_le_sum (s := univ) (fun j _ => hj j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hpos : 0 < δ^2*(L : ℝ) := mul_pos (sq_pos_of_pos hδ) (by exact_mod_cast NeZero.pos L)
  linarith

/-- Place the relative natural coordinates of a cell into the cyclic window. -/
def mask (L : ℕ) (j : Fin 3) (S : Finset ℕ) : Finset (ZMod (8*L)) :=
  S.image fun x => ((j.val*L+x : ℕ) : ZMod (8*L))

private theorem mem_mask_zero {L : ℕ} [NeZero L] {S : Finset ℕ} (hS : S ⊆ range L)
    (x : ZMod (8*L)) : x ∈ mask L 0 S ↔ x.val ∈ S := by
  constructor
  · intro hx
    obtain ⟨y,hy,heq⟩ := mem_image.mp hx
    have hcast : (y : ZMod (8*L)) = x := by simpa using heq
    have hy' := mem_range.mp (hS hy)
    rw [← hcast, val_natCast_of_lt (by omega : y<8*L)]
    exact hy
  · intro hx
    exact mem_image.mpr ⟨x.val, hx, by simp⟩

private theorem mem_mask_shift {L : ℕ} [NeZero L] (S : Finset ℕ) (j : Fin 3)
    (x : ZMod (8*L)) :
    x ∈ mask L j S ↔ x - ((j.val*L : ℕ) : ZMod (8*L)) ∈ mask L 0 S := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨y,hy,?_⟩
    rw [← he]
    simp
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨y,hy,?_⟩
    have hy' : (y : ZMod (8*L)) = x - ((j.val*L : ℕ) : ZMod (8*L)) := by simpa using he
    push_cast at hy' ⊢
    linear_combination hy'

/-- The negative DFT of a translated balanced cell has the same magnitude as
an interval coefficient at the corresponding real frequency. -/
theorem balanced_mask_dft {L : ℕ} [NeZero L] {S : Finset ℕ} (hS : S ⊆ range L)
    (j : Fin 3) (p : ℝ) (k : ZMod (8*L)) :
    ‖dft (indicator (mask L j S) - model p (cell L j)) k‖ =
      ‖Erdos142FourierIncrement.coefficient (Erdos142FourierIncrement.balanced S p) L
        (-(k.val:ℝ)/(8*L : ℕ))‖ := by
  let b : ZMod (8*L) := ((j.val*L : ℕ) : ZMod (8*L))
  have hbase (z : ZMod (8*L)) :
      (indicator (mask L 0 S) z - model p (cell L 0) z) =
        Erdos142FourierIncrement.extend (Erdos142FourierIncrement.balanced S p) L z := by
    unfold model indicator Erdos142FourierIncrement.extend Erdos142FourierIncrement.balanced
    change (if z ∈ mask L 0 S then _ else _) - _ * (if z ∈ mask L 0 (range L) then _ else _) = _
    simp only [mem_mask_zero hS, mem_mask_zero (Subset.rfl : range L ⊆ range L), mem_range]
    by_cases hz : z.val < L
    · by_cases hs : z.val ∈ S <;> simp [hz,hs]
    · have hs : z.val ∉ S := fun h => hz (mem_range.mp (hS h))
      simp [hz,hs]
  have hshift : indicator (mask L j S) - model p (cell L j) =
      fun x : ZMod (8*L) =>
        Erdos142FourierIncrement.extend (Erdos142FourierIncrement.balanced S p) L (x-b) := by
    funext x
    rw [←hbase]
    simp only [Pi.sub_apply, indicator, model, show cell L j = mask L j (range L) by rfl,
      show cell L 0 = mask L 0 (range L) by rfl,
      mem_mask_shift S j x, mem_mask_shift (range L) j x, b]
  rw [hshift, norm_dft_translate, Erdos142FourierIncrement.dft_extend _ (by omega)]

/-- Total number of left-right pairs for a relative natural midpoint coordinate. -/
noncomputable def pairs (L : ℕ) (A : Finset ℕ) (B : Fin 3 → Finset ℕ) (u : ℕ) : ℝ :=
  ∑ j, (pairCount (mask L 0 A) (mask L j (B j)) (target L u) : ℝ)

/-- Pruning in the original local natural coordinates, using real-frequency
uniformity of the four unshifted masks. -/
theorem natural_prune {L : ℕ} [NeZero L] {A : Finset ℕ} {B : Fin 3 → Finset ℕ}
    {η δ p : ℝ} {r : Fin 3 → ℝ} (hA : A ⊆ range L) (hB : ∀ j, B j ⊆ range L)
    (hδ : 0 < δ) (hp : δ ≤ p) (hp₁ : p ≤ 1) (hr : ∀ j, δ ≤ r j)
    (hf : ∀ θ, ‖Erdos142FourierIncrement.coefficient (Erdos142FourierIncrement.balanced A p) L θ‖ ≤ η*L)
    (hg : ∀ j θ, ‖Erdos142FourierIncrement.coefficient (Erdos142FourierIncrement.balanced (B j) (r j)) L θ‖ ≤ η*L) :
    (((range L).filter fun u => pairs L A B u < δ^2*L/2).card : ℝ) ≤ 144*η^2*L/δ^4 := by
  apply three_neighbor_cells_prune hδ hp hp₁ hr
  · exact fun j => image_subset_image (hB j)
  · intro k
    rw [balanced_mask_dft hA]
    exact hf _
  · intro j k
    rw [balanced_mask_dft (hB j)]
    exact hg j _

private theorem card_mask_sdiff (L : ℕ) (j : Fin 3) (A U : Finset ℕ) :
    (mask L j A \ mask L j U).card ≤ (A \ U).card := by
  apply le_trans (b := (mask L j (A \ U)).card) (card_le_card ?_) card_image_le
  intro z hz
  obtain ⟨hzA,hzU⟩ := mem_sdiff.mp hz
  obtain ⟨a,ha,he⟩ := mem_image.mp hzA
  exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun hu => hzU (mem_image.mpr ⟨a,hu,he⟩)⟩,he⟩

/-- A good center admits retained endpoints in their original local coordinates.
The equality is an ordinary natural-number midpoint equation with the right-cell offset. -/
theorem natural_retained_pair {L : ℕ} [NeZero L] {A U : Finset ℕ}
    {B V : Fin 3 → Finset ℕ} {δ : ℝ} {u : ℕ} (hu : u < L) (hδ : 0 < δ)
    (hU : U ⊆ range L) (hV : ∀ j, V j ⊆ range L)
    (hgood : δ^2*L/2 ≤ pairs L A B u)
    (hE : ((A \ U).card : ℝ) ≤ δ^2*L/16)
    (hF : ∀ j, (((B j) \ (V j)).card : ℝ) ≤ δ^2*L/16) :
    ∃ l ∈ U, ∃ j : Fin 3, ∃ r ∈ V j, l + j.val*L + r = L+2*u := by
  let E := mask L 0 A \ mask L 0 U
  let F (j : Fin 3) := mask L j (B j) \ mask L j (V j)
  have he : (E.card : ℝ) ≤ δ^2*L/16 :=
    (by exact_mod_cast card_mask_sdiff L 0 A U : (E.card : ℝ) ≤ (A \ U).card).trans hE
  have hf (j : Fin 3) : ((F j).card : ℝ) ≤ δ^2*L/16 :=
    (by exact_mod_cast card_mask_sdiff L j (B j) (V j) :
      ((F j).card : ℝ) ≤ (B j \ V j).card).trans (hF j)
  obtain ⟨j,a,ha,hb⟩ := exists_pair_after_delete hδ hgood he hf
  have ha' : a ∈ mask L 0 U := by
    by_contra h; exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hb' : target L u - a ∈ mask L j (V j) := by
    by_contra h; exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,h⟩)
  obtain ⟨l,hl,hlcast⟩ := mem_image.mp ha'
  obtain ⟨r,hr,hrcast⟩ := mem_image.mp hb'
  have ha'' : (l : ZMod (8*L)) = a := by simpa using hlcast
  have hcast : ((l+j.val*L+r : ℕ) : ZMod (8*L)) = target L u := by
    rw [show l+j.val*L+r=l+(j.val*L+r) by omega, Nat.cast_add, hrcast, ha'']
    abel
  have hj := Nat.mul_le_mul_right L (show j.val ≤ 2 by omega)
  have hl' := mem_range.mp (hU hl)
  have hr' := mem_range.mp (hV j hr)
  have hv := congrArg ZMod.val hcast
  change (((l+j.val*L+r : ℕ) : ZMod (8*L))).val = (((L+2*u : ℕ) : ZMod (8*L))).val at hv
  rw [val_natCast_of_lt (by omega : l+j.val*L+r < 8*L),
    val_natCast_of_lt (by omega : L+2*u<8*L)] at hv
  exact ⟨l,hl,j,r,hr,hv⟩

end Erdos142FourierPairs
