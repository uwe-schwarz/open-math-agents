import Erdos142FourierPairs
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! An interval form of Roth's Fourier density increment for three-term progressions.
A middle-half density test preserves the quadratic dependence on the density. -/

namespace Erdos142RothFourier
open Finset Erdos142FourierPairs Erdos142FourierIncrement

private theorem cast_inj {N : ℕ} {a b : ℕ} (ha : a  <  8*N) (hb : b  <  8*N)
    (h : (a : ZMod (8*N)) = b) : a = b := by
  have h' := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using h'

private theorem mask_zero (S : Finset ℕ) (N : ℕ) :
    mask N 0 S = S.image (fun t : ℕ => (t : ZMod (8*N))) := by simp [mask]

private theorem mask_size {N : ℕ} (S : Finset ℕ) (hS : S  ⊆  range N) :
    (mask N 0 S).card = S.card := by
  rw [mask_zero, card_image_of_injOn]
  intro a ha b hb he
  have ha' := mem_range.mp (hS ha)
  have hb' := mem_range.mp (hS hb)
  exact cast_inj (by omega) (by omega) he

private theorem count_free {N : ℕ} {S : Finset ℕ} (hS : S  ⊆  range N)
    (hf : ThreeAPFree (S : Set ℕ)) {m : ℕ} (hm : m  ∈  S) :
    pairCount (mask N 0 S) (mask N 0 S) ((2*m : ℕ) : ZMod (8*N))  ≤  1 := by
  rw [pairCount, mask_zero]
  apply (Finset.card_le_card (t := {(m : ZMod (8*N))}) ?_).trans (by simp)
  intro a ha
  obtain ⟨hau,hbu⟩ := mem_filter.mp ha
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hau
  obtain ⟨v,hv,hvu⟩ := mem_image.mp hbu
  have hcv : ((u+v : ℕ) : ZMod (8*N)) = ((m+m : ℕ) : ZMod (8*N)) := by
    push_cast at hvu ⊢
    linear_combination hvu
  have hu' := mem_range.mp (hS hu)
  have hm' := mem_range.mp (hS hm)
  have hv' := mem_range.mp (hS hv)
  have he := cast_inj (by omega) (by omega) hcv
  simp [hf hu hm hv he]

private theorem count_interval {N H m : ℕ} (hN : 4*H=N) (hm : H ≤ m) (hm' : m < 3*H) :
    H  ≤  pairCount (cell N 0) (cell N 0) ((2*m : ℕ) : ZMod (8*N)) := by
  let f (i : ℕ) := ((m+i : ℕ) : ZMod (8*N))
  have inj : Set.InjOn f (range H) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := cast_inj (by omega : m+i < 8*N) (by omega : m+j < 8*N) hij
    omega
  have hc : cell N 0 = (range N).image (fun t : ℕ => (t : ZMod (8*N))) := by simp [cell]
  rw [pairCount, hc, ←card_range H, ←card_image_of_injOn inj]
  apply card_le_card
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hi' := mem_range.mp hi
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨m+i, mem_range.mpr (by omega), rfl⟩, ?_⟩
  refine mem_image.mpr ⟨m-i, mem_range.mpr (by omega), ?_⟩
  change ((m-i : ℕ) : ZMod (8*N)) = ((2*m : ℕ) : ZMod (8*N)) - ((m+i : ℕ) : ZMod (8*N))
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add, show m-i+(m+i)=2*m by omega]

/-- A progression-free interval set dense in its middle half has a large balanced Fourier
coefficient at a real frequency. All constants use the unnormalized interval transform. -/
theorem central_coefficient {N H : ℕ} (hN : 4*H=N) (S : Finset ℕ) (hS : S ⊆ range N)
    (hf : ThreeAPFree (S : Set ℕ)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hd : p*N=S.card) (hlarge : 2 ≤ p^2*H)
    (hcentral : p*H  ≤  (S.filter (fun m => H ≤ m ∧ m < 3*H)).card) :
    ∃ θ : ℝ, p^2/64*N  ≤  ‖coefficient (balanced S p) N θ‖ := by
  classical
  have hH : 0 < H := by by_contra! h; norm_num [show H=0 by omega] at hlarge
  let : NeZero N := ⟨by omega⟩
  let C := S.filter (fun m => H ≤ m ∧ m < 3*H)
  let D := C.image (fun m => ((2*m : ℕ) : ZMod (8*N)))
  let A := mask N 0 S
  let I := cell N 0
  let err := conv (indicator A) (indicator A) - conv (model p I) (model p I)
  have hDC : D.card = C.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have hx' := (mem_filter.mp (show x ∈ C from hx)).2
    have hy' := (mem_filter.mp (show y ∈ C from hy)).2
    have := cast_inj (by omega : 2*x < 8*N) (by omega : 2*y < 8*N) he
    omega
  have hA : A.card=S.card := mask_size S hS
  have hI : I.card=N := (mask_size (range N) Subset.rfl).trans (card_range _)
  have hbad (t) (ht : t ∈ D) : p^2*H/2  ≤  ‖err t‖ := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨hmS,hm₁,hm₂⟩ := mem_filter.mp hm
    let u := ((2*m : ℕ) : ZMod (8*N))
    have ha : (pairCount A A u : ℝ)  ≤  1 := by exact_mod_cast count_free hS hf hmS
    have hi : (H:ℝ)  ≤  pairCount I I u := by exact_mod_cast count_interval hN hm₁ hm₂
    change _  ≤  ‖(conv (indicator A) (indicator A) u - conv (model p I) (model p I) u)‖
    rw [conv_indicator,conv_model]
    have he : ((pairCount A A u : ℂ) - (↑(p*p):ℂ) * ↑(pairCount I I u)) =
        ((↑(pairCount A A u) - p*p*↑(pairCount I I u) : ℝ):ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact (show p^2*H/2  ≤  -(↑(pairCount A A u) - p*p*↑(pairCount I I u)) by
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg p)]).trans (neg_le_abs _)
  have hlo := exceptional_energy (err := err) (by positivity : 0 ≤ p^2*H/2) hbad
  rw [hDC] at hlo
  have hmin := (mul_le_mul_of_nonneg_right hcentral (sq_nonneg (p^2*(H:ℝ)/2))).trans hlo
  by_contra! h
  have huni (k : ZMod (8*N)) : ‖ZMod.dft (indicator A - model p I) k‖  ≤  p^2/64*N := by
    rw [show ‖ZMod.dft (indicator A - model p I) k‖ = _ from balanced_mask_dft hS 0 p k]
    exact (h _).le
  have hEA : energy (indicator A)  ≤  p*N := by rw [energy_indicator,hA,←hd]
  have hEI : energy (model p I)  ≤  p*N := by
    rw [energy_model,hI]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hp.le) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hup := energy_pair_error huni huni hEA hEI
  change energy err  ≤  _ at hup
  have hNR : (N:ℝ)=4*H := by exact_mod_cast hN.symm
  have hhR : 0 < (H:ℝ) := by exact_mod_cast hH
  rw [hNR] at hup
  nlinarith only [hmin,hup,show 0 < p^5*(H:ℝ)^3 by positivity]

/-- Subadditivity on equal length blocks. -/
theorem blocks_le (k M : ℕ) : rothNumberNat (k*M) ≤ k*rothNumberNat M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

private theorem interval_card {S : Finset ℕ} (hf : ThreeAPFree (S : Set ℕ)) (a H : ℕ) :
    (S ∩ Ico a (a+H)).card ≤ rothNumberNat H := by
  have hs : ThreeAPFree ((S ∩ Ico a (a+H) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz he
    exact hf (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 he
  have hh := hs.le_addRothNumber (inter_subset_right : S ∩ Ico a (a+H) ⊆ Ico a (a+H))
  rwa [addRothNumber_Ico, Nat.add_sub_cancel_left] at hh

private theorem edge_card {S : Finset ℕ} {H N : ℕ} (hN : 4*H=N) (hS : S ⊆ range N)
    (hf : ThreeAPFree (S : Set ℕ)) :
    S.card ≤ 2*rothNumberNat H + (S.filter (fun m => H ≤ m ∧ m < 3*H)).card := by
  let C := S.filter (fun m => H ≤ m ∧ m < 3*H)
  let A := S ∩ Ico 0 (0+H)
  let B := S ∩ Ico (3*H) (3*H+H)
  have sub : S ⊆ (A ∪ B) ∪ C := by
    intro m hm
    have hn := mem_range.mp (hS hm)
    simp [A,B,C,hm]
    omega
  have h := (card_le_card sub).trans (card_union_le (A∪B) C)
  have hab := card_union_le A B
  have ha : A.card ≤ rothNumberNat H := interval_card hf 0 H
  have hb : B.card ≤ rothNumberNat H := interval_card hf (3*H) H
  change _ ≤ _ + C.card
  omega

private theorem slice_le {S : Finset ℕ} (hf : ThreeAPFree (S : Set ℕ)) {q : ℕ} (hq : 0<q)
    (a t : ℕ) : ((range t).filter (fun i => a+i*q ∈ S)).card ≤ rothNumberNat t := by
  let C := (range t).filter (fun i => a+i*q ∈ S)
  have hC : ThreeAPFree (C : Set ℕ) := by
    intro x hx y hy z hz he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    have he' : a+x*q+(a+z*q) = a+y*q+(a+y*q) := by
      calc
        _ = (a+a)+(x+z)*q := by ring
        _ = (a+a)+(y+y)*q := by rw [he]
        _ = _ := by ring
    have hh := hf hx' hy' hz' he'
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hh)
  exact hC.le_addRothNumber (filter_subset _ _)

/-- One unrestricted Roth recurrence on fourth-power scales. -/
theorem roth_increment {M : ℕ} (hM : 0<M) (hdiv : 4 ∣ M) {p : ℝ}
    (hp : 0<p) (hd : p*(M:ℝ)^4=rothNumberNat (M^4)) (hscale : 6400 ≤ p^2*M) :
    (p+p^2/256)*M ≤ rothNumberNat M := by
  obtain ⟨j,hj⟩ := hdiv
  let K := j*M^2
  let H := K*M
  have hN : 4*H=M^4 := by dsimp [H,K]; rw [hj]; ring
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hHR : 4*(H:ℝ)=(M:ℝ)^4 := by exact_mod_cast hN
  have hj0 : 0<j := by omega
  have hHM : M ≤ H := Nat.le_mul_of_pos_left _ (Nat.mul_pos hj0 (pow_pos hM _))
  have hin : (M:ℝ) ≤ H := by exact_mod_cast hHM
  have hbig : 2 ≤ p^2*H := by
    nlinarith [mul_le_mul_of_nonneg_left hin (sq_nonneg p)]
  obtain ⟨S,hS,hcard,hf⟩ := rothNumberNat_spec (M^4)
  have hdN : p*(↑(M^4 : ℕ):ℝ)=S.card := by simpa [hcard] using hd
  have hp1 : p≤1 := by
    have hle : (rothNumberNat (M^4):ℝ) ≤ (M:ℝ)^4 := by exact_mod_cast rothNumberNat_le (M^4)
    exact le_of_mul_le_mul_right (by linarith : p*(M:ℝ)^4 ≤ 1*(M:ℝ)^4) (pow_pos hMR _)
  by_cases hmid : p*H ≤ (S.filter (fun m => H ≤ m ∧ m < 3*H)).card
  · obtain ⟨θ,hθ⟩ := central_coefficient hN S hS hf hp hp1 hdN hbig hmid
    have hη1 : p^2/64≤1 := by nlinarith [mul_le_mul_of_nonneg_left hp1 hp.le]
    have htQ : 100*(M:ℝ) ≤ p^2/64*(↑(M^2 : ℕ):ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hscale hMR.le]
    obtain ⟨a,q,hq,_,_,hi⟩ := density_increment S hS (by positivity : 0<p^2/64) hη1
      (pow_pos hM 2) (by ring_nf; rfl : M^2*M^2 ≤ M^4) hM htQ hdN hθ
    have hh : (((range M).filter (fun i => a+i*q ∈ S)).card:ℝ) ≤ rothNumberNat M := by
      exact_mod_cast slice_le hf hq a M
    linarith
  · have hE := edge_card hN hS hf
    have hK := blocks_le K M
    have hE' : (S.card:ℝ) ≤ 2*rothNumberNat H + (S.filter (fun m => H ≤ m ∧ m < 3*H)).card := by
      exact_mod_cast hE
    have hK' : (rothNumberNat H:ℝ) ≤ (K:ℝ)*rothNumberNat M := by exact_mod_cast hK
    have hKS : (H:ℝ)=(K:ℝ)*M := by exact_mod_cast (rfl : H=K*M)
    have hposK : 0<(K:ℝ) := by exact_mod_cast Nat.mul_pos hj0 (pow_pos hM 2)
    have h3 : 3*p*(H:ℝ) ≤ 2*(K:ℝ)*rothNumberNat M := by
      push_cast at hdN
      rw [←hHR] at hdN
      linarith
    rw [hKS] at h3
    have h3' : (3*p/2)*M ≤ rothNumberNat M := by
      apply le_of_mul_le_mul_left (a := (K:ℝ)) _ hposK
      nlinarith only [h3]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hp.le) hMR.le,
      mul_pos hp hMR]

end Erdos142RothFourier
