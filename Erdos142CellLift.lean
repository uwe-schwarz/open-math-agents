import Erdos142CoarseHeight

/-! Turning local digit-pair witnesses into actual midpoint steps in an integer interval. -/

open Finset Erdos142CoarseBarrier Erdos142CoarseHeight Erdos142MidpointHoles

namespace Erdos142CellLift

theorem radius_in_interval {bad : Finset ℤ} {M : ℕ} {i : ℤ}
    (hM : 100 ≤ M) (hbad : 1000*bad.card ≤ M) (lo : (M:ℤ) ≤ 4*i) (hi : 4*i ≤ 3*M) :
    0 ≤ i-(radius bad i:ℤ) ∧ i+(radius bad i:ℤ)+1 < M := by
  have hr := radius_le bad i
  omega

private theorem compatible_indices {i j x : ℤ} {L : ℕ} (hi : x ∈ cell 0 L i)
    (hj : x ∈ cell 0 L j) : i=j := by
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  simp only [zero_add] at il iu jl ju
  have hL : (0:ℤ) ≤ L := by positivity
  rcases lt_trichotomy i j with h|h|h
  · have ht := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hL
    linarith
  · exact h
  · have ht := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hL
    linarith

/-- Here `U i` consists of the offsets that survive Fourier pruning in cell `i`.
The local sum equation uses one left cell and three adjacent right cells. -/
theorem mask_height {M L : ℕ} {bad carrier : Finset ℤ} (U : ℤ → Finset ℕ)
    (hM : 100 ≤ M) (hL : 0 < L) (hbad : 1000*bad.card ≤ M)
    (hbox : ∀ i, U i ⊆ range L)
    (hne : ∀ i : ℤ, 0 ≤ i → i < M → i ∉ bad → (U i).Nonempty)
    (hcarrier : ∀ i : ℤ, 0 ≤ i → i < M → i ∉ bad → ∀ u ∈ U i, i*(L:ℤ)+u ∈ carrier)
    (hpairs : ∀ i : ℤ, (M:ℤ) ≤ 4*i → 4*i ≤ 3*M → i ∉ bad → ∀ u ∈ U i,
      let d := radius bad i
      ∃ l ∈ U (i-d), ∃ j : Fin 3, ∃ r ∈ U (i+d-1+j.val),
        l+j.val*L+r=L+2*u)
    {F : ℤ → ℝ} {H : ℝ} (hF : ∀ x ∈ carrier, 0 ≤ F x ∧ F x ≤ H)
    (hgap : ∀ x ∈ carrier, ∀ h : ℕ, 0 < h → x-h ∈ carrier → x+h ∈ carrier →
      1 ≤ secondDiff F x h) : (M:ℝ)^2 ≤ 8000*H := by
  classical
  let I := Ico (0:ℤ) M \ bad
  let T := I.biUnion (fun i => (U i).image (fun u : ℕ => i*(L:ℤ)+(u:ℤ)))
  have pack {i : ℤ} (h₁ : 0 ≤ i) (h₂ : i < M) (hg : i ∉ bad) {u : ℕ} (hu : u ∈ U i) :
      i*(L:ℤ)+u ∈ T := mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_Ico.mpr ⟨h₁,h₂⟩,hg⟩,
        mem_image.mpr ⟨u,hu,rfl⟩⟩
  have unpack {x : ℤ} (hx : x ∈ T) :
      ∃ i ∈ I, ∃ u ∈ U i, x=i*(L:ℤ)+u := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact ⟨i,hi,u,hu,rfl⟩
  have in_cell {i : ℤ} {u : ℕ} (hu : u ∈ U i) : i*(L:ℤ)+u ∈ cell 0 L i := by
    have h := mem_range.mp (hbox i hu)
    apply mem_Ico.mpr
    simp only [zero_add]
    omega
  have sub : T⊆carrier := by
    intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := unpack hx
    obtain ⟨hr,hg⟩ := mem_sdiff.mp hi
    exact hcarrier _ (mem_Ico.mp hr).1 (mem_Ico.mp hr).2 hg _ hu
  apply coarse_height (bad := bad) (T := T) hM hL hbad _ _ _ F
    (fun x hx => hF x (sub hx)) (fun x hx h hh ha hb => hgap x (sub hx) h hh (sub ha) (sub hb))
  · intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := unpack hx
    obtain ⟨hr,hg⟩ := mem_sdiff.mp hi
    exact ⟨i,(mem_Ico.mp hr).1,(mem_Ico.mp hr).2,hg,in_cell hu⟩
  · let J := Ico ((M:ℤ)/2) ((M:ℤ)/2 + (M:ℤ)/32 + 1)
    have hj : ¬J⊆bad := by
      intro h
      have h' := card_le_card h
      simp [J,Int.card_Ico] at h'
      omega
    obtain ⟨i,hi,hg⟩ := Set.not_subset.mp (show ¬(J:Set ℤ)⊆(bad:Set ℤ) from hj)
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    have lo : 0 ≤ i := by omega
    have up : i < (M:ℤ) := by omega
    obtain ⟨u,hu⟩ := hne i lo up hg
    have h₁ : (7:ℤ)*M ≤ 16*i := by omega
    have h₂ : 16*(i+1) ≤ (9:ℤ)*M := by omega
    have h₁' : 7*(M:ℝ) ≤ 16*(i:ℝ) := by exact_mod_cast h₁
    have h₂' : 16*((i:ℝ)+1) ≤ 9*(M:ℝ) := by exact_mod_cast h₂
    have hu' : (u:ℝ) ≤ L := by exact_mod_cast (mem_range.mp (hbox i hu)).le
    refine ⟨_,pack lo up hg hu,abs_le.mpr ?_⟩
    push_cast
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right h₁' (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_right h₂' (Nat.cast_nonneg L),hu',(Nat.cast_nonneg u : (0:ℝ) ≤ u)]
  · intro i h₁ h₂ hg y hy hi
    obtain ⟨i',_,u,hu,rfl⟩ := unpack hy
    obtain rfl := compatible_indices hi (in_cell hu)
    let d := radius bad i
    obtain ⟨l,hl,j,r,hr,heq⟩ := hpairs i h₁ h₂ hg u hu
    obtain ⟨hd,hgood⟩ := radius_spec bad i
    obtain ⟨hlo,hhi⟩ := radius_in_interval hM hbad h₁ h₂
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    have hg' : (i+(d:ℤ)-1+j.val) ∉ bad := by
      rcases hgood with ⟨_,a,b,c⟩
      rcases hj with h|h|h <;> rw [h] <;> push_cast <;> first | simpa [d] using a | simpa [d] using b | simpa [d,show i+(radius bad i:ℤ)-1+2 = i+(radius bad i:ℤ)+1 by ring] using c
    have hl' := pack hlo (by dsimp [d] at *; omega : i-(d:ℤ) < M) hgood.1 hl
    have hr' := pack (by dsimp [d] at *; omega : 0 ≤ i+(d:ℤ)-1+j.val)
      (by dsimp [d] at *; omega : i+(d:ℤ)-1+j.val < M) hg' hr
    let step : ℤ := (d:ℤ)*L + u-l
    have hul : u < L := mem_range.mp (hbox _ hu)
    have hll : l < L := mem_range.mp (hbox _ hl)
    change 3 ≤ d at hd
    have dl : 3*(L:ℤ) ≤ (d:ℤ)*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    have spos : 0 < step := by dsimp [step]; omega
    have hs : (step.toNat:ℤ)=step := Int.toNat_of_nonneg spos.le
    have eqz : (l:ℤ)+j.val*(L:ℤ)+r = (L:ℤ)+2*u := by exact_mod_cast heq
    refine ⟨step.toNat,by omega,?_,?_,?_,?_⟩
    · change (d-1)*L ≤ step.toNat
      have ml : (((d-1)*L:ℕ):ℤ)= (d:ℤ)*L-L := by
        rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
      exact_mod_cast (show (((d-1)*L:ℕ):ℤ) ≤ step.toNat by rw [ml,hs]; dsimp [step]; omega)
    · change step.toNat ≤ (d+1)*L
      exact_mod_cast (show (step.toNat:ℤ) ≤ ((d+1)*L:ℕ) by rw [hs]; push_cast; dsimp [step]; nlinarith)
    · rw [hs]
      convert hl' using 1
      dsimp [step,d]
      ring
    · rw [hs]
      convert hr' using 1
      dsimp [step,d]
      linarith only [eqz]

end Erdos142CellLift
