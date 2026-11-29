import Erdos142GeneralPacking

/-! A near-maximal integer cap cannot match most of itself to its double
using ordinary centers in one short interval. -/
namespace Erdos142ConfinedCenters
open Finset Erdos142General
open scoped Classical

/-- The starts of two successive matched moves lose at most twice the
number of unmatched sites. -/
theorem two_moves (S X : Finset ℕ) (π : ℕ→ℕ) (domain:X⊆S)
    (image:∀x∈X,π x∈S) (inj:Set.InjOn π (↑X:Set ℕ)) :
    S.card ≤ (X.filter (fun x=>π x∈X)).card+2*(S.card-X.card) := by
  let Y := X.filter (fun x=>π x∈X)
  have left : (X\Y).card≤(S\X).card := by
    apply card_le_card_of_injOn π (fun x hx=>?_) (fun x hx y hy e=>
      inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e)
    obtain ⟨xx,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨image x xx,fun yes=>out (mem_filter.mpr ⟨xx,yes⟩)⟩
  rw [card_sdiff_of_subset (filter_subset ..),card_sdiff_of_subset domain] at left
  change X.card-Y.card≤S.card-X.card at left
  have xle := card_le_card domain
  have yle : Y.card≤X.card := card_le_card (filter_subset ..)
  change S.card≤Y.card+2*(S.card-X.card)
  omega

private theorem interval_bound {k M : ℕ} (S Y:Finset ℕ) (cap:APFree k S) (sub:Y⊆S)
    (narrow:∀x∈Y,∀y∈Y,x<y+M) : Y.card≤r k M := by
  by_cases ne:Y.Nonempty
  · let z := Y.min' ne
    have low (x:ℕ) (hx:x∈Y) : z≤x := min'_le _ _ hx
    let V := (range M).filter (fun x=>z+x∈S)
    have good : APFree k V := by
      intro a d h
      apply cap (z+a) d
      intro j hj
      simpa only [Nat.add_assoc] using (mem_filter.mp (h j hj)).2
    apply le_trans _ (le_r (filter_subset ..) good)
    apply card_le_card_of_injOn (fun x=>x-z) (fun x hx=>?_) (fun x hx y hy same=>by
      change x-z=y-z at same
      have := low x hx
      have := low y hy
      omega)
    have lo := low x hx
    have hi := narrow x hx z (min'_mem ..)
    change x-z∈V
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [Nat.add_sub_of_le lo] using sub hx⟩
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- If the mismatch 2x−π(x) is confined to width W, the two-step survivors
fit in M sites whenever N+3W≤4M. This applies to every k≥3 cap. -/
theorem double {N k W M:ℕ} (S X:Finset ℕ) (π:ℕ→ℕ) (L:ℤ)
    (fit:S⊆range N) (cap:APFree k S) (domain:X⊆S) (image:∀x∈X,π x∈S)
    (inj:Set.InjOn π (↑X:Set ℕ)) (bound:∀x∈X,L≤2*(x:ℤ)-π x ∧ 2*(x:ℤ)-π x≤L+W)
    (room:N+3*W≤4*M) : S.card≤r k M+2*(S.card-X.card) := by
  let Y := X.filter (fun x=>π x∈X)
  have span (x:ℕ) (hx:x∈Y) : 3*L≤4*(x:ℤ) ∧ 4*(x:ℤ)<3*L+N+3*W := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have p₁ := bound x h₁
    have p₂ := bound (π x) h₂
    have h₃ := mem_range.mp (fit (image _ h₂))
    omega
  have diameter (x:ℕ) (hx:x∈Y) (y:ℕ) (hy:y∈Y) : x<y+M := by
    have a := span x hx
    have b := span y hy
    omega
  exact (two_moves S X π domain image inj).trans
    (Nat.add_le_add_right (interval_bound S Y cap ((filter_subset ..).trans domain) diameter) _)

/-- For an exact extremizer, at least one quarter of the sites remain
unmatched if the interval of centers has width at most (N−12)/9. -/
theorem quarter {N k W:ℕ} (hk:3≤k) (S X:Finset ℕ) (π:ℕ→ℕ) (L:ℤ)
    (fit:S⊆range N) (cap:APFree k S) (domain:X⊆S) (image:∀x∈X,π x∈S)
    (inj:Set.InjOn π (↑X:Set ℕ)) (bound:∀x∈X,L≤2*(x:ℤ)-π x ∧ 2*(x:ℤ)-π x≤L+W)
    (width:9*W+12≤N) : 2*S.card≤r k N+4*(S.card-X.card) := by
  have surv := double S X π L fit cap domain image inj bound (M:=N/3) (by omega)
  have twice := (r_ternary k hk (N/3)).trans (r_mono k (show 3*(N/3)≤N by omega))
  omega

/-- When the modulus exceeds the combined span of the ordinary defects
and the proposed short arc, confinement modulo p unwraps to one common
ordinary interval. -/
theorem quarter_mod {N k W p:ℕ} (hk:3≤k) (S X:Finset ℕ) (π:ℕ→ℕ) (v:ℤ)
    (fit:S⊆range N) (cap:APFree k S) (domain:X⊆S) (image:∀x∈X,π x∈S)
    (inj:Set.InjOn π (↑X:Set ℕ)) (arc:∀x∈X,∃e≤W,(p:ℤ)∣2*(x:ℤ)-π x-v-e)
    (space:3*N+W≤p) (width:9*W+12≤N) : 2*S.card≤r k N+4*(S.card-X.card) := by
  by_cases ne:X.Nonempty
  · obtain ⟨x₀,h₀⟩ := ne
    obtain ⟨e₀,w₀,div₀⟩ := arc x₀ h₀
    let L := 2*(x₀:ℤ)-π x₀-e₀
    apply quarter hk S X π L fit cap domain image inj _ width
    intro x hx
    obtain ⟨e,we,div⟩ := arc x hx
    have xN := mem_range.mp (fit (domain hx))
    have x₀N := mem_range.mp (fit (domain h₀))
    have yN := mem_range.mp (fit (image _ hx))
    have y₀N := mem_range.mp (fit (image _ h₀))
    have dz := Int.eq_zero_of_abs_lt_dvd (dvd_sub div div₀) (abs_lt.mpr ⟨by omega,by omega⟩)
    dsimp [L]
    omega
  · have hX := not_nonempty_iff_eq_empty.mp ne
    simp only [hX,card_empty,Nat.sub_zero]
    omega

end Erdos142ConfinedCenters
