import Mathlib.Tactic

/-!
# Packing finite sets with no arithmetic progression of length k

In a union of two intervals separated by a gap of length g, a progression that
meets both intervals has step greater than g. An interval of width at most g
can then contain only its first term. The remaining k−1 terms need an interval
of width greater than (k−2)g.
-/

namespace Erdos142General

open Finset Filter

/-- A progression of length k in S has zero common difference. -/
def APFree (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, (∀ j < k, a+j*d ∈ S) → d = 0

/-- Largest size of a k-term-progression-free subset of [0,N). -/
noncomputable def r (k N : ℕ) : ℕ := by
  classical
  exact ((range N).powerset.filter (APFree k)).sup Finset.card

theorem le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (hf : APFree k S) :
    S.card ≤ r k N := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS,hf⟩)

theorem r_spec {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range N ∧ APFree k S ∧ S.card = r k N := by
  classical
  let sets := (range N).powerset.filter (APFree k)
  have he : APFree k ∅ := by
    intro a d hd
    exact (notMem_empty _ (hd 0 hk)).elim
  have hn : sets.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨S,hS,hmax⟩ := sets.exists_max_image Finset.card hn
  obtain ⟨hs,hf⟩ := mem_filter.mp hS
  exact ⟨S,mem_powerset.mp hs,hf,le_antisymm (le_sup (f := Finset.card) hS) (Finset.sup_le hmax)⟩

theorem r_mono (k : ℕ) : Monotone (r k) := by
  classical
  intro m n hmn
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub,hf⟩ := mem_filter.mp hA
  exact le_r ((mem_powerset.mp hsub).trans (range_mono hmn)) hf

theorem r_add_le (k u v : ℕ) (hk : 0 < k) :
    r k (u+v) ≤ r k u + r k v := by
  obtain ⟨S,hS,hf,hsize⟩ := r_spec hk (u+v)
  let A := S.filter (· < u)
  let B := (range v).filter (fun x => u+x ∈ S)
  have hA : A.card ≤ r k u := le_r
    (fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
    (fun a d h => hf a d (fun j hj => (mem_filter.mp (h j hj)).1))
  have hB : B.card ≤ r k v := le_r (fun _ hx => (mem_filter.mp hx).1) (by
    intro a d h
    apply hf (u+a) d
    exact fun j hj => by simpa [Nat.add_assoc] using (mem_filter.mp (h j hj)).2)
  have hcov : S ⊆ A ∪ B.image (fun x => u+x) := by
    intro x hx
    by_cases hl : x < u
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · apply mem_union_right
      apply mem_image.mpr
      have heq : u+(x-u) = x := by omega
      have hn := mem_range.mp (hS hx)
      exact ⟨x-u,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [heq] using hx⟩,heq⟩
  calc
    r k (u+v) = S.card := hsize.symm
    _ ≤ _ := card_le_card hcov
    _ ≤ A.card + (B.image (fun x => u+x)).card := card_union_le _ _
    _ ≤ r k u + r k v := Nat.add_le_add hA (card_image_le.trans hB)

/-- Arbitrary extremizers of widths u and v fit with a gap of length g. -/
theorem r_pack {k : ℕ} (hk : 3 ≤ k) (u v g : ℕ) (hu : u ≤ g)
    (hv : v ≤ (k-2)*g) : r k u + r k v ≤ r k (u+v+g) := by
  obtain ⟨A,hA,ha,cardA⟩ := r_spec (by omega : 0 < k) u
  obtain ⟨B,hB,hb,cardB⟩ := r_spec (by omega : 0 < k) v
  let C := B.image (fun x => u+g+x)
  have low {x} (hx : x ∈ A) : x < u := mem_range.mp (hA hx)
  have high {x} (hx : x ∈ C) : u+g ≤ x ∧ x < u+g+v := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hB hz)
    omega
  have disj : Disjoint A C := disjoint_left.mpr (fun x hx hy => by
    have := low hx; have := high hy; omega)
  have free : APFree k (A ∪ C) := by
    intro a d h
    have casesAt (j : ℕ) (hj : j < k) := mem_union.mp (h j hj)
    by_cases hstart : u+g ≤ a
    · apply hb (a-(u+g)) d
      intro j hj
      rcases casesAt j hj with hlow | hhigh
      · have := low hlow; omega
      · obtain ⟨z,hz,heq⟩ := mem_image.mp hhigh
        have : a-(u+g)+j*d = z := by omega
        rwa [this]
    · have ha₀ : a ∈ A := by
        rcases casesAt 0 (by omega) with hlow | hhigh
        · simpa using hlow
        · have h' := high hhigh; simp at h'; omega
      by_cases hstep : d ≤ g
      · apply ha a d
        intro j hj
        induction j with
        | zero => simpa using ha₀
        | succ j ih =>
          rcases casesAt (j+1) hj with hlow | hhigh
          · exact hlow
          · have hx := low (ih (by omega))
            have hy := high hhigh
            rw [Nat.succ_mul] at hy
            omega
      · have h₁ : u+g ≤ a+d := by
          rcases casesAt 1 (by omega) with hlow | hhigh
          · have := low hlow; simp at this; omega
          · simpa using (high hhigh).1
        have hlast : a+(k-1)*d < u+g+v := by
          rcases casesAt (k-1) (by omega) with hlow | hhigh
          · have := low hlow; omega
          · exact (high hhigh).2
        have hk' : k-1 = (k-2)+1 := by omega
        rw [hk', Nat.succ_mul] at hlast
        have hspan := Nat.mul_le_mul_left (k-2) (show g ≤ d by omega)
        omega
  have subset : A ∪ C ⊆ range (u+v+g) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx|hx
    · have := low hx; omega
    · have := high hx; omega
  have hcc : C.card = B.card := card_image_of_injective _ (f := fun x => u+g+x)
    (fun _ _ h => Nat.add_left_cancel h)
  simpa only [card_union_of_disjoint disj,hcc,cardA,cardB] using le_r subset free

/-- Three-term-free modular low digits can multiply a k-term-free high-digit set.
The first three low digits force the common difference to be divisible by p. -/
theorem r_modular_digits {k : ℕ} (hk : 3 ≤ k) (p : ℕ) (hp : 0 < p)
    (D : Finset ℕ) (hD : D ⊆ range p)
    (hfree : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
      (x+z)%p = (y+y)%p → x = y) (n : ℕ) :
    D.card * r k n ≤ r k (p*n) := by
  obtain ⟨B,hB,hb,cardB⟩ := r_spec (by omega : 0 < k) n
  let pack (w : ℕ × ℕ) := w.1 + p*w.2
  let S := (D ×ˢ B).image pack
  have low {x} (hx : x ∈ D) : x < p := mem_range.mp (hD hx)
  have recover {v : ℕ} (hv : v ∈ S) : v%p ∈ D ∧ v/p ∈ B := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    simpa [pack,Nat.mod_eq_of_lt (low hx),Nat.div_eq_of_lt (low hx),Nat.add_mul_div_left _ _ hp]
      using And.intro hx hy
  have freeS : APFree k S := by
    intro a d h
    have h₀ := recover (h 0 (by omega))
    have h₁ := recover (h 1 (by omega))
    have h₂ := recover (h 2 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h₀ h₁
    have he : a%p=(a+d)%p := hfree _ h₀.1 _ h₁.1 _ h₂.1 (by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      omega)
    have hd : d%p = 0 := by
      have hh := congrArg (fun x => (x+(p-a%p))%p) he
      simp only [Nat.mod_add_mod] at hh
      have ha := Nat.mod_lt a hp
      have ha' := Nat.mod_add_div a p
      have hleft : a + (p-a%p) = p*(a/p+1) := by rw [Nat.mul_succ]; omega
      have hright : a+d+(p-a%p) = d+p*(a/p+1) := by omega
      simpa [hleft,hright] using hh.symm
    have hd' : d = p*(d/p) := by simpa [hd] using (Nat.mod_add_div d p).symm
    have hquot := hb (a/p) (d/p) (by
      intro j hj
      have hf := (recover (h j hj)).2
      have hprod : j*d = p*(j*(d/p)) := by
        calc
          j*d = j*(p*(d/p)) := congrArg (j*·) hd'
          _ = _ := by ring
      rwa [hprod,Nat.add_mul_div_left _ _ hp] at hf)
    simpa only [hquot,Nat.mul_zero] using hd'
  have hsub : S ⊆ range (p*n) := by
    intro v hv
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply mem_range.mpr
    change x+p*y < p*n
    calc
      _ < p*(y+1) := by rw [Nat.mul_succ]; have := low hx; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.mp (hB hy))
  have inj : Set.InjOn pack (↑(D ×ˢ B)) := by
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw he
    obtain ⟨hx,_⟩ := mem_product.mp hxy
    obtain ⟨hz,_⟩ := mem_product.mp hzw
    change x+p*y = z+p*w at he
    have hxz : x=z := by
      simpa [Nat.mod_eq_of_lt (low hx),Nat.mod_eq_of_lt (low hz)] using congrArg (·%p) he
    exact Prod.ext hxz (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel (hxz ▸ he)))
  simpa only [S,card_image_of_injOn inj,card_product,cardB] using le_r hsub freeS

theorem r_ternary (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    2*r k n ≤ r k (3*n) := by
  have h := r_pack hk n n n le_rfl (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (show 1 ≤ k-2 by omega))
  simpa only [two_mul,show n+n+n = 3*n by omega] using h

theorem r_tendsto (k : ℕ) (hk : 3 ≤ k) : Tendsto (r k) atTop atTop := by
  have h₁ : 1 ≤ r k 1 := by
    have hf : APFree k {0} := by
      intro a d h
      have h' := h 1 (by omega)
      exact (show a=0 ∧ d=0 by simpa using h').2
    simpa using le_r (N := 1) (by decide : ({0} : Finset ℕ) ⊆ range 1) hf
  have hpow (j : ℕ) : j+1 ≤ r k (3^j) := by
    induction j with
    | zero => simpa using h₁
    | succ j ih =>
      have h := r_ternary k hk (3^j)
      rw [pow_succ']
      omega
  exact tendsto_atTop_atTop.mpr (fun j => ⟨3^j,fun n hn =>
    (Nat.le_succ j).trans ((hpow j).trans (r_mono k hn))⟩)

end Erdos142General
