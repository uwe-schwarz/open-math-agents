import Erdos142PeriodicDensity
import Mathlib.Tactic
import Mathlib.Data.Nat.Dist

/-! # Resonant columns in a periodic word with bounded progression steps

Full columns at a new step yield cyclic caps in windows of their own width.
Full columns at two distinct steps in the next shell have a common subset
free of all steps through twice the original cutoff plus one.
-/

namespace Erdos142ResonantColumns
open Finset Erdos142General.Periodic

/-- Starting sites of complete columns of height `k` and stride `h`. -/
noncomputable def starts {p : ℕ} (k h : ℕ) (A : Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact A.filter (fun x => ∀ j<k, x+((j*h:ℕ):ZMod p)∈A)

private theorem start_mem {p k h : ℕ} {A : Finset (ZMod p)} {x : ZMod p} (hx : x∈starts k h A) :
    x∈A ∧ ∀j<k,x+((j*h:ℕ):ZMod p)∈A := by simpa [starts] using hx

/-- The residues of the starts in a length-`h` window centered at `b` on the left. -/
noncomputable def footprint {p : ℕ} (k h : ℕ) [NeZero h] (A : Finset (ZMod p))
    (b : ZMod p) : Finset (ZMod h) := by
  classical
  exact univ.filter (fun r : ZMod h => b+r.val∈starts k h A)

/-- Every footprint is a full cyclic cap, even if the original period differs
from the stride and the stride exceeds the old cutoff. -/
theorem footprint_free {p k D h : ℕ} [NeZero h] (hk : 2≤k) (span : h≤2*D+1)
    {A : Finset (ZMod p)} (free : CyclicFree k D p A) (b : ZMod p) :
    CyclicFree k (h-1) h (footprint k h A b) := by
  have hp : 0<h := NeZero.pos h
  have short (a : ZMod h) (s : ℕ) (small : s<h) (old : s≤D)
      (sites : ∀j<k, a+((j*s:ℕ):ZMod h)∈footprint k h A b) : s=0 := by
    apply free (b+a.val) s old
    intro j hj
    let r := a+((j*s:ℕ):ZMod h)
    have hc : b+r.val∈starts k h A := by simpa [footprint,r] using sites j hj
    have val : r.val=(a.val+j*s)%h := by
      unfold r
      rw [←ZMod.natCast_zmod_val a,←Nat.cast_add,ZMod.val_natCast,ZMod.natCast_zmod_val]
    let l := (a.val+j*s)/h
    have bound : l<k := (Nat.div_lt_iff_lt_mul hp).mpr (by
      calc
        a.val+j*s < (j+1)*h := by
          rw [Nat.add_mul,one_mul]
          have := Nat.mul_le_mul_left j small.le
          have := ZMod.val_lt a
          omega
        _ ≤ k*h := Nat.mul_le_mul_right _ hj)
    have identity : r.val+l*h=a.val+j*s := by
      rw [val,Nat.mul_comm l h]
      exact Nat.mod_add_div _ _
    have hit := (start_mem hc).2 l bound
    rw [add_assoc,←Nat.cast_add,identity,Nat.cast_add,←add_assoc] at hit
    exact hit
  intro a s hs sites
  by_cases old : s≤D
  · exact short a s (by omega) old sites
  · let t := h-s
    have tpos : 0<t := by dsimp [t]; omega
    have sumst : s+t=h := by dsimp [t]; omega
    have st : (s:ZMod h)+(t:ZMod h)=0 := by rw [←Nat.cast_add,sumst,ZMod.natCast_self]
    have ht := short (a+(((k-1)*s:ℕ):ZMod h)) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by
      intro j hj
      have he : a+(((k-1)*s:ℕ):ZMod h)+((j*t:ℕ):ZMod h)=a+(((k-1-j)*s:ℕ):ZMod h) := by
        have split : k-1=k-1-j+j := by omega
        have hst : (t:ZMod h)=-(s:ZMod h) := by linear_combination st
        conv_lhs => rw [split]
        push_cast
        rw [hst]
        ring
      rw [he]
      exact sites _ (by omega))
    omega

/-- A cyclic `k`-cap maximum at a specified modulus. -/
noncomputable def cyclicMaximum (k h : ℕ) [NeZero h] : ℕ := by
  classical
  exact ((univ : Finset (ZMod h)).powerset.filter (CyclicFree k (h-1) h)).sup card

/-- The proportion of starts is at most the cyclic cap density at their stride. -/
theorem starts_bound {p k D h : ℕ} [NeZero h] [NeZero p] (hk : 2≤k) (span : h≤2*D+1)
    {A : Finset (ZMod p)} (free : CyclicFree k D p A) :
    h*(starts k h A).card≤p*cyclicMaximum k h := by
  classical
  have bound (b : ZMod p) : (footprint k h A b).card≤cyclicMaximum k h := by
    apply le_sup (f:=card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),footprint_free hk span free b⟩
  have shift (r : ZMod h) : (∑ b : ZMod p, if b+r.val∈starts k h A then 1 else 0)=(starts k h A).card := by
    have he := Equiv.sum_comp (Equiv.addRight (r.val:ZMod p)) (fun b => if b∈starts k h A then 1 else (0:ℕ))
    change (∑ b : ZMod p, if b+r.val∈starts k h A then 1 else 0)=(∑ b : ZMod p, if b∈starts k h A then 1 else (0:ℕ)) at he
    simpa [sum_boole] using he
  calc
    _ = ∑ r : ZMod h, ∑ b : ZMod p, if b+r.val∈starts k h A then 1 else 0 := by
      simp_rw [shift]
      simp [ZMod.card]
    _ = ∑ b : ZMod p, (footprint k h A b).card := by rw [sum_comm]; simp [footprint,sum_boole]
    _ ≤ ∑ _ : ZMod p, cyclicMaximum k h := sum_le_sum (fun b _ => bound b)
    _ = _ := by simp [ZMod.card]

private theorem lower {p k D : ℕ} (hp : 0<p) {A : Finset (ZMod p)} (free : CyclicFree k D p A) :
    (A.card:ℝ)/p≤rho k D := by
  have bounded : BddAbove {x : ℝ | ∃ (q : ℕ) (_ : 0<q) (T : Finset (ZMod q)),
      CyclicFree k D q T ∧ x=(T.card:ℝ)/q} := by
    refine ⟨1,?_⟩
    rintro x ⟨q,hq,T,_,rfl⟩
    let _ : NeZero q := ⟨hq.ne'⟩
    apply (div_le_one (by exact_mod_cast hq)).mpr
    exact_mod_cast (by simpa [ZMod.card] using T.card_le_univ : T.card≤q)
  exact le_csSup bounded ⟨p,hp,A,free,rfl⟩

/-- A downward jump of the periodic density forces complete columns whose
residues give a cyclic cap of at least the jump density. -/
theorem cutoff_jump {k h : ℕ} [NeZero h] (hk : 2≤k) :
    rho k (h-1)≤rho k h+(cyclicMaximum k h:ℝ)/h := by
  have hp : 0<h := NeZero.pos h
  apply csSup_le
  · exact ⟨0,1,by decide,∅,by intro a s _ terms; exact (notMem_empty _ (terms 0 (by omega))).elim,by simp⟩
  · rintro x ⟨p,hp',A,free,rfl⟩
    let _ : NeZero p := ⟨hp'.ne'⟩
    let C := starts k h A
    have sub : C⊆A := fun _ ha => (start_mem ha).1
    have safe : CyclicFree k h p (A\C) := by
      intro a s hs terms
      by_cases same : s=h
      · subst s
        have base : a∈A\C := by simpa using terms 0 (by omega)
        apply False.elim ((mem_sdiff.mp base).2 ?_)
        exact mem_filter.mpr ⟨(mem_sdiff.mp base).1,fun j hj => (mem_sdiff.mp (terms j hj)).1⟩
      · exact free a s (by omega) (fun j hj => (mem_sdiff.mp (terms j hj)).1)
    have bound := starts_bound (h:=h) hk (by omega) free
    have cc := card_sdiff_add_card_eq_card sub
    have frac : (C.card:ℝ)/p ≤ (cyclicMaximum k h:ℝ)/h := by
      apply (div_le_div_iff₀ (by exact_mod_cast hp') (by exact_mod_cast hp)).mpr
      exact_mod_cast (by simpa [C,mul_comm] using bound : C.card*h≤cyclicMaximum k h*p)
    have eq : (A.card:ℝ)/p=((A\C).card:ℝ)/p+(C.card:ℝ)/p := by rw [←add_div,←Nat.cast_add,cc]
    rw [eq]
    exact add_le_add (lower hp' safe) frac

/-- Anti-diagonal sites in a rectangle of complete columns give a forbidden
progression at the difference of the two strides. -/
theorem antidiagonal {p k D h g : ℕ} (hk : 0<k) {A : Finset (ZMod p)}
    (free : CyclicFree k D p A) (distinct : g≠h) (gap : Nat.dist g h≤D) (x : ZMod p) :
    ¬∀j<k, x+((j*g:ℕ):ZMod p)∈starts k h A := by
  intro sites
  by_cases dir : h≤g
  · let s := g-h
    have add : h+s=g := by dsimp [s]; omega
    have zero := free (x+(((k-1)*h:ℕ):ZMod p)) s (by simpa [s,Nat.dist_eq_sub_of_le_right dir] using gap) (by
      intro j hj
      have hit := (start_mem (sites j hj)).2 (k-1-j) (by omega)
      have eq : j*g+(k-1-j)*h=(k-1)*h+j*s := by
        conv_lhs => rw [←add]
        have id : k-1-j+j=k-1 := by omega
        nlinarith [congrArg (fun t : ℕ => t*h) id]
      simpa only [add_assoc,←Nat.cast_add,eq] using hit)
    omega
  · let s := h-g
    have add : g+s=h := by dsimp [s]; omega
    have le : g≤h := by omega
    have zero := free (x+(((k-1)*g:ℕ):ZMod p)) s (by simpa [s,Nat.dist_eq_sub_of_le le] using gap) (by
      intro j hj
      have hit := (start_mem (sites (k-1-j) (by omega))).2 j hj
      have eq : (k-1-j)*g+j*h=(k-1)*g+j*s := by
        conv_lhs => rw [←add]
        have id : k-1-j+j=k-1 := by omega
        nlinarith [congrArg (fun t : ℕ => t*g) id]
      simpa only [add_assoc,←Nat.cast_add,eq] using hit)
    omega

/-- Two distinct shell strides on the same starting sites remove every new
step, regardless of their individual modular resonances. -/
theorem two_strides {p k D h g : ℕ} (hk : 0<k) {A : Finset (ZMod p)} (free : CyclicFree k D p A)
    (hlo : D<h) (hhi : h≤2*D+1) (glo : D<g) (ghi : g≤2*D+1) (ne : h≠g) :
    CyclicFree k (2*D+1) p (starts k h A ∩ starts k g A) := by
  intro x s hs sites
  by_cases old : s≤D
  · exact free x s old (fun j hj => (start_mem (mem_inter.mp (sites j hj)).1).1)
  · by_cases eq : s=h
    · subst s
      exact False.elim (antidiagonal hk free ne (by rw [Nat.dist]; omega) x (fun j hj => (mem_inter.mp (sites j hj)).2))
    · exact False.elim (antidiagonal hk free eq (by rw [Nat.dist]; omega) x (fun j hj => (mem_inter.mp (sites j hj)).1))

/-- A family of shell strides can depend on the site. It suffices that each
retained site misses at most `e` of the possible columns, provided any `k`
such exception lists leave two common strides. -/
theorem many_strides {p k D e : ℕ} (hk : 0<k) {A T : Finset (ZMod p)}
    (free : CyclicFree k D p A) (sub : T⊆A) (H : Finset ℕ)
    (shell : ∀h∈H, D<h ∧ h≤2*D+1) (large : k*e+1<H.card)
    (votes : ∀x∈T, (H.filter (fun h => x∉starts k h A)).card≤e) :
    CyclicFree k (2*D+1) p T := by
  classical
  intro x g hi terms
  by_cases old : g≤D
  · exact free x g old (fun j hj => sub (terms j hj))
  · let miss (j : ℕ) := H.filter (fun h => x+((j*g:ℕ):ZMod p)∉starts k h A)
    let U := (range k).biUnion miss
    have small : U.card≤k*e := calc
      _ ≤ ∑j∈range k,(miss j).card := card_biUnion_le
      _ ≤ ∑_j∈range k,e := sum_le_sum (fun j hj => votes _ (terms j (mem_range.mp hj)))
      _ = _ := by simp
    have remain := card_le_card_sdiff_add_card (s:=H) (t:=U)
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<(H\U).card by omega)
    have common (h : ℕ) (hh : h∈H\U) : ∀j<k,x+((j*g:ℕ):ZMod p)∈starts k h A := by
      intro j hj
      by_contra bad
      exact (mem_sdiff.mp hh).2 (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨(mem_sdiff.mp hh).1,bad⟩⟩)
    have no (h : ℕ) (hh : h∈H\U) (hg : g≠h) : False := by
      obtain ⟨lo,hi'⟩ := shell _ (mem_sdiff.mp hh).1
      exact antidiagonal hk free hg (by rw [Nat.dist]; omega) x (common h hh)
    by_cases eq : g=a
    · exact (no b hb (eq ▸ ne)).elim
    · exact (no a ha eq).elim

end Erdos142ResonantColumns
