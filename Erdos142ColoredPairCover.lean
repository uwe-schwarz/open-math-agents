import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! A two-color difference basis in a cyclic group. The red sites are the first
`m` residues, and the blue sites are the positive multiples of `m` below `h`. -/
noncomputable section
namespace Erdos142ColoredPairCover
open Finset
open scoped Classical

/-- A translate of every unequal pair meets two different colors. -/
structure Cover (h : ℕ) where
  sites : Finset (ZMod h)
  color : ZMod h → Fin 2
  covers : ∀ a b : ZMod h, a ≠ b → ∃ t : ZMod h,
    a+t ∈ sites ∧ b+t ∈ sites ∧ color (a+t) ≠ color (b+t)

/-- Every difference is represented by a pair of occupied sites. -/
theorem Cover.card_lower {h : ℕ} [NeZero h] (K : Cover h) :
    h - 1 ≤ K.sites.card ^ 2 := by
  have sub : (univ.erase (0 : ZMod h)) ⊆
      (K.sites ×ˢ K.sites).image (fun p => p.2-p.1) := by
    intro d hd
    obtain ⟨t,ht,ht',_⟩ := K.covers 0 d (mem_erase.mp hd).1.symm
    exact mem_image.mpr ⟨(0+t,d+t),mem_product.mpr ⟨ht,ht'⟩,by simp⟩
  simpa [ZMod.card,card_product,pow_two] using (card_le_card sub).trans card_image_le

/-- The two orientations of a red-blue pair account for at most two
differences. This gives the sharp asymptotic leading constant. -/
theorem Cover.two_color_lower {h : ℕ} [NeZero h] (K : Cover h) :
    2*(h-1) ≤ K.sites.card^2 := by
  let red := K.sites.filter (fun x => K.color x=0)
  let blue := K.sites.filter (fun x => K.color x≠0)
  let pairs := (red ×ˢ blue) ∪ (blue ×ˢ red)
  have sub : univ.erase (0 : ZMod h) ⊆ pairs.image (fun p => p.2-p.1) := by
    intro d hd
    obtain ⟨t,a,b,neq⟩ := K.covers 0 d (mem_erase.mp hd).1.symm
    refine mem_image.mpr ⟨(0+t,d+t),?_,by simp⟩
    by_cases z : K.color (0+t)=0
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,z⟩,
        mem_filter.mpr ⟨b,fun bz => neq (z.trans bz.symm)⟩⟩)
    · have bz : K.color (d+t)=0 := by
        have ne := Fin.val_ne_of_ne neq
        have aa := (K.color (0+t)).isLt
        have bb := (K.color (d+t)).isLt
        have nz : (K.color (0+t)).val≠0 := by
          intro eq; exact z (Fin.ext eq)
        exact Fin.ext (by change (K.color (d+t)).val=0; omega)
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,z⟩,mem_filter.mpr ⟨b,bz⟩⟩)
  have le : h-1 ≤ red.card*blue.card+blue.card*red.card := by
    simpa [card_product,ZMod.card] using
      (card_le_card sub).trans (card_image_le.trans (card_union_le (red ×ˢ blue) (blue ×ˢ red)))
  have total : red.card+blue.card=K.sites.card := card_filter_add_card_filter_not _
  rw [←total]
  by_cases ord : red.card≤blue.card
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le ord
    rw [eq] at le ⊢
    nlinarith
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ord)
    rw [eq] at le ⊢
    nlinarith

/-- The red interval and the blue mesh use at most `2*m` sites. -/
theorem cover_at_scale {h m : ℕ} (mp : 0 < m) (space : 2*m ≤ h) (top : h/2 < m^2) :
    ∃ K : Cover h, K.sites.card ≤ 2*m := by
  have hn : 0 < h := by omega
  let : NeZero h := ⟨hn.ne'⟩
  let red := (range m).image (fun r : ℕ => (r : ZMod h))
  let blue := ((range m).filter (fun i => m*(i+1)<h)).image
    (fun i : ℕ => ((m*(i+1) : ℕ) : ZMod h))
  let sites := red ∪ blue
  let color (x : ZMod h) : Fin 2 := if x.val < m then 0 else 1
  have oriented (x y : ZMod h) (xy : x≠y) (short : (y-x).val ≤ h/2) :
      ∃ t : ZMod h, x+t ∈ sites ∧ y+t ∈ sites ∧ color (x+t) ≠ color (y+t) := by
    let d := (y-x).val
    have dn : 0<d := by
      have nz : y-x≠0 := sub_ne_zero.mpr xy.symm
      have : (y-x).val≠0 := by simpa using nz
      exact Nat.pos_of_ne_zero this
    let i := (d-1)/m
    let r := m-1-(d-1)%m
    let b := m*(i+1)
    have rem := Nat.mod_lt (d-1) mp
    have hr : r < m := by dsimp [r]; omega
    have eq : d+r=b := by
      have e := Nat.mod_add_div (d-1) m
      dsimp [b,i,r]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have bright : m≤b := by dsimp [b]; rw [Nat.mul_add,Nat.mul_one]; omega
    have bound : b<h := by change d≤_ at short; omega
    have ilt : i<m := by
      apply (Nat.div_lt_iff_lt_mul mp).2
      change d≤h/2 at short
      rw [pow_two] at top
      omega
    let t := (r : ZMod h)-x
    have xr : x+t=(r : ZMod h) := by dsimp [t]; abel
    have yb : y+t=(b : ZMod h) := by
      have e := congrArg (fun j : ℕ => (j : ZMod h)) eq
      have val : (d : ZMod h)=y-x := ZMod.natCast_zmod_val _
      push_cast at e
      rw [val] at e
      dsimp [t]
      linear_combination e
    refine ⟨t,?_,?_,?_⟩
    · rw [xr]; exact mem_union_left _ (mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩)
    · rw [yb]; exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ilt,bound⟩,rfl⟩)
    · rw [xr,yb]
      simp [color,ZMod.val_natCast_of_lt (hr.trans_le (by omega : m≤h)),
        ZMod.val_natCast_of_lt bound,hr,not_lt.mpr bright]
  refine ⟨⟨sites,color,?_⟩,?_⟩
  · intro x y xy
    by_cases short : (y-x).val ≤ h/2
    · exact oriented x y xy short
    · have : NeZero (y-x) := ⟨sub_ne_zero.mpr xy.symm⟩
      have rev : (x-y).val ≤ h/2 := by
        rw [← neg_sub, ZMod.val_neg_of_ne_zero]
        omega
      obtain ⟨t,a,b,diff⟩ := oriented y x xy.symm rev
      exact ⟨t,b,a,diff.symm⟩
  · have rcard : red.card ≤ m := card_image_le.trans_eq (card_range m)
    have bcard : blue.card ≤ m := card_image_le.trans ((card_filter_le ..).trans_eq (card_range m))
    exact (card_union_le ..).trans (by omega)

/-- Rounding the square root of half the group order gives a cover within an
additive constant of the universal two-color lower bound. -/
theorem cover_sharp {h : ℕ} (hh : 16 ≤ h) :
    ∃ K : Cover h, K.sites.card ≤ 2*((h/2).sqrt+1) := by
  have root := Nat.sqrt_le (h/2)
  have l : 2≤(h/2).sqrt := Nat.le_sqrt.mpr (by omega)
  have hhalf : (h/2).sqrt+1≤h/2 := by
    nlinarith [Nat.mul_le_mul_left (h/2).sqrt l]
  exact cover_at_scale (by omega) (by omega) (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))

/-- In all cyclic groups of order at least 16, the construction uses at most
`2*(sqrt h+1)` sites. -/
theorem cover_of_sixteen {h : ℕ} (hh : 16 ≤ h) :
    ∃ K : Cover h, K.sites.card ≤ 2*(h.sqrt+1) := by
  have h4 : 4 ≤ h.sqrt := Nat.le_sqrt.mpr hh
  have l := Nat.sqrt_le h
  have space : 2*(h.sqrt+1)≤h := by nlinarith [Nat.mul_self_le_mul_self (by omega : 2≤h.sqrt-2)]
  exact cover_at_scale (by omega) space ((Nat.div_le_self h 2).trans_lt (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)))

/-- Explicit constants for the square-root bound. -/
theorem cover_card_squared {h : ℕ} (hh : 16 ≤ h) : ∃ K : Cover h, K.sites.card^2 ≤ 16*h := by
  obtain ⟨K,lk⟩ := cover_of_sixteen hh
  refine ⟨K,?_⟩
  have h4 : 4≤h.sqrt := Nat.le_sqrt.mpr hh
  have l := Nat.sqrt_le h
  have m : K.sites.card ≤ 4*h.sqrt := by omega
  calc K.sites.card^2 ≤ (4*h.sqrt)^2 := Nat.pow_le_pow_left m _
       _ ≤ 16*h := by nlinarith

theorem exists_cover : ∃ C H : ℕ, ∀ h≥H, ∃ K : Cover h, K.sites.card^2 ≤ C*h :=
  ⟨16,16,fun _ hh => cover_card_squared hh⟩

end Erdos142ColoredPairCover
