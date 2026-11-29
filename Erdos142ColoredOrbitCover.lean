import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic

/-! A sparse colored set in a cyclic group simultaneously contains a translate
of any three elements, distinguishing any specified unequal pair. -/
noncomputable section
namespace Erdos142ColoredOrbitCover
open Finset
open scoped Classical

/-- A common translate reaches three occupied sites and separates the colors
of a prescribed pair. -/
structure Cover (h : ℕ) where
  sites : Finset (ZMod h)
  color : ZMod h → Fin 64
  covers : ∀ a b c : ZMod h, a ≠ b → ∃ t : ZMod h,
    a+t∈sites ∧ b+t∈sites ∧ c+t∈sites ∧ color (a+t) ≠ color (b+t)

/-- Fixing the first label at zero gives h(h−1) ordered difference patterns.
Each must be represented by an ordered triple from the cover. -/
theorem Cover.card_lower {h : ℕ} [NeZero h] (K : Cover h) :
    (h-1)*h≤K.sites.card^3 := by
  classical
  let patterns := (univ.erase (0:ZMod h)) ×ˢ (univ : Finset (ZMod h))
  let words := K.sites ×ˢ (K.sites ×ˢ K.sites)
  let differences (w : ZMod h × ZMod h × ZMod h) := (w.2.1-w.1,w.2.2-w.1)
  have sub : patterns ⊆ words.image differences := by
    rintro ⟨b,c⟩ bc
    have bn := (mem_erase.mp (mem_product.mp bc).1).1
    obtain ⟨t,A,B,C,_⟩ := K.covers 0 b c (Ne.symm bn)
    exact mem_image.mpr ⟨(0+t,b+t,c+t),mem_product.mpr ⟨A,mem_product.mpr ⟨B,C⟩⟩,
      by simp [differences]⟩
  have le := (card_le_card sub).trans card_image_le
  simpa [patterns,words,card_product,ZMod.card,pow_succ,mul_assoc] using le

private def zeroAt (r j x : ℕ) : Prop := x%r^(j+1)<r^j

private theorem round_up {r : ℕ} (rp : 0<r) (a : ℕ) : ∃d≤r, ∃q, a+d=r*q := by
  refine ⟨r-a%r,Nat.sub_le ..,a/r+1,?_⟩
  have original := Nat.mod_add_div a r
  have bound := Nat.mod_lt a rp
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem simultaneous {r : ℕ} (rp : 0<r) (a b c : ℕ) :
    ∃t≤3*r^3, zeroAt r 0 (a+t) ∧ zeroAt r 1 (b+t) ∧ zeroAt r 2 (c+t) := by
  obtain ⟨d₀,h₀,q₀,e₀⟩ := round_up rp a
  obtain ⟨d₁,h₁,q₁,e₁⟩ := round_up rp ((b+d₀)/r)
  let s := d₀+r*d₁
  obtain ⟨d₂,h₂,q₂,e₂⟩ := round_up rp ((c+s)/r^2)
  let t := s+r^2*d₂
  have bn := Nat.mod_add_div (b+d₀) r
  have cn := Nat.mod_add_div (c+s) (r^2)
  have eA : a+t=r*(q₀+d₁+r*d₂) := by
    dsimp [t,s]
    linear_combination e₀
  have eB : b+t=(b+d₀)%r+r^2*(q₁+d₂) := by
    dsimp [t,s]
    linear_combination r*e₁-bn
  have eC : c+t=(c+s)%r^2+r^3*q₂ := by
    dsimp only [t]
    linear_combination r^2*e₂-cn
  have lim : t≤3*r^3 := by
    have a₁ := Nat.mul_le_mul_left r h₁
    have a₂ := Nat.mul_le_mul_left (r^2) h₂
    dsimp [t,s]
    nlinarith only [h₀,a₁,a₂,Nat.pow_le_pow_right rp (by decide : 1≤3),
      Nat.pow_le_pow_right rp (by decide : 2≤3)]
  have lr := Nat.mod_lt (b+d₀) rp
  have lr2 := Nat.mod_lt (c+s) (pow_pos rp 2)
  refine ⟨t,lim,?_,?_,?_⟩
  · simp [zeroAt,eA]
  · unfold zeroAt
    rw [eB,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lr.trans_le
      (by simpa using Nat.pow_le_pow_right rp (by decide : 1≤2)))]
    simpa using lr
  · unfold zeroAt
    rw [eC,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lr2.trans_le
      (Nat.pow_le_pow_right rp (by decide : 2≤3)))]
    exact lr2

private theorem first_difference {r x y : ℕ} (diff : ¬x≡y [MOD r^3]) :
    ∃ j : Fin 3, x≡y [MOD r^j.val] ∧ ¬x≡y [MOD r^(j.val+1)] := by
  by_cases d₁ : x≡y [MOD r]
  · by_cases d₂ : x≡y [MOD r^2]
    · exact ⟨2,d₂,diff⟩
    · exact ⟨1,by simpa using d₁,d₂⟩
  · exact ⟨0,by change x%1=y%1; omega,by simpa using d₁⟩

private theorem separate {r j x y t : ℕ} (lo : x≡y [MOD r^j])
    (hi : ¬x≡y [MOD r^(j+1)]) (hit : zeroAt r j (x+t)) : ¬zeroAt r j (y+t) := by
  intro both
  have dv : r^j∣r^(j+1) := by simp [pow_succ]
  have red (v : ℕ) (z : zeroAt r j v) : v%r^(j+1)=v%r^j := by
    rw [← Nat.mod_mod_of_dvd v dv,Nat.mod_eq_of_lt z]
  have high : x+t≡y+t [MOD r^(j+1)] := by
    change (x+t)%_=(y+t)%_
    rw [red _ hit,red _ both]
    exact lo.add_right t
  exact hi (Nat.ModEq.add_right_cancel' t high)

/-- Translate below the final interval of length R simultaneously for three
coordinates. -/
private theorem headroom {h R : ℕ} [NeZero h] (space : 3*R<h) (a b c : ZMod h) :
    ∃v : ZMod h, (a+v).val+R<h ∧ (b+v).val+R<h ∧ (c+v).val+R<h := by
  let top := (Ico (h-R) h).image (fun n : ℕ => (n:ZMod h))
  let bad (z : ZMod h) := top.image (fun x => x-z)
  have count (z : ZMod h) : (bad z).card≤R := by
    apply card_image_le.trans
    apply card_image_le.trans
    rw [Nat.card_Ico]
    omega
  let U := bad a ∪ bad b ∪ bad c
  have size : U.card<h := by
    have u := card_union_le (bad a) (bad b)
    have v := card_union_le (bad a ∪ bad b) (bad c)
    dsimp only [U]
    have := count a
    have := count b
    have := count c
    omega
  obtain ⟨t,ht⟩ : ∃t : ZMod h,t∉U := by
    by_contra! all
    have eq : U=univ := eq_univ_of_forall all
    rw [eq,card_univ,ZMod.card] at size
    omega
  have room (z : ZMod h) (miss : t∉bad z) : (z+t).val+R<h := by
    by_contra! ge
    apply miss
    apply mem_image.mpr
    refine ⟨z+t,mem_image.mpr ⟨(z+t).val,mem_Ico.mpr
      ⟨by omega,ZMod.val_lt _⟩,ZMod.natCast_zmod_val _⟩,by abel⟩
  exact ⟨t,room a (fun h => ht (mem_union_left _ (mem_union_left _ h))),
    room b (fun h => ht (mem_union_left _ (mem_union_right _ h))),
    room c (fun h => ht (mem_union_right _ h))⟩

private def slab (r : ℕ) (j : Fin 3) : Finset ℕ :=
  (range (8000*r^(2-j.val)) ×ˢ range (r^j.val)).image
    (fun z : ℕ×ℕ => r^(j.val+1)*z.1+z.2)

private def slices (r : ℕ) : Finset ℕ := univ.biUnion (slab r)

private theorem slice_size (r : ℕ) : (slices r).card≤3*8000*r^2 := by
  have one (j : Fin 3) : (slab r j).card≤8000*r^2 := by
    apply card_image_le.trans
    rw [card_product,card_range,card_range,mul_assoc,← pow_add]
    have : 2-j.val+j.val=2 := by omega
    rw [this]
  calc
    _ ≤ ∑j : Fin 3,(slab r j).card := card_biUnion_le
    _ ≤ ∑_j : Fin 3,8000*r^2 := sum_le_sum (fun i _ => one i)
    _ = _ := by simp; ring

private theorem in_slice {r x : ℕ} (rp : 0<r) (j : Fin 3) (z : zeroAt r j.val x)
    (up : x<8000*r^3) : x∈slices r := by
  apply mem_biUnion.mpr
  refine ⟨j,mem_univ _,mem_image.mpr ⟨(x/r^(j.val+1),x%r^(j.val+1)),?_,?_⟩⟩
  · apply mem_product.mpr
    refine ⟨mem_range.mpr ?_,mem_range.mpr z⟩
    apply (Nat.div_lt_iff_lt_mul (pow_pos rp _)).mpr
    rw [mul_assoc,← pow_add]
    have : 2-j.val+(j.val+1)=3 := by omega
    rwa [this]
  · simpa [add_comm] using Nat.mod_add_div x (r^(j.val+1))

private def bit (r j x : ℕ) : Bool := decide (x%r^(j+1)<r^j)

private def bits (m x : ℕ) : Fin 2 → Fin 3 → Bool :=
  fun i j => bit (m+i.val) j.val x

private noncomputable def palette : (Fin 2 → Fin 3 → Bool) ≃ Fin 64 :=
  (Fintype.equivFin _).trans (finCongr (by simp))

private theorem prescribe {r : ℕ} (rp : 0<r) (j : Fin 3) (x y z : ℕ) :
    ∃ t≤3*r^3, ∃ jy jz : Fin 3,
      zeroAt r j.val (x+t) ∧ zeroAt r jy.val (y+t) ∧ zeroAt r jz.val (z+t) := by
  fin_cases j
  · obtain ⟨t,ht,hx,hy,hz⟩ := simultaneous rp x y z
    exact ⟨t,ht,1,2,hx,hy,hz⟩
  · obtain ⟨t,ht,hy,hx,hz⟩ := simultaneous rp y x z
    exact ⟨t,ht,0,2,hx,hy,hz⟩
  · obtain ⟨t,ht,hy,hz,hx⟩ := simultaneous rp y z x
    exact ⟨t,ht,0,1,hx,hy,hz⟩

attribute [local irreducible] slices

private theorem include_slice {m r x : ℕ} (ir : r=m ∨ r=m+1) (inside : x∈slices r) :
    x∈slices m ∪ slices (m+1) := by
  rw [mem_union]
  rcases ir with rfl|rfl
  · exact Or.inl inside
  · exact Or.inr inside

/-- The six slices at radices m and m+1 suffice when the cyclic order
has room for the three digit corrections. -/
theorem cover_at_radix {m h : ℕ} (mp : 0<m) (margin : 9*(m+1)^3<h)
    (top : h≤8000*m^3) (distinguish : h≤m^3*(m+1)^3) :
    ∃ K : Cover h, K.sites.card≤3*8000*(m^2+(m+1)^2) := by
  classical
  let _ : NeZero h := ⟨by omega⟩
  let sites := (slices m ∪ slices (m+1)).image (fun x : ℕ => (x:ZMod h))
  let color (x : ZMod h) := palette (bits m x.val)
  refine ⟨⟨sites,color,?_⟩,?_⟩
  · intro a b c ab
    obtain ⟨v,hx,hy,hz⟩ := headroom (R := 3*(m+1)^3) (by omega) a b c
    let x := (a+v).val
    let y := (b+v).val
    let z := (c+v).val
    have neq : x≠y := by
      intro e
      exact ab (add_right_cancel (ZMod.val_injective _ e))
    have cop : (m^3).Coprime ((m+1)^3) :=
      ((show m.Coprime (m+1) by simp).pow_left _).pow_right _
    obtain ⟨i,wrong⟩ : ∃ i : Fin 2, ¬x≡y [MOD (m+i.val)^3] := by
      by_contra! all
      have joined := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨by simpa using all 0,by simpa using all 1⟩
      apply neq
      exact joined.eq_of_lt_of_lt
        ((ZMod.val_lt _).trans_le distinguish) ((ZMod.val_lt _).trans_le distinguish)
    let r := m+i.val
    have rp : 0<r := by dsimp [r]; omega
    have rb : r≤m+1 := by dsimp [r]; omega
    obtain ⟨j,lo,hi⟩ := first_difference wrong
    obtain ⟨u,us,jy,jz,xhit,yhit,zhit⟩ := prescribe rp j x y z
    have ymiss : ¬zeroAt r j.val (y+u) := separate lo hi xhit
    have usize : u≤3*(m+1)^3 := us.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rb _))
    have small (w : ZMod h) (hw : (w+v).val+3*(m+1)^3<h) :
        (w+(v+(u:ZMod h))).val=(w+v).val+u := by
      have eq : w+(v+(u:ZMod h))=(((w+v).val+u:ℕ):ZMod h) := by simp [add_assoc]
      rw [eq,ZMod.val_natCast_of_lt (by omega)]
    have enough : h≤8000*r^3 := top.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [r]; omega) _))
    have member (w : ZMod h) (j' : Fin 3) (hw : (w+v).val+3*(m+1)^3<h)
        (hit : zeroAt r j'.val ((w+v).val+u)) : w+(v+(u:ZMod h))∈sites := by
      have inside := in_slice rp j' hit (by omega : (w+v).val+u<8000*r^3)
      apply mem_image.mpr
      refine ⟨(w+v).val+u,?_,by simp [add_assoc]⟩
      have ir : r=m ∨ r=m+1 := by dsimp [r]; omega
      exact include_slice ir inside
    refine ⟨v+(u:ZMod h),member a j hx xhit,member b jy hy yhit,member c jz hz zhit,?_⟩
    intro eq
    have vals := congrFun (congrFun (palette.injective eq) i) j
    change bit r j.val (a+(v+(u:ZMod h))).val=bit r j.val (b+(v+(u:ZMod h))).val at vals
    rw [small a hx,small b hy] at vals
    change bit r j.val (x+u)=bit r j.val (y+u) at vals
    simp only [bit,decide_eq_decide] at vals
    exact ymiss (vals.mp xhit)
  · change sites.card≤_
    apply card_image_le.trans
    calc
      _ ≤ (slices m).card+(slices (m+1)).card := card_union_le _ _
      _ ≤ 3*8000*m^2+3*8000*(m+1)^2 := Nat.add_le_add (slice_size _) (slice_size _)
      _ = _ := by ring

/-- Every sufficiently large cyclic order has a colored triple cover of
cardinality at most a constant times its two-thirds power. -/
theorem exists_cover : ∃ C H : ℕ, ∀ h≥H, ∃ K : Cover h, K.sites.card^3≤C*h^2 := by
  refine ⟨120000^3,1000000,?_⟩
  intro h large
  let m := Nat.nthRoot 3 (h/1000)
  have low : m^3≤h/1000 := Nat.pow_nthRoot_le (Or.inl (by decide))
  have high : h/1000<(m+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have ten : 10≤m := by
    by_contra! small
    have up := Nat.pow_le_pow_left (show m+1≤10 by omega) 3
    norm_num at up
    omega
  have mp : 0<m := by omega
  have up : (m+1)^3≤8*m^3 := by
    have le := Nat.pow_le_pow_left (show m+1≤2*m by omega) 3
    simpa [mul_pow] using le
  have hl : 1000*m^3≤h := by omega
  have hu : h<1000*(m+1)^3 := by omega
  have thousand : 1000≤m^3 := by simpa using Nat.pow_le_pow_left ten 3
  obtain ⟨K,ks⟩ := cover_at_radix mp (by omega) (by omega)
    (hu.le.trans (Nat.mul_le_mul_right _ thousand))
  refine ⟨K,?_⟩
  have square : (m+1)^2≤4*m^2 := by
    have le := Nat.pow_le_pow_left (show m+1≤2*m by omega) 2
    simpa [mul_pow] using le
  have card : K.sites.card≤120000*m^2 := by omega
  have out := Nat.pow_le_pow_left card 3
  have wide := Nat.pow_le_pow_left (show m^3≤h by omega) 2
  calc
    _ ≤ (120000*m^2)^3 := out
    _ = 120000^3*(m^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ wide

end Erdos142ColoredOrbitCover
