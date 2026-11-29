import Mathlib

/-! Explicitly bounded rational witnesses for a finite system of planar
half-open strips with normals (1,j). -/

namespace Erdos142StripWitness
open Finset

/-- A feasible system has a rational point of common denominator at most
twice the number of rows. The box bounds on both coordinates are preserved. -/
theorem small_witness {k : ℕ} (hk : 2≤k) (q : ℤ) (l r : Fin k→ℤ) (x d : ℝ)
    (hx : 0≤x ∧ x<q) (hd : 0≤d ∧ d<q)
    (hstrip : ∀ j, (l j:ℝ)≤x+(j.val:ℝ)*d ∧ x+(j.val:ℝ)*d<r j) :
    ∃ v a b : ℤ, 1≤v ∧ v≤2*(k:ℤ) ∧ 0≤a ∧ a<q*v ∧ 0≤b ∧ b<q*v ∧
      ∀ j, v*l j≤a+(j.val:ℤ)*b ∧ a+(j.val:ℤ)*b<v*r j := by
  classical
  let o : Fin k := ⟨0,by omega⟩
  let L (j : Fin k) := if j=o then max (l j) 0 else l j
  let R (j : Fin k) := if j=o then min (r j) q else r j
  have hrow (j) : (L j:ℝ)≤x+(j.val:ℝ)*d ∧ x+(j.val:ℝ)*d<R j := by
    by_cases hj : j=o
    · subst j
      simpa [L,R,o,max_le_iff,lt_min_iff] using
        (show ((l o:ℝ)≤x ∧ 0≤x) ∧ (x<(r o:ℝ) ∧ x<(q:ℝ)) from
          ⟨⟨by simpa [o] using (hstrip o).1,hx.1⟩,
           ⟨by simpa [o] using (hstrip o).2,hx.2⟩⟩)
    · simpa [L,R,hj] using hstrip j
  let den (p : Fin k × Fin k) : ℤ :=
    if p.1<p.2 then (p.2.val:ℤ)-p.1.val else 1
  let lower (p : Fin k × Fin k) : ℤ := if p.1<p.2 then L p.2-R p.1 else 0
  let upper (p : Fin k × Fin k) : ℤ := if p.1<p.2 then R p.2-L p.1 else q
  have denom (p) : 1≤den p ∧ den p≤(k:ℤ) := by
    dsimp [den]; split
    · rename_i h
      have h' : p.1.val<p.2.val := h
      have := p.2.isLt
      omega
    · omega
  let low (p) : ℝ := (lower p:ℝ)/den p
  let high (p) : ℝ := (upper p:ℝ)/den p
  have dp (p) : (0:ℝ)<den p := by exact_mod_cast (show (0:ℤ)<den p by have := (denom p).1; omega)
  have feasible (p : Fin k × Fin k) : low p≤d ∧ d<high p := by
    by_cases h : p.1<p.2
    · have hi := hrow p.1
      have hj := hrow p.2
      constructor
      · apply (div_le_iff₀ (dp p)).mpr
        simp only [lower,den,h,ite_true,Int.cast_sub,Int.cast_natCast]
        linarith [hi.2,hj.1]
      · apply (lt_div_iff₀ (dp p)).mpr
        simp only [upper,den,h,ite_true,Int.cast_sub,Int.cast_natCast]
        linarith [hi.1,hj.2]
    · simpa [low,high,lower,upper,den,h] using hd
  have nonempty : (univ : Finset (Fin k×Fin k)).Nonempty := ⟨(o,o),mem_univ _⟩
  obtain ⟨i,_,hmax⟩ := univ.exists_max_image low nonempty
  obtain ⟨j,_,hmin⟩ := univ.exists_min_image high nonempty
  have gap := (feasible i).1.trans_lt (feasible j).2
  have cross : (lower i:ℝ)*den j < (upper j:ℝ)*den i :=
    (div_lt_div_iff₀ (dp i) (dp j)).mp gap
  let v := den i+den j
  let b := lower i+upper j
  have hv : 0<v := by dsimp [v]; have := (denom i).1; have := (denom j).1; omega
  have vr : (0:ℝ)<v := by exact_mod_cast hv
  have innerL : low i<(b:ℝ)/v := by
    apply (div_lt_div_iff₀ (dp i) vr).mpr
    simp only [v,b,Int.cast_add]
    nlinarith only [cross]
  have innerR : (b:ℝ)/v<high j := by
    apply (div_lt_div_iff₀ vr (dp j)).mpr
    simp only [v,b,Int.cast_add]
    nlinarith only [cross]
  have below (p) : lower p*v < b*den p := by
    have e := (div_lt_div_iff₀ (dp p) vr).mp ((hmax p (mem_univ _)).trans_lt innerL)
    exact_mod_cast e
  have above (p) : b*den p < upper p*v := by
    have e := (div_lt_div_iff₀ vr (dp p)).mp (innerR.trans_le (hmin p (mem_univ _)))
    exact_mod_cast e
  have b0 : 0<b := by simpa [lower,den] using below (o,o)
  have bq : b<q*v := by simpa [upper,den] using above (o,o)
  let left (t : Fin k) := v*L t-(t.val:ℤ)*b
  let right (t : Fin k) := v*R t-(t.val:ℤ)*b
  have compat (u w : Fin k) : left u < right w := by
    rcases lt_trichotomy u w with h|rfl|h
    · have e := above (u,w)
      simp only [den,upper,h,ite_true] at e
      dsimp [left,right]
      nlinarith only [e]
    · have e : L u<R u := by exact_mod_cast (hrow u).1.trans_lt (hrow u).2
      dsimp [left,right]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_left e hv) _
    · have e := below (w,u)
      simp only [den,lower,h,ite_true] at e
      dsimp [left,right]
      nlinarith only [e]
  obtain ⟨t,_,ht⟩ := univ.exists_max_image left (show (univ : Finset (Fin k)).Nonempty from ⟨o,mem_univ _⟩)
  refine ⟨v,left t,b,by omega,by dsimp [v]; have := (denom i).2; have := (denom j).2; omega,
    ?_,?_,b0.le,bq,?_⟩
  · have h : 0≤L o := by simp [L]
    have hbase := mul_nonneg hv.le h
    have e := ht o (mem_univ _)
    simp only [left,o,Nat.cast_zero,zero_mul,sub_zero] at e
    exact hbase.trans e
  · have e := compat t o
    simp only [right,o,Nat.cast_zero,zero_mul,sub_zero] at e
    have le : R o≤q := by simp [R]
    exact e.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_left le hv.le)
  · intro j
    have hl : l j≤L j := by unfold L; split <;> simp
    have hr : R j≤r j := by unfold R; split <;> simp
    have e := ht j (mem_univ _)
    have f := compat t j
    dsimp [left] at e
    dsimp [right] at f
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl hv.le]
    · linarith [mul_le_mul_of_nonneg_left hr hv.le]

/-- A finite test for real strip feasibility when the side length is natural.
The numerators range from zero through qv−1. -/
theorem feasible_iff_grid {k : ℕ} (hk : 2≤k) (q : ℕ) (l r : Fin k→ℤ) :
    (∃ x d : ℝ, (0≤x ∧ x<q) ∧ (0≤d ∧ d<q) ∧
      ∀ j, (l j:ℝ)≤x+(j.val:ℝ)*d ∧ x+(j.val:ℝ)*d<r j) ↔
    ∃ v∈Icc 1 (2*k), ∃ a∈range (q*v), ∃ b∈range (q*v),
      ∀ j, (v:ℤ)*l j≤a+(j.val:ℤ)*b ∧ (a:ℤ)+(j.val:ℤ)*b<v*r j := by
  constructor
  · rintro ⟨x,d,hx,hd,hrows⟩
    obtain ⟨v,a,b,hv,vk,ha,aq,hb,bq,rows⟩ := small_witness hk q l r x d
      (by exact_mod_cast hx) (by exact_mod_cast hd) hrows
    lift v to ℕ using (by omega) with v
    lift a to ℕ using ha with a
    lift b to ℕ using hb with b
    exact ⟨v,mem_Icc.mpr ⟨by exact_mod_cast hv,by exact_mod_cast vk⟩,
      a,mem_range.mpr (by exact_mod_cast aq),b,mem_range.mpr (by exact_mod_cast bq),rows⟩
  · rintro ⟨v,hv,a,ha,b,hb,hrows⟩
    have pv : (0:ℝ)<v := by exact_mod_cast (show 0<v from (mem_Icc.mp hv).1)
    refine ⟨(a:ℝ)/v,(b:ℝ)/v,⟨by positivity,(div_lt_iff₀ pv).mpr (by exact_mod_cast mem_range.mp ha)⟩,
      ⟨by positivity,(div_lt_iff₀ pv).mpr (by exact_mod_cast mem_range.mp hb)⟩,?_⟩
    intro j
    have h1 : (v:ℝ)*l j≤a+(j.val:ℝ)*b := by exact_mod_cast (hrows j).1
    have h2 : (a:ℝ)+(j.val:ℝ)*b<v*r j := by exact_mod_cast (hrows j).2
    rw [←mul_div_assoc,←add_div]
    exact ⟨(le_div_iff₀ pv).mpr (by linarith),(div_lt_iff₀ pv).mpr (by linarith)⟩

end Erdos142StripWitness
