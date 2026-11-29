import Erdos142CompressedGaps
import Erdos142DefectPatterns

/-! # Progressions in translated cells with distinct source sites -/

noncomputable section
namespace Erdos142BoundedJitter
open Finset Erdos142General
open scoped Classical

/-- No bounded nonzero rational multiple of the shift joins this owner to
another source site. The bounds are on the integer coefficients themselves. -/
def Safe (A : Finset ℕ) (k L t a : ℕ) : Prop :=
  ∀ b∈A, b≠a → ∀ u v : ℤ, |u| ≤ 2*(k:ℤ)*(L+1) → |v|≤k → v≠0 →
    ((b:ℤ)-a)*v ≠ (t:ℤ)*u

private theorem diff_le {u v w : ℕ} (hu : u≤w) (hv : v≤w) :
    |(u:ℤ)-v|≤(w:ℤ) := abs_le.mpr (by omega)

private theorem cross {k L t : ℕ} {A : Finset ℕ} {a c : ℕ → ℕ}
    {x d : ℕ} (ts : ∀ j<k, a j+c j*t=x+j*d)
    (owners : ∀ j<k, a j∈A) (labels : ∀ j<k, c j≤L)
    {i j l : ℕ} (ih : i<k) (jh : j<k) (lh : l<k)
    (ij : i≠j) (same : a i=a j) (safe : Safe A k L t (a i)) :
    a l=a i := by
  by_contra ne
  let v : ℤ := (j:ℤ)-i
  let u : ℤ := ((l:ℤ)-i)*((c j:ℤ)-c i)-v*((c l:ℤ)-c i)
  have ub : |u| ≤ 2*(k:ℤ)*(L+1) := by
    dsimp [u,v]
    calc
      _ ≤ |((l:ℤ)-i)*((c j:ℤ)-c i)| + |((j:ℤ)-i)*((c l:ℤ)-c i)| := abs_sub .. 
      _ ≤ (k:ℤ)*L+k*L := by
        simp only [abs_mul]
        gcongr
        · exact diff_le lh.le ih.le
        · exact diff_le (labels j jh) (labels i ih)
        · exact diff_le jh.le ih.le
        · exact diff_le (labels l lh) (labels i ih)
      _ ≤ _ := by nlinarith
  have ruled := safe _ (owners l lh) ne u v ub (diff_le jh.le ih.le) (by dsimp [v];omega)
  apply ruled
  have ei : (a i:ℤ)+(c i:ℤ)*t=x+(i:ℤ)*d := by exact_mod_cast ts i ih
  have ej : (a i:ℤ)+(c j:ℤ)*t=x+(j:ℤ)*d := by rw [same];exact_mod_cast ts j jh
  have el : (a l:ℤ)+(c l:ℤ)*t=x+(l:ℤ)*d := by exact_mod_cast ts l lh
  dsimp [u,v]
  linear_combination ((j:ℤ)-i)*(el-ei)-((l:ℤ)-i)*(ej-ei)

/-- In an ordinary progression of marked points, a safe repeated owner
would have to own every term. A cap palette excludes that case as well. -/
theorem distinct {k L t x d : ℕ} (hk : 3≤k) (tp : 0<t) (dp : 0<d)
    {A C : Finset ℕ} (cap : APFree k C) (a c : ℕ→ℕ)
    (ts : ∀ j<k, a j+c j*t=x+j*d)
    (owners : ∀ j<k, a j∈A) (labels : ∀ j<k, c j∈C ∧ c j≤L)
    (guard : ∀i<k, ∀j<k, i≠j → a i=a j → Safe A k L t (a i)) :
    ∀ i<k, ∀j<k, a i=a j → i=j := by
  intro i ih j jh eq
  by_contra ne
  have all (l) (lh : l<k) := cross ts owners (fun q h => (labels q h).2) ih jh lh ne eq
    (guard i ih j jh ne eq)
  have row (l) (lh : l<k) : a i+c l*t=x+l*d := by rw [←all l lh];exact ts l lh
  have ez := row 0 (by omega)
  have eo := row 1 (by omega)
  simp only [zero_mul,one_mul,add_zero] at ez eo
  have up : c 0≤c 1 := by
    by_contra! low
    have b := Nat.mul_le_mul_right t low.le
    omega
  have slope : (c 1-c 0)*t=d := by
    have q := Nat.sub_add_cancel up
    have b := congrArg (· *t) q
    rw [Nat.add_mul] at b
    omega
  have hit := cap (c 0) (c 1-c 0) (by
    intro l lh
    have el := row l lh
    have eqn : (c 0+l*(c 1-c 0))*t=c l*t := by
      rw [Nat.add_mul,Nat.mul_assoc,slope]
      omega
    exact Nat.eq_of_mul_eq_mul_right tp eqn ▸ (labels l lh).1)
  rw [hit,zero_mul] at slope
  omega

/-- The palette box is injective when each owner is safe. -/
theorem cell_inj {A C : Finset ℕ} {k L t : ℕ} (hk : 1≤k) (tp : 0<t)
    (guard : ∀a∈A, Safe A k L t a) (labels : ∀c∈C, c≤L) :
    Set.InjOn (fun p : ℕ×ℕ => p.1+p.2*t) (↑(A×ˢC)) := by
  rintro ⟨a,c⟩ hp ⟨b,e⟩ hq eq
  obtain ⟨ha,hc⟩ := mem_product.mp hp
  obtain ⟨hb,he⟩ := mem_product.mp hq
  change a+c*t=b+e*t at eq
  have mat : a=b := by
    by_contra ne
    have hyp := guard _ ha _ hb (fun h=>ne h.symm) ((c:ℤ)-e) 1
      (le_trans (diff_le (labels c hc) (labels e he)) (by nlinarith [show (1:ℤ)≤k by exact_mod_cast hk]))
      (by simp;exact_mod_cast hk) (by decide)
    exact hyp (by push_cast;zify at eq; linarith)
  subst b
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right tp (Nat.add_left_cancel eq))



/-- A source subset above the interval cap divided by the palette size
contains a progression using distinct owners, after palette translation. -/
theorem extract {k L t N : ℕ} (hk : 3≤k) (tp : 0<t) {A C : Finset ℕ}
    (inside : A⊆range N) (guard : ∀a∈A, Safe A k L t a)
    (cap : APFree k C) (labels : ∀c∈C,c≤L)
    (sz : r k (N+L*t)<A.card*C.card) :
    ∃ x d : ℕ, 0<d ∧ ∃ a c : ℕ→ℕ,
      (∀j<k, a j∈A ∧ c j∈C ∧ a j+c j*t=x+j*d) ∧
      ∀i<k, ∀j<k, a i=a j → i=j := by
  classical
  let f (p : ℕ×ℕ) := p.1+p.2*t
  let out := (A×ˢC).image f
  have b : out.card=A.card*C.card := by
    rw [←card_product]
    exact card_image_of_injOn (cell_inj (by omega) tp guard labels)
  have fit : out⊆range (N+L*t) := by
    intro y hy
    obtain ⟨⟨a,c⟩,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hc⟩ := mem_product.mp hm
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (mem_range.mp (inside ha))
      (Nat.mul_le_mul_right t (labels _ hc)))
  have notCap : ¬APFree k out := by
    intro yes
    have := le_r fit yes
    omega
  unfold APFree at notCap
  push Not at notCap
  obtain ⟨x,d,terms,dp⟩ := notCap
  have vals (j : ℕ) : ∃ a c : ℕ, j<k → a∈A ∧ c∈C ∧ a+c*t=x+j*d := by
    by_cases hj : j<k
    · obtain ⟨⟨a,c⟩,hm,eq⟩ := mem_image.mp (terms j hj)
      exact ⟨a,c,fun _ => ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,eq⟩⟩
    · exact ⟨0,0,fun h=>(hj h).elim⟩
  choose a c val using vals
  exact ⟨x,d,by omega,a,c,val,distinct hk tp (by omega) cap a c
    (fun j h=>(val j h).2.2) (fun j h=>(val j h).1)
    (fun j h=>⟨(val j h).2.1,labels _ (val j h).2.1⟩)
    (fun i ih _ _ _ _=>guard _ (val i ih).1)⟩

/-- Number of exceptional shifts for each owner. The restriction may be
applied to an arbitrary eligible set of owners before averaging. -/
theorem bad_shifts {k L m : ℕ} (A : Finset ℕ) (cap : APFree k A) (a : ℕ) :
    ((Ico m (2*m)).filter fun t=>¬Safe A k L t a).card ≤
      r k (4*(2*k*(L+1))*m+1) * (2*(2*k*(L+1))+1) * (2*k+1) := by
  classical
  let K := 2*k*(L+1)
  let R := 2*K*m
  let W := A ∩ Ico (a-R) (a+R+1)
  let U := Icc (-(K:ℤ)) K
  let V := Icc (-(k:ℤ)) k
  let T := Ico m (2*m)
  let bins := (W×ˢU)×ˢV
  let fiber (p : (ℕ×ℤ)×ℤ) := T.filter (fun t : ℕ=>p.1.2≠0 ∧
    ((p.1.1:ℤ)-a)*p.2=(t:ℤ)*p.1.2)
  have small (p) : (fiber p).card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht s hs
    obtain ⟨_,pn,et⟩ := mem_filter.mp ht
    obtain ⟨_,_,es⟩ := mem_filter.mp hs
    exact_mod_cast mul_right_cancel₀ pn (et.symm.trans es)
  have subset : T.filter (fun t=>¬Safe A k L t a) ⊆ bins.biUnion fiber := by
    intro t ht
    obtain ⟨tm,no⟩ := mem_filter.mp ht
    unfold Safe at no
    push Not at no
    obtain ⟨b,ab,ne,u,v,ub,vb,vn,eq⟩ := no
    have un : u≠0 := by
      rintro rfl
      rw [mul_zero] at eq
      have sub := (mul_eq_zero.mp eq).resolve_right vn
      exact ne (by exact_mod_cast sub_eq_zero.mp sub)
    have dist : |(b:ℤ)-a| ≤ R := by
      have ae := congrArg abs eq
      simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg t)] at ae
      have vt : (1:ℤ)≤|v| := by have := abs_pos.mpr vn;omega
      have ut : |u|≤(K:ℤ) := by simpa [K] using ub
      have bt : (t:ℤ)≤2*m := by exact_mod_cast (mem_Ico.mp tm).2.le
      calc
        _ ≤ |(b:ℤ)-a| * |v| := le_mul_of_one_le_right (abs_nonneg _) vt
        _ = (t:ℤ)*|u| := ae
        _ ≤ (2*(m:ℤ))*K := mul_le_mul bt ut (abs_nonneg _) (by positivity)
        _ = (R:ℤ) := by dsimp [R];ring
    have dist' := abs_le.mp dist
    have wm : b∈W := mem_inter.mpr ⟨ab,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    have um : u∈U := mem_Icc.mpr (abs_le.mp (by simpa [K] using ub))
    have vm : v∈V := mem_Icc.mpr (abs_le.mp vb)
    exact mem_biUnion.mpr ⟨((b,u),v),mem_product.mpr ⟨mem_product.mpr ⟨wm,um⟩,vm⟩,
      mem_filter.mpr ⟨tm,un,eq⟩⟩
  have wbound : W.card ≤ r k (4*K*m+1) :=
    (Erdos142CompressedGaps.window cap (a-R) (a+R+1)).trans
      (r_mono _ (by
        have eq : 4*K*m=2*R := by dsimp [R];ring
        rw [eq]
        omega))
  have uc : U.card=2*K+1 := by simp [U,Int.card_Icc]; omega
  have vc : V.card=2*k+1 := by simp [V,Int.card_Icc]; omega
  calc
    _ ≤ (bins.biUnion fiber).card := card_le_card subset
    _ ≤ ∑p∈bins,(fiber p).card := card_biUnion_le
    _ ≤ ∑_p∈bins,1 := sum_le_sum (fun p _=>small p)
    _ = W.card*(2*K+1)*(2*k+1) := by simp [bins,uc,vc]
    _ ≤ _ := by dsimp [K] at *; gcongr



/-- Finite incidence bound for any eligible subset, before discarding bad shifts. -/
theorem bad_total {k L m : ℕ} (A E : Finset ℕ) (cap : APFree k A) :
    ∑t∈Ico m (2*m), (E.filter (fun a=>¬Safe A k L t a)).card ≤
      E.card*(r k (4*(2*k*(L+1))*m+1)*(2*(2*k*(L+1))+1)*(2*k+1)) := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑_a∈E, r k (4*(2*k*(L+1))*m+1)*(2*(2*k*(L+1))+1)*(2*k+1) := by
      apply sum_le_sum
      intro a _
      simpa only [card_filter] using bad_shifts (k:=k) (L:=L) (m:=m) A cap a
    _ = _ := by simp

/-- One actual integer progression encoded by an ordered tuple of distinct owners. -/
def Row (k t : ℕ) (C S : Finset ℕ) : Prop :=
  ∃ x d : ℕ, 0<d ∧ ∃ a c : ℕ→ℕ, S=(range k).image a ∧
    (∀j<k, c j∈C ∧ a j+c j*t=x+j*d) ∧
    ∀i<k, ∀j<k, a i=a j → i=j

theorem matching {k L t N : ℕ} (hk : 3≤k) (tp : 0<t) {A C : Finset ℕ}
    (inside : A⊆range N) (guard : ∀a∈A, Safe A k L t a)
    (cap : APFree k C) (labels : ∀c∈C,c≤L) :
    ∃ M : Finset (Finset ℕ), (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      (∀S∈M, S⊆A ∧ S.card=k ∧ Row k t C S) ∧
      (A\M.biUnion id).card*C.card≤r k (N+L*t) := by
  classical
  let family := A.powerset.filter (Row k t C)
  have size {S} (row : Row k t C S) : S.card=k := by
    obtain ⟨_,_,_,a,_,rfl,_,inj⟩ := row
    rw [card_image_of_injOn (fun i ih j jh=>inj i (mem_range.mp ih) j (mem_range.mp jh)),card_range]
  obtain ⟨M,sub,pair,hit,_⟩ := Erdos142DefectPatterns.maximal family k (by
    intro S hs
    have sc := size (mem_filter.mp hs).2
    exact ⟨card_pos.mp (by omega),sc.le⟩)
  refine ⟨M,pair,fun S hs=>?_,?_⟩
  · obtain ⟨ss,rr⟩ := mem_filter.mp (sub hs)
    exact ⟨mem_powerset.mp ss,size rr,rr⟩
  · by_contra! big
    let U := A\M.biUnion id
    have gu (a) (ha : a∈U) : Safe U k L t a := fun b hb =>
      guard _ (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
    obtain ⟨x,d,dp,a,c,term,inj⟩ := extract hk tp (sdiff_subset.trans inside) gu cap labels big
    let S := (range k).image a
    have incl : S⊆U := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact (term j (mem_range.mp hj)).1
    have mem : S∈family := mem_filter.mpr ⟨mem_powerset.mpr (incl.trans sdiff_subset),
      ⟨x,d,dp,a,c,rfl,fun j h=>(term j h).2,inj⟩⟩
    obtain ⟨z,zs,covered⟩ := hit S mem
    exact (mem_sdiff.mp (incl zs)).2 covered

end Erdos142BoundedJitter
