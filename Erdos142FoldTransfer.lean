import Erdos142GeneralPacking
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.ZMod.Basic

/-! A finite family of affine rearrangements detects every cyclic progression
as an ordinary integer progression. -/

namespace Erdos142General.Folds

open Finset

variable {q : ℕ} [NeZero q]

/-- The canonical integer representative after dilation and translation. -/
def fold (j v : ℕ) (x : ZMod q) : ℕ := ((j : ZMod q)*x+v).val

/-- All progressions in the cyclic group with terms in the set are constant. -/
def Free (k : ℕ) (S : Finset (ZMod q)) : Prop :=
  ∀ a d : ZMod q, (∀ i < k, a+(i:ZMod q)*d ∈ S) → d=0

private theorem small_multiple {H : ℕ} (hH : 0<H)
    (units : ∀ j : ℕ, 0<j → j≤H → j.Coprime q) {d : ZMod q} (hd : d≠0) :
    ∃ j : ℕ, 0<j ∧ j≤H ∧ ∃ e : ℤ, e≠0 ∧
      (e : ZMod q)=(j:ZMod q)*d ∧ H*e.natAbs<q := by
  have qpos : 0<q := NeZero.pos _
  have qR : (0:ℝ)<q := by exact_mod_cast qpos
  obtain ⟨t,s,hs,hsH,ha⟩ := Real.exists_int_int_abs_mul_sub_le ((d.val:ℝ)/q) hH
  let e : ℤ := s*d.val-t*q
  have hmul : ((e:ℤ):ZMod q)=(s:ZMod q)*d := by simp [e]
  have hsn : (s.toNat:ℤ)=s := Int.toNat_of_nonneg hs.le
  have spos : 0<s.toNat := by omega
  have sle : s.toNat≤H := by omega
  have eqs : ((s.toNat:ℕ):ZMod q)=(s:ZMod q) := by exact_mod_cast congrArg (fun x : ℤ => (x:ZMod q)) hsn
  have ene : e≠0 := by
    intro he
    rw [he,Int.cast_zero,← eqs] at hmul
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr (units _ spos sle)
    exact hd (hu.mul_right_inj.mp (by simpa using hmul.symm : (s.toNat:ZMod q)*d=(s.toNat:ZMod q)*0))
  have eq : (e:ℝ)/q=(s:ℝ)*((d.val:ℝ)/q)-t := by
    dsimp [e]
    push_cast
    field_simp
  rw [← eq,abs_div,abs_of_pos qR] at ha
  have rr : |(e:ℝ)| *((H:ℝ)+1) ≤ q := by
    have hh := (div_le_div_iff₀ qR (show 0<(H:ℝ)+1 by positivity)).mp ha
    simpa using hh
  have rabs : (e.natAbs:ℝ)=|(e:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x : ℤ => (x:ℝ)) (Int.natCast_natAbs e)
  have hN : e.natAbs*(H+1)≤q := by exact_mod_cast (show (e.natAbs:ℝ)*((H:ℝ)+1)≤q by rwa [rabs])
  have ep : 0<e.natAbs := by omega
  refine ⟨s.toNat,spos,sle,e,ene,?_,?_⟩
  · simpa only [eqs] using hmul
  · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm e.natAbs H] at hN
    omega

private theorem two_cuts (x : ZMod q) {s : ℕ} (hs : 2*s<q) :
    ∃ v : ℕ, (v=0 ∨ v=q/2) ∧ (x+(v:ZMod q)).val+s<q := by
  by_cases ok : x.val+s<q
  · exact ⟨0,Or.inl rfl,by simpa using ok⟩
  have xv := x.val_lt
  have qpos := NeZero.pos q
  have hcast : x+((q/2:ℕ):ZMod q)=((x.val+q/2:ℕ):ZMod q) := by simp
  refine ⟨q/2,Or.inr rfl,?_⟩
  rw [hcast,ZMod.val_natCast, Nat.mod_eq_sub_mod (by omega : q≤x.val+q/2)]
  rw [Nat.mod_eq_of_lt (by omega : x.val+q/2-q<q)]
  omega

/-- A common retained set is cyclically progression-free exactly when its
bounded affine folds are all ordinary progression-free sets. -/
theorem free_of_folds {k : ℕ} (hk : 2≤k)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q)
    {S : Finset (ZMod q)}
    (hfold : ∀ j : ℕ, 0<j → j≤2*(k-1) → ∀ v : ℕ, v=0 ∨ v=q/2 →
      APFree k (S.image (fold j v))) : Free k S := by
  classical
  intro a d terms
  by_contra d0
  obtain ⟨j,jpos,jbound,e,enz,he,elen⟩ := small_multiple (by omega : 0<2*(k-1)) units d0
  have short : 2*((k-1)*e.natAbs)<q := by
    have ht : 2*(k-1)*e.natAbs=2*((k-1)*e.natAbs) := by ring
    rw [ht] at elen
    omega
  have run (a' d' : ZMod q) (sites : ∀ i<k, a'+(i:ZMod q)*d'∈S)
      (step : (j:ZMod q)*d'=(e.natAbs:ZMod q)) : False := by
    obtain ⟨v,hv,span⟩ := two_cuts ((j:ZMod q)*a') short
    let b := fold j v a'
    have hrun : ∀ i<k, b+i*e.natAbs∈S.image (fold j v) := by
      intro i hi
      refine mem_image.mpr ⟨_,sites i hi,?_⟩
      have inq : b+i*e.natAbs<q := by
        have := Nat.mul_le_mul_right e.natAbs (show i≤k-1 by omega)
        dsimp [b,fold]
        omega
      have req : (j:ZMod q)*(a'+(i:ZMod q)*d')+v=((b+i*e.natAbs:ℕ):ZMod q) := by
        simp only [Nat.cast_add,Nat.cast_mul,b,fold,ZMod.natCast_zmod_val,← step]
        ring
      exact (congrArg ZMod.val req).trans (ZMod.val_natCast_of_lt inq)
    have hzero := hfold j jpos jbound v hv b e.natAbs hrun
    omega
  by_cases es : 0≤e
  · apply run a d terms
    have hc : (e.natAbs:ℤ)=e := by omega
    have hz : (e.natAbs:ZMod q)=(e:ZMod q) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x:ZMod q)) hc
    rw [hz,he]
  · apply run (a+((k-1:ℕ):ZMod q)*d) (-d)
    · intro i hi
      have aux := terms (k-1-i) (by omega)
      have heq : (k-1-i:ℕ)+(i:ℕ)=k-1 := by omega
      have heq' := congrArg (fun z : ℕ => (z:ZMod q)) heq
      push_cast at heq'
      have siteEq : a+((k-1:ℕ):ZMod q)*d+(i:ZMod q)*(-d)=a+((k-1-i:ℕ):ZMod q)*d := by
        rw [← heq']; ring
      rw [siteEq]; exact aux
    · have hc : (e.natAbs:ℤ)= -e := by omega
      have hz : (e.natAbs:ZMod q)= -(e:ZMod q) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x:ZMod q)) hc
      rw [hz,he,mul_neg]

/-- Invertible affine folds of a cyclic cap remain ordinary integer caps. -/
theorem Free.fold_free {k j : ℕ} (hk : 2≤k) (hj : j.Coprime q)
    {S : Finset (ZMod q)} (hs : Free k S) (v : ℕ) : APFree k (S.image (fold j v)) := by
  classical
  intro a d terms
  obtain ⟨x,hx,ex⟩ := mem_image.mp (terms 0 (by omega))
  obtain ⟨y,hy,ey⟩ := mem_image.mp (terms 1 (by omega))
  simp only [zero_mul,add_zero] at ex
  simp only [one_mul] at ey
  have red (z : ZMod q) : ((fold j v z:ℕ):ZMod q)=(j:ZMod q)*z+v := by simp [fold]
  have ex' : (j:ZMod q)*x+v=(a:ZMod q) := by rw [← red,ex]
  have ey' : (j:ZMod q)*y+v=(a:ZMod q)+d := by rw [← red,ey,Nat.cast_add]
  have hdiff : y-x=0 := by
    apply hs x (y-x)
    intro i hi
    obtain ⟨z,hz,ez⟩ := mem_image.mp (terms i hi)
    have he : (j:ZMod q)*(x+(i:ZMod q)*(y-x))+v=(j:ZMod q)*z+v := by
      calc
        _ = ((j:ZMod q)*x+v)+(i:ZMod q)*((j*y+v)-(j*x+v)) := by ring
        _ = _ := by rw [ey',ex',← red,ez,Nat.cast_add,Nat.cast_mul]; ring
    have eq := ((ZMod.isUnit_iff_coprime _ _).mpr hj).mul_right_inj.mp (add_right_cancel he)
    rwa [eq]
  rw [sub_eq_zero.mp hdiff,ex] at ey
  omega

theorem free_iff_folds {k : ℕ} (hk : 2≤k)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q) (S : Finset (ZMod q)) :
    Free k S ↔ ∀ j : ℕ, 0<j → j≤2*(k-1) → ∀ v : ℕ, v=0 ∨ v=q/2 →
      APFree k (S.image (fold j v)) :=
  ⟨fun hs j hj hJ v _ => hs.fold_free hk (units j hj hJ) v,free_of_folds hk units⟩

/-- The average count in periodic windows bounds the unrestricted extremum. -/
theorem Free.interval {k M : ℕ} (hk : 2≤k) (hM : M≤(k-1)*q)
    {S : Finset (ZMod q)} (hs : Free k S) : M*S.card≤q*r k M := by
  classical
  let W (b : ZMod q) := (range M).filter (fun i : ℕ => b+(i:ZMod q)∈S)
  have bound (b : ZMod q) : (W b).card≤r k M := by
    apply le_r (filter_subset _ _)
    intro a d hj
    have last := mem_range.mp (mem_filter.mp (hj (k-1) (by omega))).1
    have dz : (d:ZMod q)=0 := by
      apply hs (b+a) (d:ZMod q)
      intro i hi
      simpa only [Nat.cast_add,Nat.cast_mul,add_assoc] using (mem_filter.mp (hj i hi)).2
    have dl : d<q := Nat.lt_of_mul_lt_mul_left (show (k-1)*d<(k-1)*q by omega)
    simpa only [ZMod.val_natCast_of_lt dl,ZMod.val_zero] using congrArg ZMod.val dz
  have shift (i : ℕ) : (∑ b : ZMod q, if b+(i:ZMod q)∈S then 1 else 0)=S.card := by
    have he := Equiv.sum_comp (Equiv.addRight (i:ZMod q)) (fun b => if b∈S then 1 else (0:ℕ))
    change (∑ b : ZMod q, if b+(i:ZMod q)∈S then 1 else 0) = (∑ b : ZMod q, if b∈S then 1 else (0:ℕ)) at he
    simpa only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using he
  calc
    M*S.card = ∑ i ∈ range M, ∑ b : ZMod q, if b+(i:ZMod q)∈S then 1 else 0 := by simp [shift]
    _ = ∑ b : ZMod q, (W b).card := by rw [Finset.sum_comm]; simp [W]
    _ ≤ ∑ _b : ZMod q, r k M := sum_le_sum fun b _ => bound b
    _ = q*r k M := by simp [ZMod.card]

/-- A shared set of deleted sites can cover obstructions in several folds at once. -/
theorem common_cover_transfer {k M : ℕ} (hk : 2≤k) (hM : M≤(k-1)*q)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q) (A D : Finset (ZMod q))
    (protects : ∀ j : ℕ, 0<j → j≤2*(k-1) → ∀ v : ℕ, v=0 ∨ v=q/2 →
      APFree k ((A \ D).image (fold j v))) :
    M*A.card≤q*r k M+M*D.card := by
  have hl := (free_of_folds hk units protects).interval hk hM
  have hc : A.card≤(A \ D).card+D.card := by
    have := card_union_le (A \ D) D
    exact (card_le_card (show A⊆(A \ D)∪D from fun x hx => by by_cases h : x∈D <;> simp [hx,h])).trans this
  have h := Nat.mul_le_mul_left M hc
  rw [Nat.mul_add] at h
  omega

/-- The finite index set of the detecting folds. -/
def family (k q : ℕ) : Finset (ℕ × ℕ) := Icc 1 (2*(k-1)) ×ˢ {0,q/2}

private theorem mem_family {k q j v : ℕ} : (j,v)∈family k q ↔
    0<j ∧ j≤2*(k-1) ∧ (v=0 ∨ v=q/2) := by
  simp only [family,mem_product,mem_Icc,mem_insert,mem_singleton]
  omega

/-- A cover of the ordinary progressions may be chosen separately on every
fold; pulling these covers back costs at most the sum of their cardinalities. -/
theorem separate_cover_transfer {k M : ℕ} (hk : 2≤k) (hM : M≤(k-1)*q)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q)
    (A : Finset (ZMod q)) (D : ℕ × ℕ → Finset ℕ)
    (protects : ∀ p∈family k q, APFree k (A.image (fold p.1 p.2) \ D p)) :
    M*A.card≤q*r k M+M*∑ p∈family k q,(D p).card := by
  classical
  let lost (p : ℕ × ℕ) := A.filter (fun x => fold p.1 p.2 x∈D p)
  let U := (family k q).biUnion lost
  have localBound (p : ℕ × ℕ) (hp : p∈family k q) : (lost p).card≤(D p).card := by
    obtain ⟨hj,hu,_⟩ := (mem_family (j:=p.1) (v:=p.2)).mp hp
    apply card_le_card_of_injOn (fold p.1 p.2) (fun x hx => (mem_filter.mp hx).2)
    intro x _ y _ eq
    have er := congrArg (fun t : ℕ => (t:ZMod q)) eq
    simp only [fold,ZMod.natCast_zmod_val] at er
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (units p.1 hj hu)).mul_right_inj.mp (add_right_cancel er)
  have count : U.card≤∑ p∈family k q,(D p).card :=
    (card_biUnion_le).trans (sum_le_sum localBound)
  have h := common_cover_transfer hk hM units A U (by
    intro j hj hJ v hv a d terms
    have hp : (j,v)∈family k q := mem_family.mpr ⟨hj,hJ,hv⟩
    apply protects (j,v) hp a d
    intro i hi
    obtain ⟨x,hx,ex⟩ := mem_image.mp (terms i hi)
    obtain ⟨ha,hU⟩ := mem_sdiff.mp hx
    apply mem_sdiff.mpr
    refine ⟨mem_image.mpr ⟨x,ha,ex⟩,?_⟩
    intro hd
    exact hU (mem_biUnion.mpr ⟨(j,v),hp,mem_filter.mpr ⟨ha,by simpa [ex] using hd⟩⟩))
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left M count) _)

/-- There is a modulus within a constant of every interval length for which
all the multipliers used by the fold criterion are invertible. -/
theorem nearby_modulus (N H : ℕ) : ∃ q : ℕ, N≤q ∧ q≤N+H.factorial+1 ∧ 0<q ∧
    ∀ j : ℕ, 0<j → j≤H → j.Coprime q := by
  let f := H.factorial
  let q := 1+f*(N/f+1)
  have fpos : 0<f := Nat.factorial_pos _
  have lo := Nat.mod_add_div N f
  have rem := Nat.mod_lt N fpos
  have id : q=1+f*(N/f)+f := by dsimp [q]; ring
  refine ⟨q,by omega,by omega,by omega,?_⟩
  intro j jp jH
  have hc : f.Coprime q := by
    dsimp only [q]
    rw [Nat.coprime_add_mul_left_right]
    simp
  exact hc.of_dvd_left (Nat.dvd_factorial jp jH)

/-- A matching consists of disjoint forbidden supports, each of size at most k. -/
def Matching {α : Type*} [DecidableEq α] (k : ℕ) (bad : Finset α → Prop)
    (A : Finset α) (C : Finset (Finset α)) : Prop :=
  (∀ U∈C, U⊆A ∧ U.card≤k ∧ bad U) ∧
  ∀ U∈C, ∀ V∈C, U≠V → Disjoint U V

private noncomputable def collections {α : Type*} [DecidableEq α] (k : ℕ)
    (bad : Finset α → Prop) (A : Finset α) : Finset (Finset (Finset α)) := by
  classical exact A.powerset.powerset.filter (Matching k bad A)

private theorem mem_collections {α : Type*} [DecidableEq α] {k : ℕ}
    {bad : Finset α → Prop} {A : Finset α} {C : Finset (Finset α)} :
    C∈collections k bad A ↔ Matching k bad A C := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_powerset.mpr (fun U hu => mem_powerset.mpr (h.1 U hu).1)

/-- The maximum number of vertex-disjoint forbidden supports. -/
noncomputable def matchingNumber {α : Type*} [DecidableEq α] (k : ℕ)
    (bad : Finset α → Prop) (A : Finset α) : ℕ := (collections k bad A).sup card

theorem Matching.card_le {α : Type*} [DecidableEq α] {k : ℕ}
    {bad : Finset α → Prop} {A : Finset α} {C : Finset (Finset α)}
    (h : Matching k bad A C) : C.card≤matchingNumber k bad A :=
  le_sup (f:=card) (mem_collections.mpr h)

private theorem matching_spec {α : Type*} [DecidableEq α] (k : ℕ)
    (bad : Finset α → Prop) (A : Finset α) :
    ∃ C, Matching k bad A C ∧ C.card=matchingNumber k bad A := by
  classical
  have empty : Matching k bad A ∅ := by simp [Matching]
  obtain ⟨C,h,hm⟩ := (collections k bad A).exists_max_image card ⟨∅,mem_collections.mpr empty⟩
  exact ⟨C,mem_collections.mp h,(mem_collections.mp h).card_le.antisymm (Finset.sup_le hm)⟩

/-- The actual modular matching number is bounded by the sum of the ordinary
matching numbers over the fixed finite list of folds. -/
theorem matching_le_folds {k : ℕ} (hk : 2≤k)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q) (A : Finset (ZMod q)) :
    matchingNumber k (fun U => ¬Free k U) A ≤
      ∑ p∈family k q, matchingNumber k (fun U => ¬APFree k U) (A.image (fold p.1 p.2)) := by
  classical
  obtain ⟨C,hC,hsize⟩ := matching_spec k (fun U => ¬Free k U) A
  let part (p : ℕ × ℕ) := C.filter (fun U => ¬APFree k (U.image (fold p.1 p.2)))
  have cover : C⊆(family k q).biUnion part := by
    intro U hU
    have bad : ¬Free k U := (hC.1 U hU).2.2
    rw [free_iff_folds hk units] at bad
    push Not at bad
    obtain ⟨j,hj,hJ,v,hv,hbad⟩ := bad
    exact mem_biUnion.mpr ⟨(j,v),mem_family.mpr ⟨hj,hJ,hv⟩,mem_filter.mpr ⟨hU,hbad⟩⟩
  have bound (p : ℕ × ℕ) (hp : p∈family k q) :
      (part p).card≤matchingNumber k (fun U => ¬APFree k U) (A.image (fold p.1 p.2)) := by
    obtain ⟨hj,hJ,_⟩ := (mem_family (j:=p.1) (v:=p.2)).mp hp
    let f : ZMod q → ℕ := fold p.1 p.2
    have inj : Function.Injective f := by
      intro x y he
      have he' := congrArg (fun z : ℕ => (z:ZMod q)) he
      simp only [f,fold,ZMod.natCast_zmod_val] at he'
      exact ((ZMod.isUnit_iff_coprime _ _).mpr (units _ hj hJ)).mul_right_inj.mp (add_right_cancel he')
    have pack : Matching k (fun U => ¬APFree k U) (A.image f) ((part p).image (Finset.image f)) := by
      constructor
      · intro W hW
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hW
        obtain ⟨hUC,hn⟩ := mem_filter.mp hU
        obtain ⟨hs,hk,_⟩ := hC.1 U hUC
        exact ⟨image_subset_image hs,card_image_le.trans hk,hn⟩
      · intro X hX Y hY ne
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hX
        obtain ⟨V,hV,rfl⟩ := mem_image.mp hY
        exact (disjoint_image inj).mpr (hC.2 U (mem_filter.mp hU).1 V (mem_filter.mp hV).1
          (fun eq => ne (congrArg (Finset.image f) eq)))
    have hh := pack.card_le
    rwa [card_image_of_injective _ (image_injective inj)] at hh
  rw [← hsize]
  exact ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum bound)

/-- Deleting the vertices of a maximum ordinary matching removes all ordinary
progressions. The loss is at most k times the matching number. -/
theorem exists_ordinary_cover {k : ℕ} (hk : 0<k) (A : Finset ℕ) :
    ∃ D : Finset ℕ, D.card≤k*matchingNumber k (fun U => ¬APFree k U) A ∧ APFree k (A \ D) := by
  classical
  obtain ⟨C,hC,hsize⟩ := matching_spec k (fun U => ¬APFree k U) A
  let D := C.biUnion id
  have size : D.card≤k*matchingNumber k (fun U => ¬APFree k U) A := by
    calc
      D.card ≤ ∑ U∈C,U.card := card_biUnion_le
      _ ≤ ∑ _U∈C,k := sum_le_sum fun U h => (hC.1 U h).2.1
      _ = _ := by simp [hsize,Nat.mul_comm]
  refine ⟨D,size,?_⟩
  intro a d hj
  by_contra dn
  let W := (range k).image (fun i => a+i*d)
  have sites (i : ℕ) (hi : i<k) : a+i*d∈W := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  have bad : ¬APFree k W := fun h => dn (h a d sites)
  have sub : W⊆A \ D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hj i (mem_range.mp hi)
  have dis (U : Finset ℕ) (hu : U∈C) : Disjoint W U := disjoint_left.mpr (fun x hx hy =>
    (mem_sdiff.mp (sub hx)).2 (mem_biUnion.mpr ⟨U,hu,hy⟩))
  have fresh : W∉C := by
    intro h
    exact disjoint_left.mp (dis W h) (sites 0 hk) (sites 0 hk)
  have enlarge : Matching k (fun U => ¬APFree k U) A (insert W C) := by
    constructor
    · intro U h
      rcases mem_insert.mp h with rfl | hu
      · exact ⟨sub.trans sdiff_subset,(card_image_le.trans_eq (card_range _)),bad⟩
      · exact hC.1 U hu
    · intro U hu V hv ne
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact (ne rfl).elim
      · exact dis V hv
      · exact (dis U hu).symm
      · exact hC.2 U hu V hv ne
  have h := enlarge.card_le
  rw [card_insert_of_notMem fresh,hsize] at h
  omega

/-- A finite all-length transfer in terms of genuine ordinary matching numbers. -/
theorem matching_transfer {k M : ℕ} (hk : 2≤k) (hM : M≤(k-1)*q)
    (units : ∀ j : ℕ, 0<j → j≤2*(k-1) → j.Coprime q) (A : Finset (ZMod q)) :
    M*A.card ≤ q*r k M + M*k*∑ p∈family k q,
      matchingNumber k (fun U => ¬APFree k U) (A.image (fold p.1 p.2)) := by
  classical
  choose D size free using fun p : ℕ × ℕ =>
    exists_ordinary_cover (k:=k) (by omega) (A.image (fold p.1 p.2))
  have h := separate_cover_transfer hk hM units A D (fun p _ => free p)
  have total := sum_le_sum (s:=family k q) (fun p _ => size p)
  rw [← Finset.mul_sum] at total
  exact h.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left M total) _)

end Erdos142General.Folds
