import Erdos142SubGolden
import Erdos142DensityCells

/-! A nonlinear Roth-number dilation estimate. Eight translated subintervals
of one extremizer retain its progression exclusions. Their new positions
leave room for a ninth, independently chosen progression-free set. -/

namespace Erdos142LeafPacking
open Finset Filter Erdos142Partial Erdos142DensityCells

private def src : Fin 9 → ℕ := ![2799744,0,0,2799744,10319648,0,7519904,19759968,0]
private def dst : Fin 9 → ℕ := ![0,3840768,10481280,13281024,30600112,34449796,
  44069548,49839616,42140477]
private def width (i : Fin 9) := if i.val = 8 then 4000 else 1920384

private theorem fits : ∀ i, dst i + width i ≤ 51760000 := by decide
private theorem apart : ∀ i j, i ≠ j → dst i+width i ≤ dst j ∨ dst j+width j ≤ dst i := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem diagram : ∀ i j k,
    dst i+width i+dst k+width k ≤ dst j+dst j ∨
    dst j+width j+dst j+width j ≤ dst i+dst k ∨
    (i=j ∧ j=k) ∨
    (i.val≠8 ∧ j.val≠8 ∧ k.val≠8 ∧
      dst i+dst k+src j+src j=src i+src k+dst j+dst j ∧
      (src i+width i≤src j ∨ src j+width j≤src i ∨
        src k+width k≤src j ∨ src j+width j≤src k)) := by decide

/-- The interval labels and their common output container. Label eight has an independent source. -/
structure Layout where
  src : Fin 9 → ℕ
  dst : Fin 9 → ℕ
  width : Fin 9 → ℕ
  span : ℕ

namespace Layout
variable (L : Layout)

/-- The geometric conditions exclude a mixed progression or recover an original one. -/
def CompatibleFor (same : Fin 9 → Prop) (i j k : Fin 9) : Prop :=
    L.dst i+L.width i+L.dst k+L.width k ≤ L.dst j+L.dst j ∨
    L.dst j+L.width j+L.dst j+L.width j ≤ L.dst i+L.dst k ∨
    (i=j ∧ j=k) ∨
    (same i ∧ same j ∧ same k ∧
      L.dst i+L.dst k+L.src j+L.src j=L.src i+L.src k+L.dst j+L.dst j ∧
      (L.src i+L.width i≤L.src j ∨ L.src j+L.width j≤L.src i ∨
        L.src k+L.width k≤L.src j ∨ L.src j+L.width j≤L.src k))

abbrev Compatible := L.CompatibleFor (fun i => i.val≠8)
abbrev AllCompatible := L.CompatibleFor (fun _ => True)

def part (n : ℕ) (A E : Finset ℕ) (i : Fin 9) : Finset ℕ :=
  (range (L.width i*n)).filter (fun t => L.src i*n+t ∈ if i.val=8 then E else A)

private def block (n : ℕ) (A E : Finset ℕ) (i : Fin 9) : Finset ℕ :=
  (part L n A E i).image (fun t => L.dst i*n+t)

private theorem point {n : ℕ} {A E : Finset ℕ} {i : Fin 9} {x : ℕ}
    (hx : x ∈ block L n A E i) :
    ∃ t, t < L.width i*n ∧ (L.src i*n+t ∈ if i.val=8 then E else A) ∧ x=L.dst i*n+t := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  exact ⟨t,mem_range.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2,rfl⟩

private theorem packingAux (same : Fin 9 → Prop)
    (fits : ∀ i, L.dst i+L.width i≤L.span)
    (apart : ∀ i j, i≠j → L.dst i+L.width i≤L.dst j ∨ L.dst j+L.width j≤L.dst i)
    (diagram : ∀ i j k, CompatibleFor L same i j k)
    (n : ℕ) (A E : Finset ℕ) (guard : ∀ i : Fin 9, same i → (if i.val=8 then E else A)=A)
    (af : ThreeAPFree (A : Set ℕ)) (ef : ThreeAPFree (E : Set ℕ)) :
    ∑ i : Fin 9, (part L n A E i).card ≤ rothNumberNat (L.span*n) := by
  let S := univ.biUnion (block L n A E)
  have disj : ∀ i ∈ (univ : Finset (Fin 9)), ∀ j ∈ (univ : Finset (Fin 9)), i≠j →
      Disjoint (block L n A E i) (block L n A E j) := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,hu,_,xu⟩ := point L hx
    obtain ⟨v,hv,_,xv⟩ := point L hy
    rcases apart i j hij with h|h <;> have H := Nat.mul_le_mul_right n h <;>
      simp only [Nat.add_mul] at H <;> omega
  have inside : S ⊆ range (L.span*n) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨t,ht,_,rfl⟩ := point L hi
    have H := Nat.mul_le_mul_right n (fits i)
    simp only [Nat.add_mul] at H
    exact mem_range.mpr (by omega)
  have free : ThreeAPFree (S : Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
    obtain ⟨u,hu,au,rfl⟩ := point L hi
    obtain ⟨v,hv,av,rfl⟩ := point L hj
    obtain ⟨w,hw,aw,rfl⟩ := point L hk
    rcases diagram i j k with H|H|⟨ij,jk⟩|⟨I,J,K,F,G⟩
    · have h := Nat.mul_le_mul_right n H
      simp only [Nat.add_mul] at h
      omega
    · have h := Nat.mul_le_mul_right n H
      simp only [Nat.add_mul] at h
      omega
    · subst j
      subst k
      have f : ThreeAPFree ((if i.val=8 then E else A : Finset ℕ) : Set ℕ) := by
        split <;> assumption
      have s := f au av aw (by omega)
      omega
    · rw [guard i I] at au
      rw [guard j J] at av
      rw [guard k K] at aw
      have h := congrArg (· * n) F
      simp only [Nat.add_mul] at h
      have h₁ := af au av aw (by omega)
      have h₂ : L.src k*n+w=L.src j*n+v := by omega
      rcases G with g|g|g|g <;> have b := Nat.mul_le_mul_right n g <;>
        simp only [Nat.add_mul] at b <;> omega
  have card : S.card = ∑ i : Fin 9, (part L n A E i).card := by
    rw [show S=univ.biUnion (block L n A E) from rfl, card_biUnion disj]
    exact sum_congr rfl (fun i _ => card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e))
  exact card ▸ free.le_addRothNumber inside

theorem packing
    (fits : ∀ i, L.dst i+L.width i≤L.span)
    (apart : ∀ i j, i≠j → L.dst i+L.width i≤L.dst j ∨ L.dst j+L.width j≤L.dst i)
    (diagram : ∀ i j k, L.Compatible i j k) (n : ℕ) (A E : Finset ℕ)
    (af : ThreeAPFree (A : Set ℕ)) (ef : ThreeAPFree (E : Set ℕ)) :
    ∑ i : Fin 9, (L.part n A E i).card ≤ rothNumberNat (L.span*n) :=
  L.packingAux _ fits apart diagram n A E (fun _ hi => ite_eq_right hi) af ef

/-- All nine intervals are translated from the same progression-free input. -/
theorem packing_all
    (fits : ∀ i, L.dst i+L.width i≤L.span)
    (apart : ∀ i j, i≠j → L.dst i+L.width i≤L.dst j ∨ L.dst j+L.width j≤L.dst i)
    (diagram : ∀ i j k, L.AllCompatible i j k) (n : ℕ) (A : Finset ℕ)
    (af : ThreeAPFree (A : Set ℕ)) :
    ∑ i : Fin 9, (L.part n A A i).card ≤ rothNumberNat (L.span*n) :=
  L.packingAux _ fits apart diagram n A A (by simp) af af

private theorem part_mass_aux {n : ℕ} {A E : Finset ℕ} {i : Fin 9}
    (hi : (if i.val=8 then E else A)=A) :
    (part L n A E i).card = mass A (L.src i*n) (L.width i*n) := by
  let S := part L n A E i
  have imageEq : S.image (fun t => L.src i*n+t) = A ∩ Ico (L.src i*n) (L.src i*n+L.width i*n) := by
    ext y
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have T := mem_range.mp (mem_filter.mp ht).1
      have M := (mem_filter.mp ht).2
      simp only [hi] at M
      exact mem_inter.mpr ⟨M,mem_Ico.mpr (by omega)⟩
    · intro h
      obtain ⟨ha,hy⟩ := mem_inter.mp h
      obtain ⟨lo,up⟩ := mem_Ico.mp hy
      refine mem_image.mpr ⟨y-L.src i*n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      simpa [hi,Nat.add_sub_of_le lo] using ha
  rw [mass,←imageEq]
  exact (card_image_of_injective S (fun _ _ e => Nat.add_left_cancel e)).symm

theorem part_mass {n : ℕ} {A E : Finset ℕ} {i : Fin 9} (hi : i.val≠8) :
    (L.part n A E i).card = mass A (L.src i*n) (L.width i*n) :=
  L.part_mass_aux (ite_eq_right hi)

theorem part_mass_all (n : ℕ) (A : Finset ℕ) (i : Fin 9) :
    (L.part n A A i).card = mass A (L.src i*n) (L.width i*n) :=
  L.part_mass_aux (by simp)

end Layout

private def fixed : Layout := ⟨src,dst,width,51760000⟩
private abbrev part := fixed.part
private abbrev packing := fixed.packing fits apart diagram
private theorem part_mass {n : ℕ} {A E : Finset ℕ} {i : Fin 9} (hi : i.val≠8) :
    (part n A E i).card = mass A (src i*n) (width i*n) := fixed.part_mass hi

private theorem mass_bound {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (t w : ℕ) : mass A t w ≤ rothNumberNat w := by
  have sf : ThreeAPFree ((A ∩ Ico t (t+w) : Finset ℕ) : Set ℕ) :=
    fun _ hx _ hy _ hz e => free (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 e
  have h := sf.le_addRothNumber (inter_subset_right : A ∩ Ico t (t+w) ⊆ Ico t (t+w))
  simpa [mass,addRothNumber_Ico] using h

theorem crop {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (t u v s m : ℕ) (hs : s=0 ∨ s=v) :
    mass A (t*m) ((u+v)*m) ≤ mass A ((t+s)*m) (u*m) + rothNumberNat (v*m) := by
  rcases hs with hs|hs <;> subst s
  · rw [Nat.add_zero, Nat.add_mul, mass_add]
    exact Nat.add_le_add_left (mass_bound free _ _) _
  · rw [Nat.add_comm u v,Nat.add_mul,mass_add,Nat.add_mul]
    have h := mass_bound free (t*m) (v*m)
    omega

private def first (i : Fin 9) := if i.val=7 then 617499 else 0
private def second (i : Fin 9) := if i.val=4 ∨ i.val=6 then 234997 else 0
private def third (i : Fin 9) := if i.val=0 ∨ i.val=3 ∨ i.val=4 then 87492 else 0

private theorem decomposition : ∀ i : Fin 9, src i = (first i+second i+third i)*32 := by decide

private theorem leaf_lower {n : ℕ} {A E : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (sub : A ⊆ range (32000000*n)) {i : Fin 9} (hi : i.val≠8) :
    A.card ≤ (part n A E i).card+rothNumberNat (617499*(32*n))+
      rothNumberNat (234997*(32*n))+rothNumberNat (87492*(32*n)) := by
  let m := 32*n
  have h₁ := crop free 0 382501 617499 (first i) m (by unfold first; split <;> simp)
  have h₂ := crop free (first i) 147504 234997 (second i) m (by unfold second; split <;> simp)
  have h₃ := crop free (first i+second i) 60012 87492 (third i) m (by unfold third; split <;> simp)
  have all : mass A 0 (32000000*n) = A.card := by
    simp [mass,Finset.inter_eq_left.mpr sub]
  rw [part_mass hi,decomposition]
  have length : width i = 1920384 := by simp [width,hi]
  rw [length]
  simp only [Nat.zero_add,Nat.zero_mul] at h₁
  norm_num at h₁ h₂ h₃
  dsimp [m] at h₁ h₂ h₃
  rw [←Nat.mul_assoc 1000000 32,show 1000000*32=32000000 by decide,all] at h₁
  rw [←Nat.mul_assoc 60012 32,show 60012*32=1920384 by decide] at h₃
  rw [Nat.mul_assoc (first i+second i+third i) 32 n]
  omega

theorem blocks (a n : ℕ) : rothNumberNat (a*n) ≤ a*rothNumberNat n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

theorem doubled (x b m : ℕ) (room : 3*x≤b) :
    2*rothNumberNat (x*m) ≤ rothNumberNat (b*m) := by
  have h := roth_two_clusters (x*m) (x*m)
  have fit := Nat.mul_le_mul_right m room
  rw [max_self] at h
  exact (show 2*rothNumberNat (x*m)=rothNumberNat (x*m)+rothNumberNat (x*m) by omega) ▸
    h.trans (rothNumberNat.monotone (by rw [Nat.mul_assoc] at fit; omega))

private theorem last_part {n : ℕ} {A E : Finset ℕ} (sub : E ⊆ range (4000*n)) :
    part n A E 8 = E := by
  have sw : width (8 : Fin 9)=4000 := by decide
  have ss : src (8 : Fin 9)=0 := by decide
  have ei : (8 : Fin 9).val=8 := by decide
  ext t
  change t ∈ (range (width 8*n)).filter (fun v => src 8*n+v ∈ if (8 : Fin 9).val=8 then E else A) ↔ t∈E
  rw [mem_filter,mem_range,sw,ss,Nat.zero_mul,Nat.zero_add,ite_eq_left ei]
  exact ⟨fun h => h.2,fun h => ⟨mem_range.mp (sub h),h⟩⟩

/-- A finite full-scale comparison using the eight inherited leaves and the independent ninth set. -/
theorem finite_growth (n : ℕ) :
    (80000000000000008001)*rothNumberNat (32000000*n) ≤
      80000000000000008000*rothNumberNat (51760000*n) := by
  let m := 32*n
  let R := fun j => rothNumberNat (j*m)
  let X := R 1000000
  let Y := R 1617500
  let D := Y-X
  let tail := R 617499 + R 234997 + R 87492
  have mono : Monotone R := fun _ _ h => rothNumberNat.monotone (Nat.mul_le_mul_right _ h)
  have top : X+D=Y := Nat.add_sub_of_le (mono (by decide : 1000000 ≤ 1617500))
  have d₁ := Erdos142SubGolden.increment (u:=382501) (v:=617499) (by decide) m
  have d₂ := Erdos142SubGolden.increment (u:=147504) (v:=234997) (by decide) m
  have d₃ := Erdos142SubGolden.increment (u:=60012) (v:=87492) (by decide) m
  change R 617499-R 382501 ≤ 234998*D at d₁
  change R 234997-R 147504 ≤ 87493*(R 617499-R 382501) at d₂
  change R 87492-R 60012 ≤ 27480*(R 234997-R 147504) at d₃
  have p₁ : 2*R 382501 ≤ Y := doubled _ _ m (by decide)
  have p₂ : 2*R 147504 ≤ R 617499 := doubled _ _ m (by decide)
  have p₃ : 2*R 60012 ≤ R 234997 := doubled _ _ m (by decide)
  have shrink : 8*tail ≤ 7*X+10000000000000000*D := by
    dsimp only [tail]
    omega
  obtain ⟨A,subA,sizeA,freeA⟩ := rothNumberNat_spec (32000000*n)
  obtain ⟨E,subE,sizeE,freeE⟩ := rothNumberNat_spec (4000*n)
  have ex : A.card=X := by simpa only [X,R,m,←Nat.mul_assoc] using sizeA
  have out := packing n A E freeA freeE
  change ∑ i : Fin 9, (part n A E i).card ≤ rothNumberNat (51760000*n) at out
  let t := X-tail
  have each (i : Fin 9) : (if i.val=8 then E.card else t) ≤ (part n A E i).card := by
    split_ifs with hi
    · have eq : i=8 := Fin.ext hi
      subst i
      rw [last_part subE]
    · have low := leaf_lower (E:=E) freeA subA hi
      rw [ex] at low
      change X ≤ (part n A E i).card + R 617499 + R 234997 + R 87492 at low
      dsimp only [t,tail]
      omega
  have total := (sum_le_sum (fun i _ => each i)).trans out
  have sumeq : (∑ i : Fin 9, if i.val=8 then E.card else t) = 8*t+E.card := by
    simp [Fin.sum_univ_succ]
    ring
  rw [sumeq] at total
  have ey : rothNumberNat (51760000*n)=Y := by simp only [Y,R,m,←Nat.mul_assoc]
  rw [ey] at total
  have hole : X ≤ 8000*E.card := by
    rw [sizeE]
    dsimp only [X,R,m]
    simpa only [←Nat.mul_assoc] using blocks 8000 (4000*n)
  have root : rothNumberNat (32000000*n)=X := sizeA.symm.trans ex
  rw [root,ey]
  dsimp only [t] at total
  omega

/-- At the fixed dilation 647/400, the unrestricted Roth number grows
by a uniform multiplicative factor greater than one at every large scale. -/
theorem growth : ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop,
    c*rothNumberNat N ≤ rothNumberNat (647*N/400) := by
  let q : ℕ := 80000000000000008000
  have rat : (1:ℝ) < ((q+1:ℕ):ℝ)/q := by norm_num [q]
  obtain ⟨c,hc,hc'⟩ := exists_between rat
  refine ⟨c,hc,?_⟩
  have h := roth_growth_eventually (a:=51760000) (b:=32000000) (by decide)
    (q:=q) (p:=q+1) (by decide) finite_growth hc'
  filter_upwards [h] with N hN
  rwa [show 51760000*N/32000000=647*N/400 by omega] at hN

end Erdos142LeafPacking
