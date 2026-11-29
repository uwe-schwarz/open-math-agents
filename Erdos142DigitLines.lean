import Erdos142GeneralPacking
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.Basic

/-! Counting ordinary integer progressions along digit lines. Each change of
the integer intercept starts a new piece. -/

noncomputable section
namespace Erdos142DigitLines
open Finset Erdos142General

/-- Pulling a cap back along an injective signed affine map preserves progression-freeness. -/
theorem affine_free {k : ℕ} (hk : 0<k) {A I : Finset ℕ} (free : APFree k A)
    (z : ℕ → ℕ) (d c : ℤ) (hd : d≠0)
    (hit : ∀ i∈I, z i∈A ∧ (z i:ℤ)=c+(i:ℤ)*d) : APFree k I := by
  intro a h contained
  have data (j : ℕ) (hj : j<k) := hit _ (contained j hj)
  cases d with
  | ofNat u =>
    have uz : u≠0 := by intro e; apply hd; simp [e]
    have hzero : h*u=0 := free (z a) (h*u) (by
      intro j hj
      have e0 := (data 0 hk).2
      simp only [zero_mul,add_zero] at e0
      have eq : z a+j*(h*u)=z (a+j*h) := by
        zify
        rw [e0,(data j hj).2]
        push_cast
        simp only [Int.ofNat_eq_natCast]
        ring
      exact eq ▸ (data j hj).1)
    exact (Nat.mul_eq_zero.mp hzero).resolve_right uz
  | negSucc u =>
    let l := k-1
    have hl : l<k := by dsimp [l]; omega
    have hzero : h*(u+1)=0 := free (z (a+l*h)) (h*(u+1)) (by
      intro j hj
      have hjl : j≤l := by dsimp [l]; omega
      have je : l-j<k := by omega
      have eq : z (a+l*h)+j*(h*(u+1))=z (a+(l-j)*h) := by
        zify
        rw [(data l hl).2,(data (l-j) je).2]
        push_cast [Nat.cast_sub hjl,Int.negSucc_eq]
        ring
      exact eq ▸ (data (l-j) je).1)
    exact (Nat.mul_eq_zero.mp hzero).resolve_right (by omega)

private theorem count_labels (M : ℕ) (label : ℕ → ℤ) (cost : ℕ → ℕ)
    (h : ∀ j, label (j+1)≠label j → 1≤cost j) :
    ((range (M+1)).image label).card ≤ 1+∑ j∈range M, cost j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [range_add_one (n:=m+1),image_insert,sum_range_succ]
    by_cases e : label (m+1)=label m
    · rw [card_insert_of_mem (e ▸ mem_image_of_mem _ (mem_range.mpr (by omega : m<m+1)))]
      omega
    · have hc := h m e
      exact (card_insert_le _ _).trans (by omega)

theorem window {k M : ℕ} (hk : 0<k) {A : Finset ℕ} (free : APFree k A)
    (z : ℕ → ℕ) (d : ℤ) (hd : d≠0) (cost : ℕ → ℕ)
    (h : ∀ j, (z (j+1):ℤ)≠z j+d → 1≤cost j) :
    (∑ j∈range M, if z j∈A then 1 else 0) ≤ r k M*(1+∑ j∈range M, cost j) := by
  classical
  let label := fun j : ℕ => (z j:ℤ)-(j:ℤ)*d
  let B := (range M).filter (fun j => z j∈A)
  have ct := card_le_mul_card_image_of_maps_to (s:=B) (t:=(range M).image label)
    (f:=label) (fun j hj => mem_image_of_mem _ (mem_filter.mp hj).1) (r k M) (by
      intro c _
      apply le_r (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1)
      apply affine_free hk free z d c hd
      intro j hj
      obtain ⟨mem,eq⟩ := mem_filter.mp hj
      exact ⟨(mem_filter.mp mem).2,by dsimp [label] at eq; omega⟩)
  have labels := count_labels M label cost (fun j ne => h j (by
    intro e
    apply ne
    dsimp [label]
    rw [e]
    ring))
  have monot := card_le_card (image_subset_image (range_mono (show M≤M+1 by omega)) :
    (range M).image label ⊆ (range (M+1)).image label)
  simpa only [sum_boole,Nat.cast_id,B] using ct.trans (Nat.mul_le_mul_left _ (monot.trans labels))

/-- Reading the standard representatives of the digits in base q. -/
def digit {q D : ℕ} (x : Fin D → ZMod q) : ℕ := Behrend.map q (fun i => (x i).val)

def vector {q D : ℕ} (v : Fin D → ℤ) : Fin D → ZMod q := fun i => (v i:ZMod q)

def slope (q : ℕ) {D : ℕ} (v : Fin D → ℤ) : ℤ := ∑ i, v i*(q:ℤ)^i.val

/-- A short nonzero signed digit step changes the integer readout. -/
theorem nonzero_slope {q D H : ℕ} (hH : H<q) {v : Fin D → ℤ}
    (nz : v≠0) (bounded : ∀i, |v i|≤(H:ℤ)) : slope q v≠0 := by
  intro e
  let a := fun i : Fin D => (v i).toNat
  let b := fun i : Fin D => (-(v i)).toNat
  have small (i) : a i<q ∧ b i<q := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bounded i)
    dsimp [a,b]
    omega
  have vd (i) : v i=(a i:ℤ)-(b i:ℤ) := (v i).toNat_sub_toNat_neg.symm
  have eq : Behrend.map q a=Behrend.map q b := by
    apply Nat.cast_injective (R:=ℤ)
    simp only [Behrend.map_apply,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib]
    simpa only [slope,vd,sub_mul] using e
  apply nz
  have values := Behrend.map_injOn (fun i => (small i).1) (fun i => (small i).2) eq
  funext i
  rw [vd,congrFun values i,sub_self]
  rfl

private def bad {q : ℕ} (H : ℕ) (x : ZMod q) : ℕ :=
  (if x.val<H then 1 else 0)+(if q-H≤x.val then 1 else 0)

private def cost {q D : ℕ} (H : ℕ) (v : Fin D → ℤ) (x : Fin D → ZMod q) : ℕ :=
  ∑ i, if v i=0 then 0 else bad H (x i)

private theorem step {q D H : ℕ} [Fact q.Prime] {v : Fin D → ℤ}
    (bounded : ∀i, |v i|≤(H:ℤ)) (x : Fin D → ZMod q) (h : cost H v x=0) :
    (digit (x+vector v):ℤ)=digit x+slope q v := by
  have coord (i : Fin D) : (((x+vector (q:=q) v) i).val:ℤ)=((x i).val:ℤ)+v i := by
    by_cases e : v i=0
    · simp [vector,e]
    have bound := single_le_sum (f:=fun i : Fin D => if v i=0 then 0 else bad H (x i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    change _ ≤ cost H v x at bound
    simp only [h,e,ite_false] at bound
    have lo : H≤(x i).val := by
      by_contra! small
      simp [bad,small] at bound
    have hi : (x i).val<q-H := by
      by_contra! big
      simp [bad,big] at bound
    have vv := abs_le.mp (bounded i)
    have av : 0≤((x i).val:ℤ)+v i := by omega
    have bv : ((x i).val:ℤ)+v i<q := by omega
    have ec : ((((x i).val:ℤ)+v i:ℤ):ZMod q)=x i+(v i:ZMod q) := by simp
    change ((x i+(v i:ZMod q)).val:ℤ)=((x i).val:ℤ)+v i
    rw [←ec,ZMod.val_intCast,Int.emod_eq_of_lt av bv]
  simp only [digit,Behrend.map_apply,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,slope,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [coord,add_mul]

private theorem bad_sum {q H : ℕ} [Fact q.Prime] (hH : H<q) :
    (∑ x : ZMod q, bad H x) ≤ 2*H := by
  classical
  let L := (univ : Finset (ZMod q)).filter (fun x => x.val<H)
  let R := (univ : Finset (ZMod q)).filter (fun x => q-H≤x.val)
  have low : L.card≤H := by
    have sub : L.image ZMod.val ⊆ range H := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp hx).2
    simpa only [card_image_of_injective _ (ZMod.val_injective q),card_range] using card_le_card sub
  have high : R.card≤H := by
    let f := fun x : ZMod q => q-1-x.val
    have inj : Function.Injective f := by
      intro x y eq
      apply ZMod.val_injective q
      have := ZMod.val_lt x
      have := ZMod.val_lt y
      dsimp [f] at eq
      omega
    have sub : R.image f ⊆ range H := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have bound := (mem_filter.mp hx).2
      have := ZMod.val_lt x
      apply mem_range.mpr
      dsimp [f]
      omega
    simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub
  simp only [bad,sum_add_distrib,sum_boole,Nat.cast_id]
  change L.card+R.card≤2*H
  omega

private theorem cost_sum {q D H : ℕ} [Fact q.Prime] (hH : H<q) {v : Fin D → ℤ}
    (bounded : ∀i, |v i|≤(H:ℤ)) (x : Fin D → ZMod q) :
    (∑ t : ZMod q, cost H v (x+t • vector (q:=q) v)) ≤ D*(2*H) := by
  classical
  unfold cost
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin D, 2*H := by
      apply sum_le_sum
      intro i _
      by_cases ez : v i=0
      · simp [ez]
      · have nz : (v i:ZMod q)≠0 := by
          intro z
          apply ez
          exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
            ((bounded i).trans_lt (by exact_mod_cast hH))
        let g := fun t : ZMod q => x i + t*(v i:ZMod q)
        have inject : Function.Injective g := by
          intro a b hab
          exact mul_right_cancel₀ nz (add_left_cancel hab)
        let e := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp inject)
        simp only [ez,ite_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vector]
        exact (Equiv.sum_comp e (bad H)).trans_le (bad_sum hH)
    _ = _ := by simp

private def mark {q D : ℕ} (A : Finset ℕ) (x : Fin D → ZMod q) : ℕ :=
  if digit x ∈ A then 1 else 0

theorem orbit {q D H k M : ℕ} [Fact q.Prime] (hH : H<q) (hk : 0<k) {v : Fin D → ℤ}
    (nv : v≠0) (bounded : ∀i, |v i|≤(H:ℤ)) (x : Fin D → ZMod q)
    {A : Finset ℕ} (free : APFree k A) :
    M*(∑ t : ZMod q, mark A (x+t • vector (q:=q) v)) ≤
      r k M * (q+M*(D*(2*H))) := by
  classical
  let w := vector (q:=q) v
  let f := fun t : ZMod q => x+t • w
  have next (t : ZMod q) (j : ℕ) : f (t+((j+1:ℕ):ZMod q))=f (t+j)+w := by
    simp [f,add_smul,add_assoc]
  have each (t : ZMod q) := window (M:=M) hk free (fun j : ℕ => digit (f (t+j)))
    (slope q v) (nonzero_slope hH nv bounded) (fun j : ℕ => cost H v (f (t+j))) (by
      intro j ne
      by_contra! zero
      apply ne
      rw [next]
      exact step bounded _ (by omega))
  have mass (j : ℕ) : (∑ t : ZMod q, mark A (f (t+j)))=∑ t : ZMod q, mark A (f t) :=
    Equiv.sum_comp (Equiv.addRight (j:ZMod q)) (fun t => mark A (f t))
  have edges (j : ℕ) : (∑ t : ZMod q, cost H v (f (t+j)))≤D*(2*H) :=
    (Equiv.sum_comp (Equiv.addRight (j:ZMod q)) (fun t => cost H v (f t))).trans_le
      (cost_sum hH bounded x)
  calc
    _ = ∑ t : ZMod q, ∑ j∈range M, mark A (f (t+j)) := by rw [sum_comm]; simp [mass,f,w]
    _ ≤ ∑ t : ZMod q, r k M*(1+∑ j∈range M, cost H v (f (t+j))) :=
      sum_le_sum (fun t _ => each t)
    _ = r k M * (q+∑ j∈range M, ∑ t : ZMod q, cost H v (f (t+j))) := by
      rw [←mul_sum,sum_add_distrib,sum_comm (s:=univ) (t:=range M)]
      simp [ZMod.card]
    _ ≤ _ := by
      gcongr
      exact (sum_le_sum (g:=fun _ : ℕ => D*(2*H)) (fun j _ => edges j)).trans (by simp)

/-- Transfer the interval extremum to any union of parallel digit lines.
The relative loss is at most 1 + 2MDH/q. -/
theorem flat {q D H k M : ℕ} [Fact q.Prime] (hH : H<q) (hk : 0<k)
    {v : Fin D → ℤ} (nv : v≠0) (bounded : ∀i, |v i|≤(H:ℤ))
    (S : Finset (Fin D → ZMod q)) (closed : ∀ x∈S, ∀ t : ZMod q, x+t • vector v∈S)
    {A : Finset ℕ} (free : APFree k A) :
    q*M*(S.filter (fun x => digit x∈A)).card ≤ r k M*(q+M*(D*(2*H)))*S.card := by
  classical
  let w := vector (q:=q) v
  let B := S.filter (fun x => digit x∈A)
  have per (t : ZMod q) : (∑ x∈S, mark A (x+t • w))=B.card := by
    let f := fun x : Fin D → ZMod q => x+t • w
    have inj : Function.Injective f := fun _ _ e => add_right_cancel e
    have eq : S.image f=S := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun x hx => closed x hx t)) (by rw [card_image_of_injective _ inj])
    calc
      _ = ∑ y∈S.image f, mark A y := by rw [sum_image (fun _ _ _ _ e => inj e)]
      _ = _ := by rw [eq]; simp only [mark,sum_boole,Nat.cast_id,B]
  calc
    _ = ∑ x∈S, M*(∑ t : ZMod q, mark A (x+t • w)) := by
      rw [←mul_sum,sum_comm]
      simp only [per,sum_const,card_univ,ZMod.card,nsmul_eq_mul,B]
      simp only [Nat.cast_id]
      ac_rfl
    _ ≤ ∑ _x∈S, r k M*(q+M*(D*(2*H))) := sum_le_sum (fun x _ => orbit hH hk nv bounded x free)
    _ = _ := by simp [mul_comm]

end Erdos142DigitLines
