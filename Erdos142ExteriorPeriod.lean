import Erdos142HalfExterior
import Erdos142CircularSeams
import Erdos142SumsetModel
import Erdos142SparsePeriodic

/-! # Periodic gluing after deleting exterior incidences

A cover of the two nonzero wrap defects at a single period suffices for
every shorter window and every upper-digit cap at that same period. -/
namespace Erdos142ExteriorPeriod

open Finset Erdos142General Erdos142General.Periodic Erdos142HalfExterior
open scoped Classical

/-- All modular midpoints on the retained interval are ordinary midpoints. -/
theorem lift {k T : ℕ} (hk : 3≤k) (hT : 0<T) (A : Finset ℕ) (fit : A⊆range T)
    (free : APFree k A)
    (cover : ∀x∈A, ∀y∈A, ∀z∈A, 2*(y:ℤ)-x-z≠(T:ℤ) ∧ 2*(y:ℤ)-x-z≠ -(T:ℤ)) :
    CyclicFree k (T-1) T (A.image (fun x : ℕ => (x:ZMod T))) := by
  classical
  let _ : NeZero T := ⟨hT.ne'⟩
  intro a d hd sites
  let u (j : ℕ) : ZMod T := a+((j*d:ℕ):ZMod T)
  let v (j : ℕ) := (u j).val
  have inside (j : ℕ) (hj : j<k) : v j∈A := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (sites j hj)
    change (x:ZMod T)=u j at eq
    simpa only [v,←eq,ZMod.val_natCast_of_lt (mem_range.mp (fit hx))] using hx
  have next (j : ℕ) (hj : j+2<k) : v j+v (j+2)=2*v (j+1) := by
    have modEq : (v j:ZMod T)+(v (j+2):ZMod T)=2*(v (j+1):ZMod T) := by
      simp only [v,ZMod.natCast_zmod_val,u]
      push_cast
      ring
    have cases := Erdos142CircularSeams.raw hT (ZMod.val_lt (u j))
      (ZMod.val_lt (u (j+1))) (ZMod.val_lt (u (j+2))) modEq
    change v j+v (j+2)=2*v (j+1) ∨ v j+v (j+2)=2*v (j+1)+T ∨
      2*v (j+1)=v j+v (j+2)+T at cases
    have ban := cover _ (inside j (by omega)) _ (inside (j+1) (by omega)) _ (inside _ hj)
    omega
  have flat := Erdos142SumsetModel.first_equal (by omega : 2≤k) free v inside next
  have eq : u 0=u 1 := ZMod.val_injective _ flat
  have zd : (d:ZMod T)=0 := by simpa [u] using eq.symm
  simpa [ZMod.val_natCast_of_lt (show d<T by omega)] using congrArg ZMod.val zd

/-- Vanishing of the incidence charge is exactly the absence of the two
nonzero wrap defects, even if the total far exterior is large. -/
theorem undamaged_iff {h s : ℕ} {A : Finset ℕ} (fit : A⊆range (2*h)) :
    damaged h s A=∅ ↔ ∀x∈A, ∀y∈A, ∀z∈A,
      2*(y:ℤ)-x-z≠((2*h+s:ℕ):ℤ) ∧ 2*(y:ℤ)-x-z≠ -((2*h+s:ℕ):ℤ) := by
  constructor
  · intro empty x hx y hy z hz
    have safe (u : ℕ) (hu : u∈A) : u∈A\damaged h s A := by simpa [empty] using hu
    exact ⟨fun e => no_wrap fit (safe x hx) (safe y hy) (safe z hz) (Or.inl e),
      fun e => no_wrap fit (safe x hx) (safe y hy) (safe z hz) (Or.inr e)⟩
  · intro no
    apply eq_empty_iff_forall_notMem.mpr
    intro z bad
    obtain ⟨hz,e,he,dist⟩ := mem_damaged.mp bad
    obtain ⟨pair,_⟩ := mem_filter.mp he
    obtain ⟨⟨y,x⟩,src,eq⟩ := mem_image.mp pair
    obtain ⟨hy,hx⟩ := mem_product.mp (mem_filter.mp src).1
    change 2*(y:ℤ)-x=e at eq
    have rules := no x hx y hy z hz
    omega

/-- For three terms the wrap test is exact: the original representatives are
a cap in the circle precisely when the exterior-incidence charge vanishes. -/
theorem cyclic_three_iff {h s : ℕ} (hh : 0<h) (A : Finset ℕ)
    (fit : A⊆range (2*h)) (free : APFree 3 A) :
    CyclicFree 3 (2*h+s-1) (2*h+s) (A.image (fun x : ℕ => (x:ZMod (2*h+s)))) ↔
      damaged h s A=∅ := by
  let T := 2*h+s
  let _ : NeZero T := ⟨by dsimp [T]; omega⟩
  have hT := NeZero.pos T
  have inT {u} (hu : u∈A) : u<T := by have := mem_range.mp (fit hu); dsimp [T]; omega
  rw [undamaged_iff fit]
  constructor
  · intro cap x hx y hy z hz
    have block (bad : 2*(y:ℤ)-x-z=(T:ℤ) ∨ 2*(y:ℤ)-x-z= -(T:ℤ)) : False := by
      have rel : (x:ZMod T)+(z:ZMod T)=2*(y:ZMod T) := by
        rcases (show x+z=2*y+T ∨ 2*y=x+z+T by omega) with eq|eq
        · simpa using congrArg (fun u : ℕ => (u:ZMod T)) eq
        · simpa using (congrArg (fun u : ℕ => (u:ZMod T)) eq).symm
      let d : ZMod T := (y:ZMod T)-x
      have zero := cap (x:ZMod T) d.val (by have := ZMod.val_lt d; omega) (by
        intro j hj
        interval_cases j
        · simpa using mem_image_of_mem (fun a : ℕ => (a:ZMod T)) hx
        · simpa [d] using mem_image_of_mem (fun a : ℕ => (a:ZMod T)) hy
        · have last : (x:ZMod T)+((2*d.val:ℕ):ZMod T)=(z:ZMod T) := by
            simp only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val,d]
            linear_combination -rel
          rw [last]
          exact mem_image_of_mem _ hz)
      have d0 : d=0 := by rw [←ZMod.natCast_zmod_val d,zero,Nat.cast_zero]
      have same : (y:ZMod T)=(x:ZMod T) := sub_eq_zero.mp d0
      have xy : y=x := by
        simpa only [ZMod.val_natCast_of_lt (inT hx),ZMod.val_natCast_of_lt (inT hy)]
          using congrArg ZMod.val same
      have := inT hz
      have := inT hy
      omega
    exact ⟨fun e => block (Or.inl e),fun e => block (Or.inr e)⟩
  · exact fun guard => lift (by decide) hT A (fun _ hx => mem_range.mpr (inT hx)) free guard

/-- At a prescribed slack the same deletion serves the entire cyclic model. -/
theorem at_period {k h : ℕ} (hk : 3≤k) (hh : 0<h) (s : ℕ)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A) :
    ∃C : Finset (ZMod (2*h+s)), CyclicFree k (2*h+s-1) (2*h+s) C ∧
      C.card+(damaged h s A).card=A.card := by
  classical
  let T := 2*h+s
  let _ : NeZero T := ⟨by dsimp [T]; omega⟩
  let D := A\damaged h s A
  have sub : D⊆A := sdiff_subset
  have hD : D⊆range T := sub.trans (fit.trans (range_mono (by dsimp [T]; omega)))
  refine ⟨D.image (fun x : ℕ => (x:ZMod T)), lift hk (NeZero.pos T) D hD
    (fun a d all => free a d (fun j hj => sub (all j hj))) ?_,?_⟩
  · intro x hx y hy z hz
    exact ⟨fun e => no_wrap fit hx hy hz (Or.inl e),fun e => no_wrap fit hx hy hz (Or.inr e)⟩
  · have inj : Set.InjOn (fun x : ℕ => (x:ZMod T)) (↑D) := by
      intro x hx y hy eq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (hD hx)),
        ZMod.val_natCast_of_lt (mem_range.mp (hD hy))] using congrArg ZMod.val eq
    rw [card_image_of_injOn inj]
    exact card_sdiff_add_card_eq_card (filter_subset ..)

/-- One period in any given slack window attains the exterior-incidence bound. -/
theorem choose_period {k h w : ℕ} (hk : 3≤k) (hh : 0<h) (hw : 0<w)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A) :
    ∃s<w, ∃C : Finset (ZMod (2*h+s)), CyclicFree k (2*h+s-1) (2*h+s) C ∧
      w*A.card≤w*C.card+A.card*(exterior h A).card := by
  obtain ⟨s,sw,pay⟩ := choose_shift (h:=h) hw A
  obtain ⟨C,cap,sz⟩ := at_period hk hh s A fit free
  refine ⟨s,sw,C,cap,?_⟩
  have id := congrArg (w*·) sz
  rw [Nat.mul_add] at id
  omega

/-- Every window of length at most (k−1)T has an admissible phase of the
periodic extension with at least the periodic density. -/
theorem crop {k T : ℕ} (hk : 2≤k) (hT : 0<T) (C : Finset (ZMod T))
    (free : CyclicFree k (T-1) T C) {M : ℕ} (width : M≤(k-1)*T) :
    M*C.card≤T*r k M := by
  classical
  let _ : NeZero T := ⟨hT.ne'⟩
  obtain ⟨b,hb⟩ := Erdos142SparsePeriodic.dense_phase M C
  refine hb.trans (Nat.mul_le_mul_left T (le_r (filter_subset ..) ?_))
  intro a d all
  have last := mem_range.mp (mem_filter.mp (all (k-1) (by omega))).1
  have short : d<T := by
    by_contra! big
    have e := Nat.mul_le_mul_left (k-1) big
    omega
  exact free (b+a) d (by omega) (fun j hj => by
    simpa only [Nat.cast_add,add_assoc] using (mem_filter.mp (all j hj)).2)

/-- Different residues may carry independently chosen high-digit caps. -/
theorem phase_free {k p : ℕ} (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (I : Finset ℕ) (B : ℕ→Finset ℕ)
    (quot : ∀i∈I, i/p∈B (i%p)) (cap : ∀c<p, APFree k (B c)) (b : ZMod p) :
    APFree k (I.filter (fun i : ℕ => b+(i:ZMod p)∈C)) := by
  classical
  let _ : NeZero p := ⟨hp.ne'⟩
  intro a d h
  have hd : d%p=0 := by
    apply free (b+a) (d%p) (by have := Nat.mod_lt d hp; omega)
    intro j hj
    have sel := (mem_filter.mp (h j hj)).2
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,add_assoc] using sel
  have hd' : d = p*(d/p) := by simpa [hd] using (Nat.mod_add_div d p).symm
  have hquot := cap (a%p) (Nat.mod_lt a hp) (a/p) (d/p) (by
    intro j hj
    have hf := quot _ (mem_filter.mp (h j hj)).1
    have hprod : j*d = p*(j*(d/p)) := by
      calc
        j*d = j*(p*(d/p)) := congrArg (j*·) hd'
        _ = _ := by ring
    simpa only [hprod,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left] using hf)
  simpa only [hquot,Nat.mul_zero] using hd'

/-- A common phase attains the mean mass for any signed weights on the source. -/
theorem weighted_witness {k p : ℕ} (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (I : Finset ℕ) (B : ℕ→Finset ℕ)
    (quot : ∀i∈I, i/p∈B (i%p)) (cap : ∀c<p, APFree k (B c)) (w : ℕ→ℝ) :
    ∃b : ZMod p, let W := I.filter (fun i : ℕ => b+(i:ZMod p)∈C);
      APFree k W ∧ (∑i∈I,w i)*C.card≤(p:ℝ)*(∑i∈W,w i) := by
  classical
  let _ : NeZero p := ⟨hp.ne'⟩
  let W (b : ZMod p) := I.filter (fun i : ℕ => b+(i:ZMod p)∈C)
  have shift (i : ℕ) :
      (∑b : ZMod p, if b+(i:ZMod p)∈C then w i else 0)=(C.card:ℝ)*w i := by
    have e := Equiv.sum_comp (Equiv.addRight (i:ZMod p)) (fun b => if b∈C then w i else 0)
    change (∑b : ZMod p, if b+(i:ZMod p)∈C then w i else 0)=(∑b : ZMod p,if b∈C then w i else 0) at e
    simpa [←sum_filter] using e
  obtain ⟨b,_,maxb⟩ := univ.exists_max_image (fun v => ∑i∈W v,w i) univ_nonempty
  refine ⟨b,phase_free hp C free I B quot cap b,?_⟩
  calc
    _ = ∑i∈I,∑v : ZMod p, if v+(i:ZMod p)∈C then w i else 0 := by
      simp only [shift,←mul_sum]; ring
    _ = ∑v : ZMod p,∑i∈W v,w i := by rw [sum_comm]; simp only [W,sum_filter]
    _ ≤ ∑_v : ZMod p,∑i∈W b,w i := sum_le_sum maxb
    _ = (p:ℝ)*(∑i∈W b,w i) := by simp [ZMod.card]

theorem sample_witness {k p : ℕ} (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (I : Finset ℕ) (B : ℕ→Finset ℕ)
    (quot : ∀i∈I, i/p∈B (i%p)) (cap : ∀c<p, APFree k (B c)) :
    ∃b : ZMod p, let W := I.filter (fun i : ℕ => b+(i:ZMod p)∈C);
      APFree k W ∧ I.card*C.card≤p*W.card := by
  obtain ⟨b,capb,sz⟩ := weighted_witness hp C free I B quot cap (fun _ => 1)
  refine ⟨b,capb,?_⟩
  simp only [sum_const,nsmul_eq_mul,mul_one] at sz
  exact_mod_cast sz

theorem sample_fibers {k p M : ℕ} (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (I : Finset ℕ) (B : ℕ→Finset ℕ) (fit : I⊆range M)
    (quot : ∀i∈I, i/p∈B (i%p)) (cap : ∀c<p, APFree k (B c)) :
    I.card*C.card≤p*r k M := by
  obtain ⟨b,hb,sz⟩ := sample_witness hp C free I B quot cap
  exact sz.trans (Nat.mul_le_mul_left _ (le_r ((filter_subset ..).trans fit) hb))

theorem sample {k p M : ℕ} (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (I B : Finset ℕ) (fit : I⊆range M)
    (quot : ∀i∈I, i/p∈B) (cap : APFree k B) :
    I.card*C.card≤p*r k M :=
  sample_fibers hp C free I (fun _ => B) fit quot (fun _ _ => cap)

private theorem fiber {p m M : ℕ} (hp : 0<p) (B : Finset ℕ) (fit : B⊆range m) (width : p*m≤M) :
    ∃I : Finset ℕ, I⊆range M ∧ (∀i∈I, i/p∈B) ∧ I.card=p*B.card ∧ (∀i∈I,i<p*m) := by
  let enc (w : ℕ×ℕ) := w.1+p*w.2
  let I := (range p ×ˢ B).image enc
  have bound {i} (hi : i∈I) : i<p*m := by
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := mem_image.mp hi
    obtain ⟨low,high⟩ := mem_product.mp mem
    have he := Nat.mul_le_mul_left p (mem_range.mp (fit high))
    rw [Nat.mul_succ] at he
    have := mem_range.mp low
    dsimp [enc] at he ⊢; omega
  refine ⟨I,fun _ hi => mem_range.mpr ((bound hi).trans_le width),?_,?_,fun _ => bound⟩
  · intro i hi
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := mem_image.mp hi
    obtain ⟨low,high⟩ := mem_product.mp mem
    simpa [enc,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (mem_range.mp low)] using high
  · have inj : Set.InjOn enc (↑(range p ×ˢ B)) := by
      rintro ⟨u,v⟩ huv ⟨x,y⟩ hxy eq
      change u+p*v=x+p*y at eq
      have ux : u=x := by
        simpa [Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp huv).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hxy).1)] using congrArg (·%p) eq
      exact Prod.ext ux (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel (ux ▸ eq)))
    simp [I,card_image_of_injOn inj]

/-- Periodic low digits multiply any ordinary high-digit cap, without extra padding. -/
theorem product {k p : ℕ} (hk : 2≤k) (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (n : ℕ) : C.card*r k n≤r k (p*n) := by
  obtain ⟨B,bf,bcap,bc⟩ := r_spec (by omega : 0<k) n
  obtain ⟨I,sub,quot,size,_⟩ := fiber hp B bf (le_refl (p*n))
  have use := sample hp C free I B sub quot bcap
  rw [size,bc,mul_assoc,mul_comm (r k n) C.card] at use
  exact Nat.le_of_mul_le_mul_left use hp

/-- The same period and cyclic cap control every output length, including a
partial final digit. The coefficients linearly interpolate adjacent interval
extrema in the high digit. -/
theorem interpolate {k p : ℕ} (hk : 2≤k) (hp : 0<p) (C : Finset (ZMod p))
    (free : CyclicFree k (p-1) p C) (m s : ℕ) (hs : s≤p) :
    C.card*((p-s)*r k m+s*r k (m+1)) ≤ p*r k (p*m+s) := by
  classical
  have monotone_step : r k m ≤ r k (m+1) := r_mono k (Nat.le_succ m)
  by_cases flat : r k (m+1)=r k m
  · rw [flat,←Nat.add_mul, Nat.sub_add_cancel hs,←Nat.mul_left_comm]
    exact Nat.mul_le_mul_left p ((product hk hp C free m).trans (r_mono k (by omega)))
  obtain ⟨B,bf,cap,bc⟩ := r_spec (by omega : 0<k) (m+1)
  have cf : B.erase m⊆range m := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have := mem_range.mp (bf hi)
    exact mem_range.mpr (by omega)
  have ce := le_r cf (fun a d hits => cap a d (fun j hj => (mem_erase.mp (hits j hj)).2))
  have mb : m∈B := by
    by_contra he
    rw [erase_eq_of_notMem he,bc] at ce
    omega
  have sizes := card_erase_add_one mb
  have small : (B.erase m).card=r k m := by omega
  have next : r k (m+1)=r k m+1 := by omega
  obtain ⟨I,sub,quot,size,lt⟩ := fiber hp (B.erase m) cf (show p*m≤p*m+s by omega)
  let J := (range s).image (fun x => p*m+x)
  have top {i} (hi : i∈J) : p*m ≤ i ∧ i < p*m+s ∧ i/p=m := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have low := mem_range.mp hj
    have quotient : (p*m+j)/p=m := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    exact ⟨by omega,by omega,quotient⟩
  have dis : Disjoint I J := disjoint_left.mpr (fun x hx hy => by have := lt x hx; have := (top hy).1; omega)
  have use := sample hp C free (I∪J) B (union_subset sub (fun _ hy => mem_range.mpr (top hy).2.1))
    (fun x hx => (mem_union.mp hx).elim (fun h => (mem_erase.mp (quot x h)).2)
      (fun h => (top h).2.2 ▸ mb)) cap
  have jc : J.card=s := by simp [J,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
  rw [card_union_of_disjoint dis,size,small,jc] at use
  rw [next, Nat.mul_succ,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hs,mul_comm C.card]
  exact use

/-- One shift yields the same lower estimate at every output length. -/
theorem transfer {k h w : ℕ} (hk : 3≤k) (hh : 0<h) (hw : 0<w)
    (A : Finset ℕ) (fit : A⊆range (2*h)) (free : APFree k A) :
    ∃s<w, ∃c : ℕ, w*A.card≤w*c+A.card*(exterior h A).card ∧
      (∀M≤(k-1)*(2*h+s), M*c≤(2*h+s)*r k M) ∧
      ∀m t, t≤2*h+s →
        c*((2*h+s-t)*r k m+t*r k (m+1))≤(2*h+s)*r k ((2*h+s)*m+t) := by
  obtain ⟨s,sw,C,cap,cost⟩ := choose_period hk hh hw A fit free
  exact ⟨s,sw,C.card,cost,fun _ len => crop (by omega) (by omega) C cap len,
    interpolate (by omega) (by omega) C cap⟩

end Erdos142ExteriorPeriod
