import Erdos142SumsetModel
import Mathlib.NumberTheory.Bertrand

/-! Sampling a rounded additive model on a short affine chart. -/

noncomputable section
namespace Erdos142HistogramModel
open Finset Erdos142General
open scoped Classical Pointwise

abbrev Triple := ℕ × ℕ × ℕ

/-- Ordered triples in a rounded model at which a false midpoint is created.
The first component is the middle. -/
def defects (B : Finset ℕ) (f : ℕ → ℕ) : Finset Triple :=
  (B ×ˢ (B ×ˢ B)).filter (fun w =>
    f w.2.1+f w.2.2=2*f w.1 ∧ w.2.1+w.2.2≠2*w.1)

theorem flip {U V : Type*} (X : Finset U) (Y : Finset V)
    (test : U→V→Prop) [∀ x y, Decidable (test x y)] :
    (∑x∈X,(Y.filter fun y => test x y).card) =
    ∑y∈Y,(X.filter fun x => test x y).card := by
  simp only [card_filter]
  apply sum_comm

def evaluate {q : ℕ} [Fact q.Prime] (x y : ZMod q) (ne : x≠y) :
    (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) where
  toFun c := (c.1*x+c.2,c.1*y+c.2)
  invFun z := ((z.1-z.2)/(x-y),z.1-(z.1-z.2)/(x-y)*x)
  left_inv c := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr ne] <;> ring
  right_inv c := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr ne] <;> ring

/-- Sampling an H-term affine progression inside a prime field bounds
the number of rounded model points in terms of spurious midpoint triples. -/
theorem chart {k q H : ℕ} [Fact q.Prime] (hk : 3≤k) (hH : H≤q)
    (B : Finset ℕ) (f : ℕ→ℕ) (free : APFree k B)
    (fit : ∀x∈B,2*f x<q) (inj : Set.InjOn f (↑B)) :
    (q-1)*H*B.card≤q^2*r k H+H^2*(defects B f).card := by
  classical
  let I := (range H).image (fun j : ℕ => (j:ZMod q))
  have iv {z : ZMod q} (hm : z∈I) : z.val<H := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have lt := mem_range.mp hj
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : j<q)] using lt
  have ic : I.card=H := by
    have hi : Set.InjOn (fun j : ℕ => (j:ZMod q)) (↑(range H)) := by
      intro a ha b hb e
      have aa : a<H := mem_range.mp ha
      have bb : b<H := mem_range.mp hb
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<q),
        Nat.mod_eq_of_lt (by omega : b<q)] using congrArg ZMod.val e
    simp only [I,card_image_of_injOn hi,card_range]
  let coords := ZMod q × ZMod q
  let v (c : coords) (x : ℕ) : ZMod q := c.1*(f x:ZMod q)+c.2
  let C := (univ.erase (0:ZMod q)) ×ˢ (univ : Finset (ZMod q))
  let X (c : coords) := B.filter (fun x => v c x∈I)
  let Y (c : coords) := (defects B f).filter (fun w => v c w.1∈I ∧ v c w.2.1∈I)
  have xs (x : ℕ) : (C.filter (fun c => v c x∈I)).card=(q-1)*H := by
    have row (a : ZMod q) : (∑b : ZMod q,if a*(f x:ZMod q)+b∈I then (1:ℕ) else 0)=H := by
      have e := Equiv.sum_comp (Equiv.addLeft (a*(f x:ZMod q)))
        (fun z : ZMod q => if z∈I then (1:ℕ) else 0)
      calc
        _ = ∑ z : ZMod q,if z∈I then (1:ℕ) else 0 := e
        _ = H := by simp [ic]
    calc
      _ = ∑a∈univ.erase (0:ZMod q),∑b : ZMod q,if a*(f x:ZMod q)+b∈I then (1:ℕ) else 0 := by
        rw [card_filter]
        exact sum_product _ _ (fun c : coords => if v c x∈I then (1:ℕ) else 0)
      _ = _ := by simp [row,ZMod.card]
  have ys (w : Triple) (hw : w∈defects B f) :
      (C.filter (fun c => v c w.1∈I ∧ v c w.2.1∈I)).card≤H^2 := by
    obtain ⟨prod,eqn,no⟩ := mem_filter.mp hw
    obtain ⟨hy,hx,hz⟩ := mem_product.mp prod |>.imp_right mem_product.mp
    have different : (f w.1:ZMod q)≠(f w.2.1:ZMod q) := by
      intro he
      have lt₁ := fit _ hy
      have lt₂ := fit _ hx
      have he' : f w.1=f w.2.1 := by
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : f w.1<q),
          Nat.mod_eq_of_lt (by omega : f w.2.1<q)] using congrArg ZMod.val he
      have hxy := inj hy hx he'
      have hyz := inj hy hz (by omega)
      omega
    have e := Equiv.sum_comp (evaluate _ _ different)
      (fun z : coords => if z.1∈I ∧ z.2∈I then (1:ℕ) else 0)
    have ev (c : coords) : (evaluate _ _ different c)=(v c w.1,v c w.2.1) := rfl
    simp only [ev,Fintype.sum_prod_type] at e
    have total : (univ.filter (fun c : coords => v c w.1∈I ∧ v c w.2.1∈I)).card=H^2 := by
      rw [card_filter,Fintype.sum_prod_type]
      rw [e]
      have row (x : ZMod q) : (∑y : ZMod q,if x∈I ∧ y∈I then (1:ℕ) else 0)=
          if x∈I then H else 0 := by by_cases h : x∈I <;> simp [h,ic]
      simp only [row,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,ic,sq,Nat.cast_id]
    rw [←total]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have per (c : coords) (hc : c∈C) : (X c).card≤r k H+(Y c).card := by
    have nz := (mem_erase.mp (mem_product.mp hc).1).1
    let D := X c \ (Y c).image Prod.fst
    have source : D⊆B := sdiff_subset.trans (filter_subset ..)
    have image_ne {x y : ℕ} (hx : x∈B) (hy : y∈B) (e : v c x=v c y) : x=y := by
      have he : (f x:ZMod q)=(f y:ZMod q) := mul_left_cancel₀ nz
        (add_right_cancel (show c.1*(f x:ZMod q)+c.2=c.1*(f y:ZMod q)+c.2 from e))
      have lt₁ := fit _ hx
      have lt₂ := fit _ hy
      apply inj hx hy
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : f x<q),
        Nat.mod_eq_of_lt (by omega : f y<q)] using congrArg ZMod.val he
    let idx (x : ℕ) := (v c x).val
    have refl (x : ℕ) (hx : x∈D) (y : ℕ) (hy : y∈D) (z : ℕ) (hz : z∈D)
        (e : idx x+idx z=2*idx y) : x+z=2*y := by
      by_contra no
      have ev : v c x+v c z=2*v c y := by
        have cast := congrArg (fun n : ℕ => (n:ZMod q)) e
        simpa [idx] using cast
      have feq : (f x:ZMod q)+(f z:ZMod q)=2*(f y:ZMod q) := by
        apply mul_left_cancel₀ nz
        simp only [v] at ev
        linear_combination ev
      have lt₁ := fit _ (source hx)
      have lt₂ := fit _ (source hy)
      have lt₃ := fit _ (source hz)
      have eqn : f x+f z=2*f y := by
        have cast : ((f x+f z:ℕ):ZMod q)=((2*f y:ℕ):ZMod q) := by simpa using feq
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : f x+f z<q),
          Nat.mod_eq_of_lt lt₂] using congrArg ZMod.val cast
      apply (mem_sdiff.mp hy).2
      apply mem_image.mpr
      exact ⟨(y,x,z),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨source hy,mem_product.mpr ⟨source hx,source hz⟩⟩,eqn,no⟩,
        (mem_filter.mp (mem_sdiff.mp hy).1).2,(mem_filter.mp (mem_sdiff.mp hx).1).2⟩,rfl⟩
    have fD : APFree k D := fun a d hit => free a d (fun j hj => source (hit j hj))
    have inside : D.image idx⊆range H := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (iv (mem_filter.mp (mem_sdiff.mp hx).1).2)
    have le := le_r inside (Erdos142SumsetModel.free_image hk fD refl)
    have idxinj : Set.InjOn idx (↑D) := fun x hx y hy eqn =>
      image_ne (source hx) (source hy) (ZMod.val_injective q eqn)
    rw [card_image_of_injOn idxinj] at le
    have loss := card_le_card_sdiff_add_card (s:=X c) (t:=(Y c).image Prod.fst)
    have cost := card_image_le (s:=Y c) (f:=Prod.fst)
    change (X c).card≤D.card+((Y c).image Prod.fst).card at loss
    omega
  have all := sum_le_sum (s:=C) per
  have sumX : (∑c∈C,(X c).card)=B.card*((q-1)*H) := by
    rw [show (∑c∈C,(X c).card)=_ from flip C B (fun c x=>v c x∈I)]
    exact sum_const_nat (fun x _=>xs x)
  have sumY : (∑c∈C,(Y c).card)≤(defects B f).card*H^2 := by
    rw [show (∑c∈C,(Y c).card)=_ from flip C (defects B f)
      (fun c w=>v c w.1∈I ∧ v c w.2.1∈I)]
    simpa using sum_le_sum ys
  rw [sumX,sum_add_distrib] at all
  have cc : C.card≤q^2 := by
    simp only [C,card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,sq]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  simp only [sum_const,nsmul_eq_mul] at all
  have total := all.trans (Nat.add_le_add (Nat.mul_le_mul_right _ cc) sumY)
  simpa only [Nat.mul_comm B.card ((q-1)*H),Nat.mul_comm (defects B f).card (H^2)] using total

/-- Ordered source pairs missed by a proposed support. -/
def missed (A T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun w=>w.1+w.2∉T)

/-- The first rounding step. A single protected center rules out every
false midpoint supported on T. The defect count on the other sums is
averaged with its true endpoint multiplicity. -/
theorem rounded_models (A T : Finset ℕ) {q : ℕ} (hq : 0<q) :
    ∃ P : ℕ, ∃ prime : P.Prime, letI : Fact P.Prime := ⟨prime⟩; ∃ (B : ZMod P→Finset ℕ) (f : ZMod P→ℕ→ℕ) (C : ℕ),
      q*C≤14*P ∧ (∀u,B u⊆A) ∧
      (∀u,∀x∈B u,2*f u x<q) ∧ (∀u,Set.InjOn (f u) ↑(B u)) ∧
      P*A.card ≤ (∑u,(B u).card)+A.card*(T.card+A.card)*C ∧
      (∑u,(defects (B u) (f u)).card)≤A.card*(missed A T).card*C := by
  classical
  obtain ⟨P,large,prime⟩ := Nat.exists_infinite_primes (max q (2*A.sup id+1))
  let _ : Fact P.Prime := ⟨prime⟩
  have qp : q≤P := by omega
  have big : 2*A.sup id<P := by omega
  let t := (2*P)/q+1
  have ht : 0<t := Nat.succ_pos _
  have b₁ : 2*P<q*t := by
    have h := Nat.mod_lt (2*P) hq
    have d := Nat.div_add_mod (2*P) q
    dsimp [t]; nlinarith
  have b₂ : q*t≤3*P := by
    have h := Nat.div_mul_le_self (2*P) q
    dsimp [t]; nlinarith
  let C := Erdos142SumsetModel.short P t
  have small : q*C.card≤14*P := by
    have h := Nat.mul_le_mul_left q (Erdos142SumsetModel.short_card P t)
    change q*C.card≤q*(4*t+2) at h
    nlinarith
  let f (u : ZMod P) (x : ℕ) := (u*x).val/t
  have bound (u : ZMod P) (x : ℕ) : 2*f u x<q := by
    by_contra! fail
    change q≤2*((u*x).val/t) at fail
    have h := Nat.mul_le_mul_right t fail
    have d := Nat.div_mul_le_self (u*x).val t
    have e := (u*x).val_lt
    nlinarith
  let fiber (s y : ℕ) := C.image (fun w => w / ((s:ZMod P)-(↑(2*y:ℕ):ZMod P)))
  let S (y : ℕ) := T ∪ A.image (fun x=>x+y)
  let bad (y : ℕ) := ((S y).erase (2*y)).biUnion (fun s=>fiber s y)
  let B (u : ZMod P) := A \ A.filter (fun y=>u∈bad y)
  have sub (u) : B u⊆A := sdiff_subset
  have fsmall (s y) : (fiber s y).card≤C.card := card_image_le
  have danger (y : ℕ) : (bad y).card≤(T.card+A.card)*C.card := calc
    _ ≤ ∑s∈(S y).erase (2*y),(fiber s y).card := card_biUnion_le
    _ ≤ ∑_s∈(S y).erase (2*y),C.card := sum_le_sum (fun s _=>fsmall s y)
    _ ≤ _ := by
      have ss := card_union_le T (A.image fun x=>x+y)
      have cc := card_image_le (s:=A) (f:=fun x=>x+y)
      have ee := card_le_card (erase_subset (2*y) (S y))
      have w : ((S y).erase (2*y)).card≤T.card+A.card := by dsimp [S] at ee ⊢; omega
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right C.card w
  have close {u : ZMod P} {x y z : ℕ} (hx : x∈A) (hy : y∈A) (hz : z∈A)
      (ne : x+z≠2*y) (eqn : f u x+f u z=2*f u y) : u∈fiber (x+z) y := by
    have l (a : ℕ) (h : a∈A) : a≤A.sup id := le_sup (f:=id) h
    have nzero : (↑(x+z:ℕ):ZMod P)-(↑(2*y:ℕ):ZMod P) ≠ 0 := by
      intro zero
      apply ne
      have e := congrArg ZMod.val (sub_eq_zero.mp zero)
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x+z<P by
        have := l x hx; have := l z hz; omega),Nat.mod_eq_of_lt (show 2*y<P by
        have := l y hy; omega)] using e
    exact mem_image.mpr ⟨_,Erdos142SumsetModel.rounded ht u eqn,mul_div_cancel_right₀ u nzero⟩
  have guarded {u : ZMod P} {x y z : ℕ} (hx : x∈A) (hy : y∈B u) (hz : z∈A)
      (hs : x+z∈S y) (eqn : f u x+f u z=2*f u y) : x+z=2*y := by
    by_contra ne
    have inb : u∈bad y := mem_biUnion.mpr ⟨x+z,mem_erase.mpr ⟨ne,hs⟩,close hx (sub u hy) hz ne eqn⟩
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sub u hy,inb⟩)
  refine ⟨P,prime,B,f,C.card,small,sub,fun u x _=>bound u x,?_,?_,?_⟩
  · intro u x hx y hy eqn
    have t₁ := guarded (sub u hx) hy (sub u hy)
      (mem_union_right _ (mem_image.mpr ⟨x,sub u hx,rfl⟩)) (by rw [eqn]; omega)
    omega
  · have count (u : ZMod P) : A.card=(B u).card+(A.filter (fun y=>u∈bad y)).card :=
      (card_sdiff_add_card_eq_card (filter_subset ..)).symm
    have h := sum_congr (s₁:=(univ : Finset (ZMod P))) rfl (fun u _=>count u)
    rw [sum_add_distrib,flip] at h
    simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,Nat.cast_id,filter_mem_eq_inter,univ_inter] at h
    have d : (∑y∈A,(bad y).card) ≤ A.card*((T.card+A.card)*C.card) := by
      simpa using sum_le_sum (s:=A) (fun y _=>danger y)
    rw [h,Nat.mul_assoc]
    exact Nat.add_le_add_left d _
  · let W := A ×ˢ (missed A T)
    have incl (u : ZMod P) : defects (B u) (f u)⊆W.filter (fun w=>u∈fiber (w.2.1+w.2.2) w.1) := by
      intro w hw
      obtain ⟨pr,eqn,ne⟩ := mem_filter.mp hw
      obtain ⟨hy,hx,hz⟩ := mem_product.mp pr |>.imp_right mem_product.mp
      have no : w.2.1+w.2.2∉T := fun hs => ne (guarded (sub u hx) hy (sub u hz) (mem_union_left _ hs) eqn)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub u hy,mem_filter.mpr
        ⟨mem_product.mpr ⟨sub u hx,sub u hz⟩,no⟩⟩,close (sub u hx) (sub u hy) (sub u hz) ne eqn⟩
    calc
      _ ≤ ∑u : ZMod P,(W.filter (fun w=>u∈fiber (w.2.1+w.2.2) w.1)).card :=
        sum_le_sum (fun u _=>card_le_card (incl u))
      _ = ∑w∈W,(fiber (w.2.1+w.2.2) w.1).card := by
        rw [flip]; simp
      _ ≤ ∑_w∈W,C.card := sum_le_sum (fun w _=>fsmall _ _)
      _ = _ := by simp [W]

/-- An all-scale estimate for an arbitrary proposed support of ordered
pair sums. The last term counts missed pairs with their multiplicities. -/
theorem support {k q H : ℕ} [Fact q.Prime] (hk : 3≤k) (hH : H≤q)
    (A T : Finset ℕ) (free : APFree k A) :
    (q-1)*H*A.card*q ≤ q^3*r k H+
      14*A.card*((q-1)*H*(T.card+A.card)+H^2*(missed A T).card) := by
  classical
  obtain ⟨P,prime,B,f,C,width,sub,fit,inj,size,err⟩ :=
    rounded_models A T (Fact.out : q.Prime).pos
  let _ : Fact P.Prime := ⟨prime⟩
  have row (u : ZMod P) := chart hk hH (B u) (f u)
    (fun a d hit => free a d (fun j hj=>sub u (hit j hj))) (fit u) (inj u)
  have all := sum_le_sum (s:=(univ : Finset (ZMod P))) (fun u _=>row u)
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
    Nat.cast_id] at all
  have first := Nat.mul_le_mul_left ((q-1)*H) size
  have second := Nat.mul_le_mul_left (H^2) err
  have clean : ((q-1)*H*A.card)*P≤q^2*r k H*P+
      A.card*((q-1)*H*(T.card+A.card)+H^2*(missed A T).card)*C := by
    nlinarith only [all,first,second]
  have X := Nat.mul_le_mul_right q clean
  have Y := Nat.mul_le_mul_left (A.card*((q-1)*H*(T.card+A.card)+H^2*(missed A T).card)) width
  apply Nat.le_of_mul_le_mul_right (c:=P) _ prime.pos
  nlinarith only [X,Y]


/-- Few missed pairs force a progression-free set at the shorter scale H. -/
theorem inverse {k q H : ℕ} [Fact q.Prime] (hk : 3≤k) (hH : H≤q)
    (A T : Finset ℕ) (free : APFree k A) (width : 128*(T.card+A.card)≤q)
    (budget : 128*H*(missed A T).card≤q^2) :
    H*A.card≤4*q*r k H := by
  have h := support hk hH A T free
  have hp := (Fact.out : q.Prime).two_le
  have upper := Nat.sub_le q 1
  have lower : q≤2*(q-1) := by omega
  have w := Nat.mul_le_mul_left (A.card*H*(q-1)) width
  have s := Nat.mul_le_mul_left (A.card*H) budget
  have u := Nat.mul_le_mul_left (A.card*H*q) upper
  have v := Nat.mul_le_mul_left (A.card*H*q) lower
  apply Nat.le_of_mul_le_mul_right (c:=q^2) _ (by positivity)
  nlinarith only [h,w,s,u,v]

theorem inverse_scale {k H : ℕ} (hk : 3≤k) (A T : Finset ℕ) (free : APFree k A)
    (hH : H≤128*(T.card+A.card))
    (budget : H*(missed A T).card≤128*(T.card+A.card)^2) :
    H*A.card≤1024*(T.card+A.card)*r k H := by
  by_cases pos : 0<T.card+A.card
  · obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (128*(T.card+A.card)) (by omega)
    let _ : Fact q.Prime := ⟨prime⟩
    have cap := inverse hk (hH.trans lo.le) A T free lo.le (by
      have sq := Nat.pow_le_pow_left lo.le 2
      have h := Nat.mul_le_mul_left 128 budget
      nlinarith only [sq,h])
    have up := Nat.mul_le_mul_right (4*r k H) hi
    nlinarith only [cap,up]
  · have := Nat.eq_zero_of_not_pos pos
    have a : A.card=0 := by omega
    simp [a]

private theorem product3 {k m : ℕ} (hk : 3≤k) (hm : 0<m) (H : ℕ) :
    r 3 m*r k H≤r k ((2*m)*H) := by
  obtain ⟨D,sub,free,size⟩ := r_spec (by decide : 0<3) m
  have w (a : ℕ) (h : a∈D) : a<m := mem_range.mp (sub h)
  rw [←size]
  apply r_modular_digits hk _ (by omega) D (sub.trans (range_mono (by omega)))
  intro x hx y hy z hz eqn
  have xx := w _ hx
  have yy := w _ hy
  have zz := w _ hz
  rw [Nat.mod_eq_of_lt (by omega : x+z<2*m),Nat.mod_eq_of_lt (by omega : y+y<2*m)] at eqn
  by_cases le : x≤z
  · have hd := free x (y-x) (fun j hj => by
      interval_cases j <;> first | convert hx using 1; omega | convert hy using 1; omega |
        convert hz using 1; omega)
    omega
  · have hd := free z (y-z) (fun j hj => by
      interval_cases j <;> first | convert hz using 1; omega | convert hy using 1; omega |
        convert hx using 1; omega)
    omega

/-- At a fixed fraction of the true maximum, a proposed support misses
many pairs whenever a second digit cap separates the two densities. -/
theorem near_max_misses {k N H m c : ℕ} (hk : 3≤k) (hm : 0<m) (A T : Finset ℕ)
    (nonempty : A.Nonempty) (free : APFree k A) (near : r k N≤c*A.card)
    (fit : (2*m)*H≤N) (hH : H≤128*(T.card+A.card))
    (separation : 1024*c*(T.card+A.card)<H*r 3 m) :
    128*(T.card+A.card)^2 < H*(missed A T).card := by
  by_contra! budget
  have lower := inverse_scale hk A T free hH budget
  have prod := (product3 hk hm H).trans ((r_mono k fit).trans near)
  have rp : 0<r k H := by
    have pos := nonempty.card_pos
    have hp : 0<H := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at separation
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at lower
    have := Nat.mul_pos hp pos
    omega
  have a := Nat.mul_lt_mul_of_pos_right separation rp
  have b := Nat.mul_le_mul_left H prod
  have d := Nat.mul_le_mul_left c lower
  nlinarith only [a,b,d]

/-- The number of ordered representations of an integer as a sum. -/
def multiplicity (A : Finset ℕ) (s : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun w=>w.1+w.2=s)).card

/-- Optimize the support over the multiplicity threshold. -/
theorem histogram {k q H : ℕ} [Fact q.Prime] (hk : 3≤k) (hH : H≤q)
    (A : Finset ℕ) (free : APFree k A) :
    (q-1)*H*A.card*q≤q^3*r k H+
      14*A.card*H*((q-1)*A.card+∑s∈A+A,min (q-1) (H*multiplicity A s)) := by
  classical
  let S := A+A
  let T := S.filter (fun s=>(q-1)≤H*multiplicity A s)
  have cut : T⊆S := filter_subset .. 
  have count : (missed A T).card=∑s∈S\T,multiplicity A s := by
    let X := A ×ˢ A
    let sum (w : ℕ × ℕ) := w.1+w.2
    have eqn := sum_card_fiberwise_eq_card_filter X (S\T) sum
    have seteq : X.filter (fun w=>sum w∈S\T) = missed A T := by
      ext w
      simp only [missed,mem_filter,mem_sdiff,X,sum]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · intro h
        have pp := mem_product.mp h.1
        exact ⟨h.1,add_mem_add pp.1 pp.2,h.2⟩
    rw [seteq] at eqn
    exact eqn.symm
  have heavy : (∑s∈T,min (q-1) (H*multiplicity A s))=T.card*(q-1) :=
    sum_const_nat (fun s hs=>Nat.min_eq_left (mem_filter.mp hs).2)
  have light : (∑s∈S\T,min (q-1) (H*multiplicity A s))=H*(missed A T).card := by
    rw [count,mul_sum]
    apply sum_congr rfl
    intro s hs
    have no := (mem_sdiff.mp hs).2
    apply Nat.min_eq_right
    by_contra! bad
    exact no (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,bad.le⟩)
  have identity := sum_sdiff (f:=fun s=>min (q-1) (H*multiplicity A s)) cut
  rw [heavy,light] at identity
  change _≤_+14*A.card*H*((q-1)*A.card+∑s∈S,min (q-1) (H*multiplicity A s))
  rw [←identity]
  convert support hk hH A T free using 1; ring

end Erdos142HistogramModel
