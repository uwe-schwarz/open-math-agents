import Erdos142UnityTags

/-! Symmetrization of cyclic caps under a multiplicative group inside
a prime field. All copies are constructed in the original prime modulus. -/
noncomputable section
namespace Erdos142PrimeOrbits
open Finset Erdos142General Erdos142General.Folds
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Simultaneous bins of the residues ux retain a large part of a cap.
Within each individual bin the integer error is strictly less than W. -/
theorem bins (T S : Finset (ZMod p)) {M W : ℕ} (mp : 0<M) (wp : 0<W) (wide : p≤M*W) :
    ∃B⊆S, S.card≤M^T.card*B.card ∧ ∃b:T→ℕ,
      ∀u:T, ∀x∈B, ∃j<W, u.val*x=((b u : ℕ):ZMod p)+j := by
  let label (x : ZMod p) (u : T) : Fin M := ⟨(u.val*x).val/W,
    (Nat.div_lt_iff_lt_mul wp).mpr ((ZMod.val_lt _).trans_le wide)⟩
  let fiber (v : T→Fin M) := S.filter (fun x => label x=v)
  letI : Nonempty (Fin M) := ⟨⟨0,mp⟩⟩
  obtain ⟨v,_,maximal⟩ := (univ : Finset (T→Fin M)).exists_max_image (fun v => (fiber v).card)
    univ_nonempty
  refine ⟨fiber v,filter_subset ..,?_,fun u => W*(v u).val,?_⟩
  · calc
      _ = ∑u:T→Fin M,(fiber u).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ ≤ ∑_u:T→Fin M,(fiber v).card := sum_le_sum maximal
      _ = _ := by simp [Fintype.card_fun]
  · intro u x hx
    have e := congrArg (fun f : T→Fin M => (f u).val) (mem_filter.mp hx).2
    change (u.val*x).val/W=(v u).val at e
    refine ⟨(u.val*x).val%W,Nat.mod_lt _ wp,?_⟩
    have val := Nat.div_add_mod (u.val*x).val W
    rw [e] at val
    have cast := congrArg (fun n : ℕ => (n:ZMod p)) val
    simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using cast.symm

/-- Avoid one short interval of translations for each labelled triple.
Its coefficient and its offset can depend on all three labels. -/
theorem center {T : Type*} [Fintype T] (D offset : T×T×T→ZMod p) {W : ℕ}
    (room : (Fintype.card T)^3*(4*W+1)<p) :
    ∃v : ZMod p, ∀i:T×T×T, D i≠0 → ∀n<4*W+1,
      D i*v ≠ (n:ZMod p)-2*W-offset i := by
  let F (t : (T×T×T)×ℕ) := (D t.1)⁻¹*((t.2:ZMod p)-2*W-offset t.1)
  let E := (univ ×ˢ range (4*W+1)).image F
  have card : E.card<p := by
    apply (card_image_le (s:=univ ×ˢ range (4*W+1)) (f:=F)).trans_lt
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc] using room
  have nex : ¬ (univ : Finset (ZMod p))⊆E := fun sub => by
    have := card_le_card sub
    simp only [card_univ,ZMod.card] at this
    omega
  obtain ⟨v,_,out⟩ := not_subset.mp nex
  refine ⟨v,?_⟩
  intro i nz n hn eq
  apply out
  exact mem_image.mpr ⟨(i,n),mem_product.mpr ⟨mem_univ _,mem_range.mpr hn⟩,by
    dsimp [F]; rw [←eq,←mul_assoc,inv_mul_cancel₀ nz,one_mul]⟩

/-- Labelled copies of one cyclic cap have their full product size when
every midpoint equality between labels forces a common label. -/
theorem unite_units_image {p k : ℕ} [NeZero p] (hk : 3≤k) (T B : Finset (ZMod p)) (v : ZMod p)
    (units : ∀t:T,IsUnit t.val) (free : Free k B)
    (same : ∀i j l:T, ∀x∈B,∀y∈B,∀z∈B,
      i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y) → i=j ∧ l=j) :
    ∃A : Finset (ZMod p), Free k A ∧ A.card=T.card*B.card ∧
      (∀u : ZMod p, IsUnit u → (∀t∈T,u*t∈T) → A.image (u*·)=A) ∧
      A=(T ×ˢ B).image (fun a : ZMod p × ZMod p => a.1*(v+a.2)) := by
  let f (a : ZMod p × ZMod p) := a.1*(v+a.2)
  let A := (T ×ˢ B).image f
  have inj : Set.InjOn f (↑(T ×ˢ B)) := by
    rintro ⟨i,x⟩ I ⟨j,y⟩ J h
    obtain ⟨it,hx⟩ := mem_product.mp I
    obtain ⟨jt,hy⟩ := mem_product.mp J
    change i*(v+x)=j*(v+y) at h
    have ij := same ⟨i,it⟩ ⟨j,jt⟩ ⟨i,it⟩ x hx y hy x hx (by dsimp; rw [h])
    have e := congrArg Subtype.val ij.1
    change i=j at e
    subst j
    exact Prod.ext rfl (add_left_cancel ((units ⟨i,it⟩).mul_left_cancel h))
  refine ⟨A,?_,by simp [A,card_image_of_injOn inj],?_,rfl⟩
  · intro a d terms
    have pick (i : ℕ) (hi : i<k) : ∃t:T, ∃x∈B, a+(i:ZMod p)*d=t.val*(v+x) := by
      obtain ⟨⟨t,x⟩,m,e⟩ := mem_image.mp (terms i hi)
      obtain ⟨ht,hx⟩ := mem_product.mp m
      exact ⟨⟨t,ht⟩,x,hx,e.symm⟩
    choose t x hx spec using pick
    have mid (i : ℕ) (hi : i+2<k) :
        t i (by omega)=t (i+1) (by omega) ∧ t (i+2) hi=t (i+1) (by omega) := by
      apply same _ _ _ _ (hx ..) _ (hx ..) _ (hx ..)
      rw [←spec,←spec,←spec]
      push_cast
      ring
    have con (i : ℕ) (hi : i<k) : t i hi=t 0 (by omega) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        apply Eq.trans _ (ih (by omega))
        cases i with
        | zero => exact (mid 0 (by omega)).1.symm
        | succ j => exact (mid j (by omega)).2
    let t₀ := (t 0 (by omega)).val
    have nz : IsUnit t₀ := units _
    have z : t₀⁻¹*d=0 := by
      apply free (t₀⁻¹*a-v) (t₀⁻¹*d)
      intro j hj
      have e := spec j hj
      rw [con j hj] at e
      change a+(j:ZMod p)*d=t₀*(v+x j hj) at e
      have sol : t₀⁻¹*a-v+(j:ZMod p)*(t₀⁻¹*d)=x j hj := by
        calc
          _ = t₀⁻¹*(a+(j:ZMod p)*d)-v := by ring
          _ = _ := by rw [e,←mul_assoc,ZMod.inv_mul_of_unit _ nz,one_mul]; ring
      exact sol ▸ hx j hj
    have eq := congrArg (t₀*·) z
    simpa only [←mul_assoc,ZMod.mul_inv_of_unit _ nz,one_mul,mul_zero] using eq
  · intro u nz st
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ nz.mul_right_injective])
    intro y hit
    obtain ⟨z,zA,rfl⟩ := mem_image.mp hit
    obtain ⟨⟨t,x⟩,m,rfl⟩ := mem_image.mp zA
    obtain ⟨ht,hx⟩ := mem_product.mp m
    exact mem_image.mpr ⟨(u*t,x),mem_product.mpr ⟨st t ht,hx⟩,by dsimp [f]; ring⟩

theorem unite_image {k : ℕ} (hk : 3≤k) (T B : Finset (ZMod p)) (v : ZMod p)
    (units : ∀t:T,t.val≠0) (free : Free k B)
    (same : ∀i j l:T, ∀x∈B,∀y∈B,∀z∈B,
      i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y) → i=j ∧ l=j) :
    ∃A : Finset (ZMod p), Free k A ∧ A.card=T.card*B.card ∧
      (∀u : ZMod p, u≠0 → (∀t∈T,u*t∈T) → A.image (u*·)=A) ∧
      A=(T ×ˢ B).image (fun a : ZMod p × ZMod p => a.1*(v+a.2)) := by
  obtain ⟨A,freeA,c,st,eq⟩ := unite_units_image hk T B v
    (fun a=>isUnit_iff_ne_zero.mpr (units a)) free same
  exact ⟨A,freeA,c,fun u nz=>st u (isUnit_iff_ne_zero.mpr nz),eq⟩

theorem unite {k : ℕ} (hk : 3≤k) (T B : Finset (ZMod p)) (v : ZMod p)
    (units : ∀t:T,t.val≠0) (free : Free k B)
    (same : ∀i j l:T, ∀x∈B,∀y∈B,∀z∈B,
      i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y) → i=j ∧ l=j) :
    ∃A : Finset (ZMod p), Free k A ∧ A.card=T.card*B.card ∧
      ∀u : ZMod p, u≠0 → (∀t∈T,u*t∈T) → A.image (u*·)=A := by
  obtain ⟨A,f,c,st,_⟩ := unite_image hk T B v units free same
  exact ⟨A,f,c,st⟩

/-- A multiplicatively stable tag cap can be imposed on an unrestricted
half-interval extremizer in the same prime field, with a bounded loss that
depends only on the number of tags. -/
theorem transfer {k : ℕ} (hk : 3≤k) (T L : Finset (ZMod p)) (ne : T.Nonempty)
    (cover : ∀i j k:T, ∃γ:ZMod p, γ≠0 ∧ γ*i.val∈L ∧ γ*j.val∈L ∧ γ*k.val∈L)
    (units : ∀t:T,t.val≠0) (tag : ∀a b c:T, a.val+c.val=b.val+b.val → a=b ∧ c=b)
    (big : 16*T.card^3 ≤ p) :
    ∃A : Finset (ZMod p), Free k A ∧ T.card*r k (p/2)≤(16*T.card^3)^L.card*A.card ∧
      ∀u : ZMod p, u≠0 → (∀t∈T,u*t∈T) → A.image (u*·)=A := by
  let M := 16*T.card^3
  have mp : 0<M := by dsimp [M]; have := ne.card_pos; positivity
  let W := p/M+1
  have wp : 0<W := Nat.succ_pos _
  have wbig : p≤M*W := by
    have hh := Nat.mod_add_div p M
    have h := Nat.mod_lt p mp
    change _≤M*(p/M+1)
    rw [Nat.mul_add,Nat.mul_one]; omega
  have room : T.card^3*(4*W+1)<p := by
    have quo := Nat.div_mul_le_self p M
    change p/M*(16*T.card^3)≤p at quo
    dsimp [W]
    nlinarith only [quo,big,pow_pos ne.card_pos 3]
  obtain ⟨S,free,size⟩ := OrbitCaps.interval_fiber (k:=k) (by omega) (Fact.out : p.Prime).pos
  obtain ⟨B,sub,count,base,loc⟩ := bins L S mp wp wbig
  choose γ nz left mid right using cover
  let D (t : T×T×T) := γ t.1 t.2.1 t.2.2*(t.1.val+t.2.2.val-t.2.1.val-t.2.1.val)
  let offset (t : T×T×T) : ZMod p := (base ⟨_,left t.1 t.2.1 t.2.2⟩:ZMod p)+
    (base ⟨_,right t.1 t.2.1 t.2.2⟩:ZMod p)-2*(base ⟨_,mid t.1 t.2.1 t.2.2⟩:ZMod p)
  obtain ⟨v,avoid⟩ := center D offset (W:=W) (by simpa using room)
  have same (i j l:T) (x : ZMod p) (hx : x∈B) (y : ZMod p) (hy : y∈B) (z : ZMod p) (hz : z∈B)
      (rel : i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y)) : i=j ∧ l=j := by
    by_cases e : i.val+l.val=j.val+j.val
    · exact tag _ _ _ e
    obtain ⟨a,ha,ax⟩ := loc ⟨_,left i j l⟩ x hx
    obtain ⟨b,hb,bx⟩ := loc ⟨_,mid i j l⟩ y hy
    obtain ⟨c,hc,cz⟩ := loc ⟨_,right i j l⟩ z hz
    let n := 2*W+2*b-a-c
    have nn : n+a+c=2*W+2*b := by dsimp [n]; omega
    have small : n<4*W+1 := by omega
    exfalso
    apply avoid (i,j,l) (mul_ne_zero (nz _ _ _) (fun eq => e (by linear_combination eq))) n small
    change γ i j l*(i.val+l.val-j.val-j.val)*v=_
    dsimp only [offset]
    have e' := congrArg (fun n : ℕ => (n:ZMod p)) nn
    push_cast at e'
    dsimp only at ax bx cz
    linear_combination γ i j l*rel-ax-cz+2*bx-e'
  obtain ⟨A,f,card,stable⟩ := unite hk T B v units (fun a d terms => free a d (fun i hi => sub (terms i hi))) same
  refine ⟨A,f,?_,stable⟩
  rw [←size,card]
  calc
    _ ≤ T.card*(M^L.card*B.card) := Nat.mul_le_mul_left _ count
    _ = _ := by dsimp [M]; ring

end Erdos142PrimeOrbits
