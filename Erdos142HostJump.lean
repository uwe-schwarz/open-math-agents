import Erdos142OrbitCaps

/-! A periodized cyclic cap gives an exact restricted-ambient model of
a flat prefix followed by an abrupt drop at the next doubling. Every
forbidden edge in this model is an ordinary integer progression. -/
namespace Erdos142HostJump
open Finset Erdos142General Erdos142General.Folds
open scoped Classical

def host {q : ℕ} [NeZero q] (P : Finset (ZMod q)) (N : ℕ) :=
  (range N).filter (fun x : ℕ=>(x:ZMod q)∈P)

noncomputable def maximum (k : ℕ) (H : Finset ℕ) :=
  (H.powerset.filter (APFree k)).sup Finset.card

private theorem bound {k : ℕ} {S H : Finset ℕ} (sub : S⊆H) (cap : APFree k S) :
    S.card≤maximum k H := le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,cap⟩)

private def line {q : ℕ} (z : ZMod q) (i : ℕ) := z.val+q*i

private theorem line_cast {q : ℕ} [NeZero q] (z : ZMod q) (i : ℕ) :
    (line z i : ZMod q)=z := by simp [line]

private theorem line_div {q : ℕ} [NeZero q] (z : ZMod q) (i : ℕ) : line z i/q=i := by
  simp [line,Nat.add_mul_div_left _ _ (NeZero.pos q),Nat.div_eq_of_lt z.val_lt]

private theorem decode {q : ℕ} [NeZero q] (x : ℕ) : line (x:ZMod q) (x/q)=x := by
  simp [line,ZMod.val_natCast,Nat.mod_add_div]

private def tile {q : ℕ} (P : Finset (ZMod q)) (W : Finset ℕ) :=
  (P ×ˢ W).image (fun y=>line y.1 y.2)

private theorem tile_size {q : ℕ} [NeZero q] (P : Finset (ZMod q)) (W : Finset ℕ) :
    (tile P W).card=P.card*W.card := by
  rw [tile,card_image_of_injective,card_product]
  intro p v eqn
  apply Prod.ext
  · simpa only [line_cast] using congrArg (fun x:ℕ=>(x:ZMod q)) eqn
  · simpa only [line_div] using congrArg (fun x:ℕ=>x/q) eqn

private theorem tile_inside {q L : ℕ} [NeZero q] (P : Finset (ZMod q)) (W : Finset ℕ)
    (fit : W⊆range L) : tile P W⊆host P (L*q) := by
  intro x hx
  obtain ⟨⟨z,i⟩,hi,rfl⟩ := mem_image.mp hx
  have bound := Nat.mul_le_mul_left q (mem_range.mp (fit (mem_product.mp hi).2))
  have small := z.val_lt
  rw [Nat.mul_succ,mul_comm q L] at bound
  change q*i+q≤L*q at bound
  exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [line]; omega),by simpa [line_cast] using (mem_product.mp hi).1⟩

private theorem tile_free {q k : ℕ} [NeZero q] (P : Finset (ZMod q)) (W : Finset ℕ)
    (pf : Free k P) (wf : APFree k W) : APFree k (tile P W) := by
  intro a d terms
  have atj (j) (hj : j<k) : ((a+j*d:ℕ):ZMod q)∈P ∧ (a+j*d)/q∈W := by
    obtain ⟨⟨x,i⟩,hi,eqn⟩ := mem_image.mp (terms j hj)
    change line x i=_ at eqn
    rw [←eqn,line_cast,line_div]
    exact mem_product.mp hi
  have zero := pf (a:ZMod q) (d:ZMod q) (fun j hj=>by simpa using (atj j hj).1)
  obtain ⟨v,rfl⟩ := (ZMod.natCast_eq_zero_iff d q).mp zero
  have vd := wf (a/q) v (fun j hj=>by
    have eqn : a+j*(q*v)=a+q*(j*v) := by ring
    simpa [eqn,Nat.add_mul_div_left _ _ (NeZero.pos q)] using (atj j hj).2)
  simp [vd]

/-- The restricted extremum on full rows factors exactly. Distinct
residue fibers have no common progression. -/
theorem factor {q k : ℕ} [NeZero q] (hk : 0<k) (P : Finset (ZMod q))
    (pf : Free k P) (L : ℕ) : maximum k (host P (L*q))=P.card*r k L := by
  classical
  apply le_antisymm
  · unfold maximum
    apply Finset.sup_le
    intro B hb
    obtain ⟨inside,free⟩ := mem_filter.mp hb
    have sub := mem_powerset.mp inside
    let W (z : ZMod q) := (range L).filter fun i=>line z i∈B
    have cap (z : ZMod q) : APFree k (W z) := by
      intro a d terms
      have nd := free (line z a) (q*d) (fun j hj=>by
        have hit := (mem_filter.mp (terms j hj)).2
        convert hit using 1; dsimp [line]; ring)
      exact (Nat.mul_eq_zero.mp nd).resolve_left (NeZero.ne q)
    have inc : B⊆P.biUnion (fun z=>(W z).image (line z)) := by
      intro x hx
      obtain ⟨inN,zP⟩ := mem_filter.mp (sub hx)
      have small := mem_range.mp inN
      refine mem_biUnion.mpr ⟨(x:ZMod q),zP,mem_image.mpr ⟨x/q,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,decode x⟩⟩
      · exact (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr small
      · simpa only [decode] using hx
    calc
      _ ≤ _ := (card_le_card inc).trans card_biUnion_le
      _ ≤ ∑_z∈P,r k L := sum_le_sum (fun z _=>card_image_le.trans (le_r (filter_subset _ _) (cap z)))
      _ = _ := by simp
  · obtain ⟨W,fit,wf,sz⟩ := r_spec hk L
    have lb := bound (tile_inside P W fit) (tile_free P W pf wf)
    simpa only [tile_size,sz] using lb

/-- Every prefix of the first k−1 rows consists entirely of allowed
sites with no ordinary k-term progression. -/
theorem early_cap {q k : ℕ} [NeZero q] (hk : 2≤k) (P : Finset (ZMod q)) (pf : Free k P)
    {N : ℕ} (early : N≤(k-1)*q) : APFree k (host P N) := by
  intro a d terms
  have zero := pf (a:ZMod q) (d:ZMod q) (fun j hj=>by simpa using (mem_filter.mp (terms j hj)).2)
  have div := (ZMod.natCast_eq_zero_iff d q).mp zero
  by_contra! nonzero
  have far := Nat.le_of_dvd (by omega : 0<d) div
  have last := mem_range.mp (mem_filter.mp (terms (k-1) (by omega))).1
  have wide := Nat.mul_le_mul_left (k-1) far
  omega

private theorem low {k : ℕ} (hk : 2≤k) : r k (k-1)=k-1 := by
  have free : APFree k (range (k-1)) := by
    intro a d terms
    have last := mem_range.mp (terms (k-1) (by omega))
    by_contra! pos
    have := Nat.mul_le_mul_left (k-1) (by omega : 1≤d)
    omega
  obtain ⟨B,fit,_,sz⟩ := r_spec (by omega : 0<k) (k-1)
  exact le_antisymm (by simpa [sz] using card_le_card fit) (by simpa using le_r (Subset.rfl) free)

private theorem high {k : ℕ} (hk : 3≤k) : r k (2*(k-1))=2*(k-1)-1 := by
  let L := 2*(k-1)
  let X := (range L).erase (k-2)
  have fit : X⊆range L := erase_subset ..
  have cut : k-2∈range L := mem_range.mpr (by dsimp [L]; omega)
  have size : X.card=L-1 := by simp [X,cut]
  have free : APFree k X := by
    intro a d ts
    have last := mem_range.mp (fit (ts (k-1) (by omega)))
    by_contra! pos
    have small : d=1 := by
      by_contra! ne
      have wide := Nat.mul_le_mul_left (k-1) (by omega : 2≤d)
      dsimp only [L] at last
      omega
    subst d
    have lo : a≤k-2 := by dsimp only [L] at last; omega
    have hit := ts (k-2-a) (by omega)
    have eqn : a+(k-2-a)*1=k-2 := by omega
    exact (mem_erase.mp hit).1 eqn
  have lb := le_r fit free
  obtain ⟨B,sub,cap,sz⟩ := r_spec (by omega : 0<k) L
  have strict : B≠range L := by
    intro eqn
    rw [eqn] at cap
    have bad := cap 0 1 (fun j hj=>mem_range.mpr (by dsimp [L]; omega))
    omega
  have ub := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,strict⟩)
  rw [card_range,sz] at ub
  change r k L=L-1
  omega

/-- The flat-prefix host has a fixed relative fall at its next
doubling, even when the small-period cap has full logarithmic dimension. -/
theorem jump {q k : ℕ} [NeZero q] (hk : 3≤k) (P : Finset (ZMod q)) (pf : Free k P) :
    maximum k (host P ((k-1)*q))=(k-1)*P.card ∧
      maximum k (host P (2*((k-1)*q)))=(2*(k-1)-1)*P.card := by
  refine ⟨?_,?_⟩
  · rw [factor (by omega) P pf,low (by omega),mul_comm]
  · rw [←mul_assoc, factor (by omega) P pf,high hk,mul_comm]

/-- A true half-interval extremizer supplies the periodic source. -/
theorem exists_jump {q k : ℕ} [NeZero q] (hk : 3≤k) :
    ∃P : Finset (ZMod q), Free k P ∧ P.card=r k (q/2) ∧
      maximum k (host P ((k-1)*q))=(k-1)*P.card ∧
        maximum k (host P (2*((k-1)*q)))=(2*(k-1)-1)*P.card := by
  obtain ⟨P,pf,sz⟩ := OrbitCaps.interval_fiber (by omega : 0<k) (NeZero.pos q)
  exact ⟨P,pf,sz,jump hk P pf⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
private theorem five_in_eight : ∀S : Finset (Fin 8), 5≤S.card →
    ∃a : Fin 8,∃d : Fin 8,0<d.val ∧ a.val+2*d.val<8 ∧
      ∀j : Fin 3,(⟨(a.val+j.val*d.val)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)∈S := by decide +kernel

private theorem eight : r 3 8=4 := by
  classical
  obtain ⟨B,fit,cap,sz⟩ := r_spec (by decide : 0<3) 8
  have up : B.card≤4 := by
    by_contra! big
    let E : Finset (Fin 8) := univ.filter (fun x=>x.val∈B)
    have img : E.image Fin.val=B := by
      ext x
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro hx
        exact mem_image.mpr ⟨⟨x,mem_range.mp (fit hx)⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have same := congrArg Finset.card img
    rw [card_image_of_injective _ Fin.val_injective] at same
    obtain ⟨a,d,pos,stop,members⟩ := five_in_eight E (by omega)
    have zero := cap a.val d.val (fun j hj=>by
      have member := (mem_filter.mp (members ⟨j,hj⟩)).2
      change (a.val+j*d.val)%8∈B at member
      have bound : a.val+j*d.val<8 := by
        have h := Nat.mul_le_mul_right d.val (show j≤2 by omega)
        omega
      simpa only [Nat.mod_eq_of_lt bound] using member)
    omega
  let X : Finset ℕ := {0,1,3,4}
  have site {x} (hx : x∈X) : x=0 ∨ x=1 ∨ x=3 ∨ x=4 := by simpa [X] using hx
  have xc : APFree 3 X := by
    intro a d hit
    have h0 := site (hit 0 (by decide))
    have h1 := site (hit 1 (by decide))
    have h2 := site (hit 2 (by decide))
    omega
  have lb := le_r (N:=8) (S:=X) (by intro x hx; have := site hx; exact mem_range.mpr (by omega)) xc
  have card : X.card=4 := by decide
  omega

private theorem sixteen : r 3 16=8 := by
  let X : Finset ℕ := {0,1,3,4,9,10,12,13}
  have site {x} (hx : x∈X) : x=0 ∨ x=1 ∨ x=3 ∨ x=4 ∨ x=9 ∨ x=10 ∨ x=12 ∨ x=13 := by
    simpa [X] using hx
  have xc : APFree 3 X := by
    intro a d h
    have h0 := site (h 0 (by decide))
    have h1 := site (h 1 (by decide))
    have h2 := site (h 2 (by decide))
    omega
  have lb := le_r (N:=16) (S:=X) (by intro x hx; have := site hx; exact mem_range.mpr (by omega)) xc
  have card : X.card=8 := by decide
  have ub := r_add_le 3 8 8 (by decide)
  rw [eight] at ub
  change r 3 16≤8 at ub
  omega

/-- The restricted model violates dyadic log-concavity by the exact
factor 3/2 after optimizing over every cap in the full allowed host. -/
theorem curvature {q : ℕ} [NeZero q] (P : Finset (ZMod q)) (pf : Free 3 P) :
    maximum 3 (host P (4*q))=3*P.card ∧
      maximum 3 (host P (8*q))=4*P.card ∧ maximum 3 (host P (16*q))=8*P.card := by
  have four : r 3 4=3 := high (by decide : 3≤3)
  simp only [factor (by decide : 0<3) P pf,four,eight,sixteen,mul_comm P.card,and_self]

end Erdos142HostJump
