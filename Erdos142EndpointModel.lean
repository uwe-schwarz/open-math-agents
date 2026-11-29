import Erdos142SumsetModel
import Erdos142BipartiteTransport
import Erdos142BoundedTransport

/-! Compression using an extrapolated endpoint of a three-term progression.
The output set is formed in the same prime group used to evaluate the
extrapolates in the matching theorem. -/
namespace Erdos142EndpointModel
open Finset Erdos142General Erdos142SumsetModel
open scoped Classical

/-- All extrapolations by one step from one point of the set through another. -/
def outputs (P : ℕ) (A : Finset ℕ) : Finset (ZMod P) :=
  (A ×ˢ A).image (fun v => 2*(v.1 : ZMod P)-(v.2 : ZMod P))

theorem mem_outputs {P : ℕ} {A : Finset ℕ} {x y : ℕ} (hx : x∈A) (hy : y∈A) :
    2*(x : ZMod P)-(y : ZMod P)∈outputs P A :=
  mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩

/-- Delete a site as an endpoint whenever a different extrapolate can round
to it. Every midpoint equality on the surviving image then lifts. -/
theorem compress {P : ℕ} [Fact P.Prime] (A : Finset ℕ) (guard : 2*A.sup id<P) :
    ∃ B ⊆ A, ∃ g : ℕ→ℕ, A.card ≤ 2*B.card ∧
      (∀ x∈B, g x < 32*(outputs P A).card) ∧ Set.InjOn g (↑B) ∧
      ∀ x∈B, ∀ y∈B, ∀ z∈B, g x+g z=2*g y → x+z=2*y := by
  classical
  by_cases empty : A=∅
  · subst A
    exact ⟨∅,by simp,fun _ => 0,by simp,by simp,by simp,by simp⟩
  let S := outputs P A
  let m := S.card
  have low (x : ℕ) (hx : x∈A) : x≤A.sup id := le_sup (f:=id) hx
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  have hm : 0 < m := card_pos.mpr ⟨_,mem_outputs hx hx⟩
  by_cases hp : 16*m≤P
  · let t := P/(16*m)
    have ht : 0<t := Nat.div_pos hp (by omega)
    have htp : t*(16*m)≤P := Nat.div_mul_le_self ..
    have hpt : P≤(32*m)*t := by
      have hmod := Nat.mod_lt P (by omega : 0<16*m)
      have hdiv := Nat.div_add_mod P (16*m)
      change 16*m*t+P%(16*m)=P at hdiv
      have := Nat.mul_le_mul_left (16*m) ht
      nlinarith
    let C := short P t
    let bad (x : ℕ) := (S.erase (x:ZMod P)).biUnion
      (fun s => C.image (fun w => w / ((x:ZMod P)-s)))
    have few (x : ℕ) : 2*(bad x).card≤P := by
      have count : (bad x).card ≤ m*C.card := calc
        _ ≤ ∑s ∈ S.erase (x:ZMod P), (C.image (fun w => w / ((x:ZMod P)-s))).card :=
          card_biUnion_le
        _ ≤ ∑_s ∈ S.erase (x:ZMod P), C.card := sum_le_sum (fun _ _ => card_image_le)
        _ ≤ ∑_s ∈ S, C.card := sum_le_sum_of_subset (erase_subset ..)
        _ = _ := by simp [m]
      have c : C.card≤4*t+2 := short_card ..
      have cost := Nat.mul_le_mul_left m c
      have hguard := Nat.mul_le_mul_left m ht
      nlinarith
    let D (u : ZMod P) := A.filter (fun x => u∈bad x)
    have total : 2*(∑u : ZMod P,(D u).card)≤A.card*P := calc
      _ = 2*(∑x∈A, (bad x).card) := by
        congr 1
        calc
          _ = ∑u : ZMod P, ∑x∈A, if u∈bad x then 1 else 0 := by simp [D]
          _ = ∑x∈A, ∑u : ZMod P, if u∈bad x then 1 else 0 := sum_comm
          _ = _ := by simp
      _ ≤ ∑_x ∈ A, P := by rw [mul_sum]; exact sum_le_sum (fun x _ => few x)
      _ = _ := by simp
    obtain ⟨u,_,minimal⟩ := univ.exists_min_image (fun u : ZMod P => (D u).card) univ_nonempty
    have cheap : 2*(D u).card≤A.card := by
      have e := sum_le_sum (s:=univ) minimal
      simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at e
      apply Nat.le_of_mul_le_mul_right _ (Fact.out : P.Prime).pos
      nlinarith [Nat.mul_le_mul_left 2 e]
    let B := A \ D u
    let g (x : ℕ) := (u*x).val/t
    have reflect (x : ℕ) (hx : x∈B) (y : ℕ) (hy : y∈B) (z : ℕ) (hz : z∈B)
        (h : g x+g z=2*g y) : x+z=2*y := by
      by_contra ne
      have hxA := (mem_sdiff.mp hx).1
      have hyA := (mem_sdiff.mp hy).1
      have hzA := (mem_sdiff.mp hz).1
      let s : ZMod P := 2*(y : ZMod P)-(z : ZMod P)
      have hs : s∈S := mem_outputs hyA hzA
      have neq : (x:ZMod P)≠s := by
        intro e
        have ee : (↑(x+z : ℕ):ZMod P)=(↑(2*y : ℕ):ZMod P) := by
          push_cast
          dsimp [s] at e
          linear_combination e
        have both := congrArg ZMod.val ee
        simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x+z<P by
          have := low x hxA; have := low z hzA; omega),
          Nat.mod_eq_of_lt (show 2*y<P by have := low y hyA; omega)] at both
        exact ne both
      have witness : u*((x:ZMod P)-s)∈C := by
        convert rounded ht u h using 2
        push_cast
        dsimp [s]
        ring
      have impossible : u∈bad x := mem_biUnion.mpr
        ⟨s,mem_erase.mpr ⟨Ne.symm neq,hs⟩,
          mem_image.mpr ⟨_,witness,mul_div_cancel_right₀ u (sub_ne_zero.mpr neq)⟩⟩
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxA,impossible⟩)
    have split := card_sdiff_of_subset (filter_subset (fun x => u∈bad x) A)
    change B.card=A.card-(D u).card at split
    refine ⟨B,sdiff_subset,g,by omega,?_,?_,reflect⟩
    · intro x _
      exact (Nat.div_lt_iff_lt_mul ht).mpr ((u*x).val_lt.trans_le hpt)
    · intro x hx y hy e
      have := reflect x hx y hy y hy (by rw [e]; omega)
      omega
  · refine ⟨A,Subset.rfl,id,by omega,?_,Set.injOn_id _,by simp⟩
    intro x hx
    change x<32*m
    have := low x hx
    omega

theorem endpoint_bound {k P : ℕ} [Fact P.Prime] (hk : 3≤k) (A : Finset ℕ)
    (guard : 2*A.sup id<P) (free : APFree k A) :
    A.card ≤ 2*r k (32*(outputs P A).card) := by
  classical
  obtain ⟨B,sub,g,large,fit,inj,refl⟩ := compress A guard
  have f : APFree k B := fun a d h => free a d (fun j hj => sub (h j hj))
  have inside : B.image g ⊆ range (32*(outputs P A).card) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (fit x hx)
  have bound := le_r inside (free_image hk f refl)
  rw [card_image_of_injOn inj] at bound
  exact large.trans (Nat.mul_le_mul_left 2 bound)

/-- A partial matching avoiding a prescribed set of extrapolates.
Both unmatched sides have the same size. -/
theorem partial_avoid {k P : ℕ} [Fact P.Prime] (hk : 3≤k) (A : Finset ℕ)
    (guard : 2*A.sup id<P) (free : APFree k A) (T : Finset (ZMod P)) :
    ∃ C : Finset A, ∃ f : C ↪ A, A.card ≤ C.card+2*r k (32*T.card) ∧
      ∀ x : C, 2*((x.val.val : ℕ) : ZMod P)-((f x).val : ZMod P)∉T := by
  classical
  let allowed (x : A) := (univ : Finset A).filter
    (fun y => 2*(x.val : ZMod P)-(y.val : ZMod P)∉T)
  have hall (U : Finset A) : U.card≤(U.biUnion allowed).card+2*r k (32*T.card) := by
    let V := U.biUnion allowed
    let B := (U \ V).image (fun z : A => z.val)
    have sub : B⊆A := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.property
    have fits : outputs P B⊆T := by
      intro t ht
      obtain ⟨⟨x,y⟩, hxy,rfl⟩ := mem_image.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_product.mp hxy).1
      obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_product.mp hxy).2
      by_contra notin
      exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr
        ⟨b,(mem_sdiff.mp hb).1,mem_filter.mpr ⟨mem_univ _,notin⟩⟩)
    have bound := endpoint_bound (P:=P) hk B
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (sup_mono sub)) guard)
      (fun a d hit => free a d (fun j hj => sub (hit j hj)))
    have budget := bound.trans (Nat.mul_le_mul_left 2
      (r_mono k (Nat.mul_le_mul_left 32 (card_le_card fits))))
    have bc : B.card=(U \ V).card := card_image_of_injective _ Subtype.val_injective
    have cover : U ⊆ (U \ V) ∪ V := by
      intro x hx
      by_cases xv : x∈V
      · exact mem_union_right _ xv
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,xv⟩)
    have hs := (card_le_card cover).trans (card_union_le ..)
    change U.card≤V.card+2*r k (32*T.card)
    omega
  obtain ⟨C,f,h,good⟩ := Erdos142BipartiteTransport.hall_deficit
    allowed (2*r k (32*T.card)) (fun U => by
      convert hall U using 2
      congr 1
      ext v
      simp only [mem_biUnion])
  exact ⟨C,f,by simpa using h,fun x=>(mem_filter.mp (good x)).2⟩

/-- A permutation of the source with few extrapolates in a prescribed target. -/
theorem avoid {k P : ℕ} [Fact P.Prime] (hk : 3≤k) (A : Finset ℕ)
    (guard : 2*A.sup id<P) (free : APFree k A) (T : Finset (ZMod P)) :
    ∃ σ : Equiv.Perm A, (univ.filter (fun x : A =>
      2*(x.val : ZMod P)-((σ x).val : ZMod P)∈T)).card ≤ 2*r k (32*T.card) := by
  classical
  obtain ⟨C,f,h,good⟩ := partial_avoid hk A guard free T
  let e := Equiv.ofInjective f f.injective
  let σ : Equiv.Perm A := Equiv.extendSubtype e
  have sub : univ.filter (fun x : A => 2*(x.val : ZMod P)-((σ x).val : ZMod P)∈T)
      ⊆ univ \ C := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun xc=>?_⟩
    have hit := (mem_filter.mp hx).2
    rw [show σ x=(e ⟨x,xc⟩).val from Equiv.extendSubtype_apply_of_mem e x xc] at hit
    exact good ⟨x,xc⟩ hit
  have count := card_sdiff_add_card_eq_card (subset_univ C)
  simp only [card_univ,Fintype.card_coe] at count
  exact ⟨σ,(card_le_card sub).trans (by omega)⟩

/-- A common subcoupling bounded simultaneously on every extrapolate. After
division by P times the size of A, its two marginals are bounded by uniform
measure, its point masses by (t+1)/P and its missing mass by the indicated
Hall error divided by the size of A. -/
theorem capped {k P t : ℕ} [Fact P.Prime] (hk : 3≤k) (ht : 0<t)
    (A : Finset ℕ) (ha : A.Nonempty) (guard : 2*A.sup id<P) (free : APFree k A) :
    ∃ W : A→A→ℕ, (∀ x, (∑y,W x y)≤P) ∧ (∀ y, (∑x,W x y)≤P) ∧
      P*A.card ≤ (∑x,∑y,W x y)+P*(2*r k (32*(P/t))) ∧
      ∀ d, Erdos142BoundedTransport.hist
        (fun x y : A => 2*(x.val : ZMod P)-(y.val : ZMod P)) W d ≤ (t+1)*A.card := by
  classical
  let op (x y : A) := 2*(x.val : ZMod P)-(y.val : ZMod P)
  have hpos : 0<Fintype.card A := by simpa using card_pos.mpr ha
  have hT (T : Finset (ZMod P)) (hsize : T.card≤P/t) :
      ∃ σ : Equiv.Perm A, (univ.filter (fun x => op x (σ x)∈T)).card≤
        2*r k (32*(P/t)) := by
    obtain ⟨σ,c⟩ := avoid hk A guard free T
    exact ⟨σ,c.trans (Nat.mul_le_mul_left 2
      (r_mono k (Nat.mul_le_mul_left 32 hsize)))⟩
  simpa [op] using Erdos142BoundedTransport.pack op ht hpos hT

/-- The two summands give exact uniform marginals together. The first has
uniformly controlled extrapolate counts, while the second has small total
mass and controlled count at each individual extrapolate. -/
theorem diffuse_at {k P t : ℕ} [Fact P.Prime] (hk : 3≤k) (ht : 0<t)
    (A : Finset ℕ) (ha : A.Nonempty) (guard : 2*A.sup id<P) (free : APFree k A) :
    ∃ L : ℕ, 0<L ∧ ∃ U V : A→A→ℕ,
      (∀ x, (∑y,(U x y+V x y))=L*P) ∧
      (∀ y, (∑x,(U x y+V x y))=L*P) ∧
      (∑x,∑y,V x y)≤L*P*(2*r k (32*(P/t))) ∧
      ∀ d, Erdos142BoundedTransport.hist
        (fun x y : A=>2*(x.val : ZMod P)-(y.val : ZMod P)) U d≤L*((t+1)*A.card) ∧
        Erdos142BoundedTransport.hist
        (fun x y : A=>2*(x.val : ZMod P)-(y.val : ZMod P)) V d≤L*P := by
  classical
  let op (x y : A) := 2*(x.val : ZMod P)-(y.val : ZMod P)
  have inj (x : A) : Function.Injective (op x) := by
    intro y z eq
    have same : (y.val : ZMod P)=(z.val : ZMod P) := by
      dsimp [op] at eq
      linear_combination -eq
    have small (w : A) : w.val<P := by
      have := le_sup (s:=A) (f:=id) w.property
      change w.val≤A.sup id at this
      omega
    apply Subtype.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (small y),Nat.mod_eq_of_lt (small z)]
      using congrArg ZMod.val same
  obtain ⟨W,row,col,mass,cap⟩ := capped hk ht A ha guard free
  obtain ⟨L,hL,V,rr,cc,small,hV⟩ := Erdos142BoundedTransport.complete op inj
    W P (2*r k (32*(P/t))) row col (by simpa using mass)
  refine ⟨L,hL,fun x y=>L*W x y,V,rr,cc,small,fun d=>⟨?_,hV d⟩⟩
  rw [Erdos142BoundedTransport.hist_mul]
  exact Nat.mul_le_mul_left L (cap d)

private theorem ternary_power {k : ℕ} (hk : 3≤k) (j M : ℕ) :
    2^j*r k M ≤ r k (3^j*M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [pow_succ',Nat.mul_assoc] using
      (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk _)

/-- A scale with explicit geometric decay of the exceptional mass. -/
theorem diffuse {k P N : ℕ} [Fact P.Prime] (hk : 3≤k) (scale : P≤4*N)
    (A : Finset ℕ) (ha : A.Nonempty) (guard : 2*A.sup id<P)
    (free : APFree k A) (j : ℕ) :
    ∃ L : ℕ, 0<L ∧ ∃ U V : A→A→ℕ,
      (∀ x, (∑y,(U x y+V x y))=L*P) ∧
      (∀ y, (∑x,(U x y+V x y))=L*P) ∧
      2^j*(∑x,∑y,V x y) ≤ L*P*(2*r k N) ∧
      ∀ d, Erdos142BoundedTransport.hist
        (fun x y : A=>2*(x.val : ZMod P)-(y.val : ZMod P)) U d≤L*((128*3^j+1)*A.card) ∧
        Erdos142BoundedTransport.hist
        (fun x y : A=>2*(x.val : ZMod P)-(y.val : ZMod P)) V d≤L*P := by
  let t := 128*3^j
  have fit : 3^j*(32*(P/t))≤N := by
    have h := Nat.div_mul_le_self P t
    dsimp [t] at h ⊢
    nlinarith
  have small := (ternary_power hk j (32*(P/t))).trans (r_mono k fit)
  obtain ⟨L,hL,U,V,rr,cc,err,cap⟩ := diffuse_at hk (show 0<t by dsimp [t]; positivity)
    A ha guard free
  refine ⟨L,hL,U,V,rr,cc,?_,cap⟩
  calc
    _ ≤ 2^j*(L*P*(2*r k (32*(P/t)))) := Nat.mul_le_mul_left _ err
    _ = (L*P*2)*(2^j*r k (32*(P/t))) := by ring
    _ ≤ (L*P*2)*r k N := Nat.mul_le_mul_left _ small
    _ = _ := by ring

end Erdos142EndpointModel
