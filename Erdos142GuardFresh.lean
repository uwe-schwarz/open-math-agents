import Erdos142GuardReference
import Erdos142PairPacking
import Erdos142BohrUnits

/-! A randomized guarded cap inherits a signed midpoint discrepancy at a
frequency outside any prescribed pool. -/
noncomputable section
namespace Erdos142GuardFresh
open Finset ZMod Erdos142AffineComparison Erdos142ExternalDeficit Erdos142FourierPairs Erdos142General
open scoped Classical
variable {p h : ℕ} [Fact p.Prime] [NeZero h]

def orbit (h : ℕ) [NeZero h] (g : ZMod p) (U : Finset (ZMod p)) :=
  tagged (univ : Finset (ZMod h)) (fun j x=>g^j.val*x) U

/-- Every midpoint equation in the reference forces the same multiplier tag. -/
def Separated (h : ℕ) [NeZero h] (g : ZMod p) (U : Finset (ZMod p)) : Prop :=
  ∀i j k : ZMod h, ∀x∈U,∀y∈U,∀z∈U,g^i.val*x+g^k.val*z=g^j.val*y+g^j.val*y→i=j

/-- The active and inactive phase tests imply separation of all tags. -/
theorem separated_of_phase {g : ZMod p} (hg : IsPrimitiveRoot g h) {ι : Type*} [Fintype ι]
    (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (hit : ∀a b : ZMod h,a≠b → ∃t,a+t∈sites ∧ b+t∈sites ∧ color (a+t)≠color (b+t))
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) (ρ : ℝ)
    (sep : ∀ i j l, i≠j → 4*ρ<‖ψ l-ψ j*ψ j/ψ i‖)
    (U : Finset (ZMod p))
    (active : ∀x∈U, ∀a∈sites, ‖ZMod.stdAddChar (g^a.val*x)-ψ (color a)‖≤ρ)
    (inactive : ∀x∈U, ∀a∉sites, ∀z∈Erdos142PairPacking.forbidden ψ, 3*ρ<‖ZMod.stdAddChar (g^a.val*x)-z‖) :
    Separated h g U := by
  intro i j k x hx y hy z hz rel
  by_contra diff
  exact Erdos142PairPacking.no_mixed g hg sites color hit ψ unit ρ sep U active inactive i j k diff x hx y hy z hz rel

private theorem inject {g : ZMod p} (gn : g≠0) {U : Finset (ZMod p)} (pure : Separated h g U) :
    Set.InjOn (fun z : ZMod h×ZMod p=>g^z.1.val*z.2) ↑((univ : Finset (ZMod h)) ×ˢ U) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
  change g^i.val*x=g^j.val*y at eq
  have s := pure i j i x (mem_product.mp hx).2 y (mem_product.mp hy).2 x (mem_product.mp hx).2 (by rw [eq])
  subst j
  exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero _ gn) eq)

private theorem source_mid (S : Finset (ZMod p)) (hc : Folds.Free 3 S) {x y z : ZMod p}
    (hx : x∈S) (hy : y∈S) (hz : z∈S) (rel : x+z=y+y) : x=y := by
  have out := hc x (y-x) (fun j hj=>by
    interval_cases j
    · simpa using hx
    · simpa using hy
    · simpa only [Nat.cast_ofNat,show x+2*(y-x)=z by linear_combination -rel] using hz)
  exact (sub_eq_zero.mp out).symm

private theorem eligible (S U : Finset (ZMod p)) (cap : Folds.Free 3 S) {g : ZMod p}
    (gn : g≠0) (pure : Separated h g U) (v : FieldPair p) (vn : v.1≠0) :
    Folds.Free 3 (orbit h g (cell S U v)) := by
  intro a d terms
  have mem (j : ℕ) (hj : j<3) : ∃i:ZMod h,∃x∈U,v.1*x+v.2∈S ∧ g^i.val*x=a+(j:ZMod p)*d := by
    obtain ⟨⟨i,x⟩,hh,eq⟩ := mem_image.mp (terms j hj)
    have hx := mem_filter.mp (mem_product.mp hh).2
    exact ⟨i,x,hx.1,hx.2,eq⟩
  obtain ⟨i,x,hx,ax,ex⟩ := mem 0 (by decide)
  obtain ⟨j,y,hy,ay,ey⟩ := mem 1 (by decide)
  obtain ⟨k,z,hz,az,ez⟩ := mem 2 (by decide)
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at ex ey ez
  have rel : g^i.val*x+g^k.val*z=g^j.val*y+g^j.val*y := by rw [ex,ey,ez]; ring
  have same := pure i j k x hx y hy z hz rel
  have same' := pure k j i z hz y hy x hx ((add_comm ..).trans rel)
  subst i; subst k
  have xy := mul_left_cancel₀ (pow_ne_zero _ gn) (show g^j.val*(x+z)=g^j.val*(y+y) by simpa [mul_add] using rel)
  have ab := source_mid S cap ax ay az (by linear_combination v.1*xy)
  have e := mul_left_cancel₀ vn (add_right_cancel ab)
  rw [e] at ex
  linear_combination ex-ey

omit [Fact p.Prime] in
private theorem mono {ι : Type*} (J : Finset ι) (lab : ι→ZMod p→ZMod p) {U V : Finset (ZMod p)}
    (incl : U⊆V) : tagged J lab U⊆tagged J lab V := image_subset_image (product_subset_product subset_rfl incl)

private theorem two_masks (S U₀ U₁ I : Finset (ZMod p)) {g : ZMod p} (gn : g≠0)
    (pure : Separated h g U₀) (sub : U₁⊆U₀) {E : ℝ} (en : 0≤E)
    (budget : (S.card:ℝ)*h^2*I.card*(U₀.card+U₁.card)≤((p:ℝ)-1)*E^2) :
    ∃v : FieldPair p,v.1≠0 ∧ ∀ξ∈I,
      ‖coeff (orbit h g (cell S U₀ v)) ξ-(density S:ℂ)*coeff (orbit h g U₀) ξ‖≤E ∧
      ‖coeff (orbit h g (cell S U₁ v)) (-(2*ξ))-(density S:ℂ)*coeff (orbit h g U₁) (-(2*ξ))‖≤E := by
  let J := (univ : Finset (ZMod h))
  let lab (j : ZMod h) (x : ZMod p) := g^j.val*x
  let U (i : Bool×ZMod p) := if i.1 then U₁ else U₀
  let k (i : Bool×ZMod p) := if i.1 then -(2*i.2) else i.2
  let P := (univ : Finset Bool) ×ˢ I
  have cap (i : Bool×ZMod p) : U i⊆U₀ := by dsimp only [U]; split_ifs <;> first | exact sub | exact subset_rfl
  have inj (i) : Set.InjOn (fun z : ZMod h×ZMod p=>lab z.1 z.2) ↑(J ×ˢ U i) :=
    (inject gn pure).mono (product_subset_product subset_rfl (cap i))
  obtain ⟨v,vn,all⟩ := many_masks S J lab P U k inj
  let err (i : Bool×ZMod p) := ‖coeff (orbit h g (cell S (U i) v)) (k i)-
      (density S:ℂ)*coeff (orbit h g (U i)) (k i)‖
  have sumU : (∑i∈P,((U i).card:ℝ))=I.card*(U₀.card+U₁.card) := by
    simp [P,U,sum_product,mul_add,add_comm]
  rw [sumU,show J.card=h from by simp [J]] at all
  have pp : 0<(p:ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (Fact.out : p.Prime).one_lt
  have total : (∑i∈P,err i^2)≤E^2 := (mul_le_mul_iff_right₀ pp).mp (all.trans (by nlinarith only [budget]))
  have each (i) (hi : i∈P) : err i≤E := (sq_le_sq₀ (norm_nonneg _) en).mp
    ((single_le_sum (f:=fun j=>err j^2) (fun _ _=>sq_nonneg _) hi).trans total)
  exact ⟨v,vn,fun ξ hi=>⟨each (false,ξ) (mem_product.mpr ⟨mem_univ _,hi⟩),
    each (true,ξ) (mem_product.mpr ⟨mem_univ _,hi⟩)⟩⟩

private theorem coeff_zero (S : Finset (ZMod p)) : coeff S 0=(S.card:ℂ) := by
  simp [coeff,dft_apply_zero,indicator]

/-- The source is arbitrary and the tagged reference may be chosen before its
affine image. A guard guaranteeing separated tags and a half-sized reflecting
core gives a new midpoint frequency. Both sampling tolerances are finite. -/
theorem model (S U₀ U₁ V K : Finset (ZMod p)) (free : Folds.Free 3 S) {g : ZMod p}
    (gn : g≠0) (pure : Separated h g U₀) (small : U₁⊆U₀) (inside : V⊆U₀)
    (core : U₀.card≤2*V.card) (reflect : ∀y∈U₁,∀x∈V,2*y-x∈U₀)
    {E u : ℝ} (en : 0≤E) (un : 0≤u) :
    let T₀ := orbit h g U₀
    let T₁ := orbit h g U₁
    let P := pool K T₁ u
    let ρ := density S
    let c : ℝ := 1/(2*h)
    E≤ρ*T₀.card → (S.card:ℝ)*h^2*(insert 0 P).card*(U₀.card+U₁.card)≤((p:ℝ)-1)*E^2 →
    (p:ℝ)*T₁.card+ρ^3*u*p*T₀.card+P.card*E*(2*T₀.card*T₁.card+T₀.card^2)<
      3/4*(p:ℝ)*ρ^3*c*T₀.card*T₁.card →
    ∃v : FieldPair p,v.1≠0 ∧ Folds.Free 3 (orbit h g (cell S U₀ v)) ∧
      ∃ξ∉P,c*ρ^2*T₁.card/8<‖coeff (orbit h g (cell S U₁ v)) (-(2*ξ))‖ := by
  intro T₀ T₁ P ρ c accuracy sampling budget
  let J : Finset (ZMod h) := univ
  let f (j : ZMod h) (x : ZMod p) := g^j.val*x
  have inj₀ := inject gn pure
  have inj₁ := inj₀.mono (product_subset_product subset_rfl small)
  have card₀ : T₀.card=h*U₀.card := by simp only [T₀,orbit,tagged,card_image_of_injOn inj₀,card_product,card_univ,ZMod.card]
  have card₁ : T₁.card=h*U₁.card := by simp only [T₁,orbit,tagged,card_image_of_injOn inj₁,card_product,card_univ,ZMod.card]
  have area := tag_rectangle J U₀ U₁ V f inside inj₀ inj₁ (fun j _ y _ x _=>by dsimp [f]; ring) reflect
  change J.card*U₁.card*V.card≤ mass T₀ T₁ at area
  rw [show J.card=h by simp [J]] at area
  have hr : (0:ℝ)<h := by exact_mod_cast NeZero.pos h
  have ρn : 0≤ρ := by dsimp [ρ,density]; positivity
  have ρu : ρ≤1 := by
    have pr : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    apply (div_le_one pr).mpr
    exact_mod_cast (card_le_univ S).trans_eq (ZMod.card p)
  have c0 : 0≤c := by dsimp [c]; positivity
  have baseline : c*T₀.card*T₁.card≤ mass T₀ T₁ := by
    rw [card₀,card₁]; dsimp only [c]; push_cast
    have b : (h:ℝ)*U₁.card*V.card≤ mass T₀ T₁ := by exact_mod_cast area
    have d : (U₀.card:ℝ)≤2*V.card := by exact_mod_cast core
    have v := mul_le_mul_of_nonneg_left d (mul_nonneg hr.le (Nat.cast_nonneg U₁.card))
    rw [show 1/(2*(h:ℝ))*(h*U₀.card)*(h*U₁.card)=(h*U₁.card*U₀.card)/2 by field_simp]
    linarith
  obtain ⟨v,vn,all⟩ := two_masks S U₀ U₁ (insert 0 P) gn pure small en sampling
  let A := orbit h g (cell S U₀ v)
  let D := orbit h g (cell S U₁ v)
  have cap := eligible S U₀ free gn pure v vn
  have aT : A⊆T₀ := mono J f (filter_subset ..)
  have dT : D⊆T₁ := mono J f (filter_subset ..)
  have da : D⊆A := mono J f (filter_subset_filter _ small)
  have size : (A.card:ℝ)≤2*ρ*T₀.card := by
    have z := (all 0 (mem_insert_self ..)).1
    change ‖coeff A 0-(ρ:ℂ)*coeff T₀ 0‖≤E at z
    rw [coeff_zero,coeff_zero,←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_mul,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at z
    linarith [le_abs_self ((A.card:ℝ)-ρ*T₀.card)]
  refine ⟨v,vn,cap,?_⟩
  have sourceBound (ξ) : ‖coeff A ξ‖≤(T₀.card:ℝ) :=
    (Erdos142BohrSpectral.norm_indicator_transform A ξ).trans (by exact_mod_cast card_le_card aT)
  have midpointBound (ξ) : ‖coeff D ξ‖≤(T₁.card:ℝ) :=
    (Erdos142BohrSpectral.norm_indicator_transform D ξ).trans (by exact_mod_cast card_le_card dT)
  have refBound (ξ) : ‖(ρ:ℂ)*coeff T₀ ξ‖≤(T₀.card:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ρn]
    exact (mul_le_of_le_one_left (norm_nonneg _) ρu).trans (Erdos142BohrSpectral.norm_indicator_transform T₀ ξ)
  apply fresh A D T₀ T₁ K ρn en un c0 da cap sourceBound refBound midpointBound
    (fun ξ hξ=>(all ξ (mem_insert_of_mem hξ)).1) (fun ξ hξ=>(all ξ (mem_insert_of_mem hξ)).2) size baseline
  have le := mul_le_mul_of_nonneg_left (show (D.card:ℝ)≤T₁.card by exact_mod_cast card_le_card dT) (Nat.cast_nonneg p)
  change (p:ℝ)*D.card+_+P.card*E*(2*(T₀.card:ℝ)*T₁.card+T₀.card^2)<_
  linarith only [budget,le]

/-- Sufficient size of the ambient field for the two variance and signed-deficit
inequalities. The parameter Q bounds both inverse densities, the orbit size
and the number of prescribed frequencies. -/
theorem ample {S U₀ U₁ T₀ T₁ I : Finset (ZMod p)} {Q : ℝ}
    (q32 : 32≤Q) (hp : Q^48≤(p:ℝ)) (hs : 1/Q≤density S)
    (ht : (p:ℝ)/Q≤T₁.card) (tt : T₁.card≤T₀.card)
    (hh : (h:ℝ)≤Q) (hi : (I.card:ℝ)≤Q) :
    let ρ := density S
    let c : ℝ := 1/(2*h)
    let u : ℝ := T₁.card/(32*h*Q)
    let E : ℝ := p/Q^16
    let P := pool I T₁ u
    0≤E ∧ 0≤u ∧ E≤ρ*T₀.card ∧
    (S.card:ℝ)*h^2*(insert 0 P).card*(U₀.card+U₁.card)≤((p:ℝ)-1)*E^2 ∧
    (p:ℝ)*T₁.card+ρ^3*u*p*T₀.card+P.card*E*(2*T₀.card*T₁.card+T₀.card^2)<
       3/4*(p:ℝ)*ρ^3*c*T₀.card*T₁.card := by
  intro ρ c u E P
  have q1 : 1≤Q := by linarith
  have qp : 0<Q := by linarith
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0<(h:ℝ) := by exact_mod_cast NeZero.pos h
  have t1 : 0<(T₁.card:ℝ) := (div_pos pp qp).trans_le ht
  have t0 : (T₁.card:ℝ)≤T₀.card := by exact_mod_cast tt
  have dn : 0<ρ := (div_pos one_pos qp).trans_le hs
  have powers (i j : ℕ) (ij : i≤j) : Q^i≤Q^j := pow_le_pow_right₀ q1 ij
  have pq : Q≤(p:ℝ) := (by simpa using powers 1 48 (by decide) : Q≤Q^48).trans hp
  have p2 : 2<p := by exact_mod_cast (by linarith : 2<(p:ℝ))
  have un : 0<u := by dsimp [u]; positivity
  have en : 0<E := by dsimp [E]; positivity
  have addCost := pool_added_cost I T₁ un.le (Erdos142BohrUnits.negDouble_inj p2)
  change ((P\I).card:ℝ)*u^2≤_ at addCost
  have pT : (p:ℝ)≤T₁.card*Q := (div_le_iff₀ qp).mp ht
  have count : ((P\I).card:ℝ)≤1024*Q^5 := by
    apply (mul_le_mul_iff_left₀ (show 0<(T₁.card:ℝ)^2 by positivity)).mp
    have b : (1024:ℝ)*h^2*Q^2>0 := by positivity
    have a := mul_le_mul_of_nonneg_left addCost b.le
    dsimp only [u] at a
    have eq : 1024*(h:ℝ)^2*Q^2*(((P\I).card:ℝ)*(T₁.card/(32*h*Q))^2)=
        ((P\I).card:ℝ)*T₁.card^2 := by field_simp; ring
    rw [eq] at a
    calc
      ((P\I).card:ℝ)*T₁.card^2≤1024*(h:ℝ)^2*Q^2*(p*T₁.card) := a
      _ ≤1024*Q^2*Q^2*((T₁.card*Q)*T₁.card) := by gcongr
      _ = _ := by ring
  have cardP : (P.card:ℝ)+1≤Q^8 := by
    have inc : I⊆P := subset_union_left
    have n := card_sdiff_add_card_eq_card inc
    have e : ((P\I).card:ℝ)+I.card=P.card := by exact_mod_cast n
    have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) q32 3
    have md : 1026*Q^5≤Q^8 := by
      rw [show Q^8=Q^3*Q^5 by ring]
      gcongr
      norm_num at lo
      linarith
    have five := powers 1 5 (by decide)
    simp only [pow_one] at five
    linarith only [md,count,e,hi,five,q1]
  have cp : (P.card:ℝ)≤Q^8 := by linarith
  have insertP : ((insert 0 P).card:ℝ)≤Q^8 := le_trans (by exact_mod_cast card_insert_le 0 P) cardP
  have accu : E≤ρ*T₀.card := calc
    E ≤ p/Q^2 := div_le_div_of_nonneg_left pp.le (by positivity) (powers 2 16 (by decide))
    _ = (1/Q)*((p:ℝ)/Q) := by ring
    _ ≤ _ := by gcongr; exact ht.trans t0
  have sample : (S.card:ℝ)*h^2*(insert 0 P).card*(U₀.card+U₁.card)≤((p:ℝ)-1)*E^2 := calc
    _ ≤ (p:ℝ)*Q^2*Q^8*(p+p) := by gcongr <;> exact (card_le_univ _).trans_eq (ZMod.card p)
    _ = (2*Q^42)*((p:ℝ)/Q^16)^2 := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have q6 := powers 1 6 (by decide)
      simp only [pow_one] at q6
      have w : 3*Q^42≤Q^48 := by rw [show Q^48=Q^6*Q^42 by ring]; gcongr; linarith
      have q42 := powers 0 42 (by decide)
      simp only [pow_zero] at q42
      linarith only [q42,w,hp]
  let scale : ℝ := (p:ℝ)*ρ^3*c*T₀.card*T₁.card
  have qs : (p:ℝ)^3/(2*Q^6)≤ scale := calc
    _ = (p:ℝ)*(1/Q)^3*(1/(2*Q))*(p/Q)*(p/Q) := by ring
    _ ≤ _ := by
      dsimp only [scale,c]
      gcongr
      · exact ht.trans t0
  have tail : ρ^3*u*p*T₀.card≤ scale/16 := by
    have exactValue : ρ^3*u*p*T₀.card=scale/(16*Q) := by dsimp [u,scale,c]; ring
    rw [exactValue]; apply div_le_div_of_nonneg_left (by dsimp [scale,c]; positivity) (by norm_num) (by linarith)
  have hd : (p:ℝ)*T₁.card≤ scale/8 := calc
    _ ≤ (p:ℝ)*p := by gcongr; exact (card_le_univ _).trans_eq (ZMod.card p)
    _ ≤ (p:ℝ)^3/(2*Q^6)/8 := by
      have w : 16*Q^6≤Q^48 := by
        rw [show Q^48=Q^42*Q^6 by ring]
        gcongr
        have eq := powers 1 42 (by decide)
        simp only [pow_one] at eq
        linarith
      field_simp
      linarith only [w,hp]
    _ ≤ _ := by gcongr
  have hc : (P.card:ℝ)*E*(2*T₀.card*T₁.card+T₀.card^2)≤ scale/8 := calc
    _ ≤ Q^8*E*(2*(p:ℝ)*p+p^2) := by gcongr <;> exact (card_le_univ _).trans_eq (ZMod.card p)
    _ = 3*(p:ℝ)^3/Q^8 := by dsimp [E]; field_simp; ring
    _ ≤ (p:ℝ)^3/(2*Q^6)/8 := by
      field_simp
      have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) q32 2
      norm_num at sq
      linarith only [sq]
    _ ≤ _ := by gcongr
  refine ⟨en.le,un.le,accu,sample,?_⟩
  have pos : 0 < scale := (div_pos (pow_pos pp 3) (by positivity)).trans_le qs
  change _<3/4*(p:ℝ)*ρ^3*c*T₀.card*T₁.card
  dsimp only [scale] at pos hd tail hc
  linarith only [pos,hd,tail,hc]

/-- Every prescribed pool of size at most Q can be avoided by a balanced
midpoint coefficient at raw source density, provided the characteristic
exceeds Q^48. -/
theorem relative_model (S U₀ U₁ V I : Finset (ZMod p)) (free : Folds.Free 3 S) {g : ZMod p}
    (gn : g≠0) (pure : Separated h g U₀) (small : U₁⊆U₀) (inside : V⊆U₀)
    (core : U₀.card≤2*V.card) (reflect : ∀y∈U₁,∀x∈V,2*y-x∈U₀)
    {Q : ℝ} (q32 : 32≤Q) (hp : Q^48≤(p:ℝ)) (hs : 1/Q≤density S)
    (ht : (p:ℝ)/Q≤(orbit h g U₁).card) (hh : (h:ℝ)≤Q) (hi : (I.card:ℝ)≤Q) :
    let T₁ := orbit h g U₁
    let ρ := density S
    ∃v : FieldPair p,v.1≠0 ∧ Folds.Free 3 (orbit h g (cell S U₀ v)) ∧ ∃ξ∉I,
      ‖coeff T₁ (-(2*ξ))‖≤T₁.card/(32*h*Q) ∧
      ρ^2*T₁.card/(32*h)<
        ‖coeff (orbit h g (cell S U₁ v)) (-(2*ξ))-(ρ:ℂ)*coeff T₁ (-(2*ξ))‖ := by
  intro T₁ ρ
  let T₀ := orbit h g U₀
  let u : ℝ := T₁.card/(32*h*Q)
  have tt : T₁.card≤T₀.card := card_le_card (mono _ _ small)
  obtain ⟨en,un,e0,sample,cost⟩ := ample (U₀:=U₀) (U₁:=U₁) q32 hp hs ht tt hh hi
  obtain ⟨v,vn,cap,ξ,fresh,big⟩ := model S U₀ U₁ V I free gn pure small inside core reflect en un e0 sample cost
  have ξI : ξ∉I := fun xi=>fresh (mem_union_left _ xi)
  have low : ‖coeff T₁ (-(2*ξ))‖≤u := le_of_not_gt (fun large=>fresh (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,large⟩)))
  refine ⟨v,vn,cap,ξ,ξI,low,?_⟩
  have qp : 0<Q := by linarith
  have hr : 0<(h:ℝ) := by exact_mod_cast NeZero.pos h
  have rn : 0≤ρ := (div_pos one_pos qp).le.trans hs
  have bound : ‖(ρ:ℂ)*coeff T₁ (-(2*ξ))‖≤ρ*u := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rn]
    gcongr
  have term : ρ*u≤ρ^2*T₁.card/(32*h) := calc
    _ = (1/Q)*(ρ*T₁.card/(32*h)) := by dsimp [u]; ring
    _ ≤ ρ*(ρ*T₁.card/(32*h)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring
  have tri := norm_sub_norm_le (coeff (orbit h g (cell S U₁ v)) (-(2*ξ))) ((ρ:ℂ)*coeff T₁ (-(2*ξ)))
  change (1/(2*(h:ℝ)))*ρ^2*T₁.card/8<_ at big
  rw [show (1/(2*(h:ℝ)))*ρ^2*T₁.card/8=2*(ρ^2*T₁.card/(32*h)) by ring] at big
  linarith only [tri,big,bound,term]

/-- The prime-order guard supplies the two reference regions and the reflecting
core on which the affine comparison applies. -/
theorem prime_model {K M m : ℕ} (hh : h.Prime) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    {ι : Type*} [Fintype ι] (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (hit : ∀a b : ZMod h,a≠b → ∃t,a+t∈sites ∧ b+t∈sites ∧ color (a+t)≠color (b+t))
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) {s r w : ℝ}
    (sep : ∀ i j l, i≠j → 4*w<‖ψ l-ψ j*ψ j/ψ i‖)
    (room : sites.card+1<h) (large : ((h-1)*K)^(h-1)<p)
    (sp : 0<s) (rp : 0<r) (r1 : r≤1) (mp : 0<M) (fit : M≤K)
    (width : 8*(sites.card:ℝ)≤K*s^2) (fee : 32*h*(Erdos142PairPacking.forbidden ψ).card≤M)
    (layers : 2*K^sites.card≤2^m) (steps : 0 < m)
    (active : 3*s+4*Real.pi*m*r≤w) (inactive : 3*w+4*Real.pi*m*r≤1/(2*(M:ℝ))) :
    ∃ U₀ U₁ : Finset (ZMod p), U₁⊆U₀ ∧ p≤2*K^sites.card*U₀.card ∧
      (r/4)^h*(p:ℝ)≤U₁.card ∧ ∀ S I : Finset (ZMod p), Folds.Free 3 S → ∀ Q : ℝ,
      let T₁ := orbit h g U₁
      let ρ := density S
      32≤Q → Q^48≤(p:ℝ) → 1/Q≤ρ → (p:ℝ)/Q≤T₁.card → (h:ℝ)≤Q → (I.card:ℝ)≤Q →
      ∃v : FieldPair p,v.1≠0 ∧ Folds.Free 3 (orbit h g (cell S U₀ v)) ∧ ∃ξ∉I,
        ‖coeff T₁ (-(2*ξ))‖≤T₁.card/(32*h*Q) ∧
        ρ^2*T₁.card/(32*h)<
          ‖coeff (orbit h g (cell S U₁ v)) (-(2*ξ))-(ρ:ℂ)*coeff T₁ (-(2*ξ))‖ := by
  let θ (i : sites) := ψ (color i.val)
  obtain ⟨U₀,U₁,V,small,incl,half,grow,narrow,refl,guard⟩ :=
    Erdos142GuardReference.prime_reference hh hg sites θ (Erdos142PairPacking.forbidden ψ)
      (fun _=>unit _) (Erdos142PairPacking.forbidden_unit unit) room large sp rp r1 mp fit width fee layers steps active inactive
  have pure := separated_of_phase hg sites color hit ψ unit w sep U₀
    (fun x hx a ha=>(guard x hx).1 ⟨a,ha⟩) (fun x hx=>(guard x hx).2)
  have gn : g≠0 := by
    intro zero
    have eq := hg.pow_eq_one
    simp [zero,hh.ne_zero] at eq
  exact ⟨U₀,U₁,small,grow.trans (Nat.mul_le_mul_left _ (card_le_card incl)),narrow,
    fun S I hc _=>relative_model S U₀ U₁ V I hc gn pure small incl half refl⟩

end Erdos142GuardFresh
