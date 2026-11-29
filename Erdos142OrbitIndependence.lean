import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Short signed relations among powers of a primitive root in a prime
field force a small field characteristic, via the complex cyclotomic norm. -/
noncomputable section
namespace Erdos142OrbitIndependence
open Polynomial Finset
open scoped Classical

private def word {n : ℕ} (c : Fin n→ℤ) : ℤ[X] := ∑i : Fin n,monomial i.val (c i)

private lemma word_coeff {n : ℕ} (c : Fin n→ℤ) (i : Fin n) : (word c).coeff i.val=c i := by
  rw [word,finsetSum_coeff,sum_eq_single i]
  · simp [coeff_monomial]
  · intro l _ ne
    simp [coeff_monomial,Fin.val_ne_of_ne ne]
  · simp

private lemma degree_lt {n : ℕ} (c : Fin n→ℤ) (nz : word c≠0) : (word c).natDegree<n := by
  by_contra! ge
  have zero : (word c).coeff (word c).natDegree=0 := by
    rw [word,finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    have diff : i.val≠(word c).natDegree := by have := i.isLt; omega
    change ((monomial i.val (c i)).coeff (word c).natDegree)=0
    simp only [coeff_monomial,Finsupp.single_apply,diff,ite_false]
  exact nz (leadingCoeff_eq_zero.mp (by simpa only [coeff_natDegree] using zero))

private lemma eval_word {R : Type*} [CommRing R] {n : ℕ} (c : Fin n→ℤ) (g : R) :
    ((word c).map (Int.castRingHom R)).eval g=∑i : Fin n,(c i:R)*g^i.val := by
  rw [eval_map,word,eval₂_finsetSum]
  simp only [eval₂_monomial,Int.coe_castRingHom]

private def normRel {n : ℕ} (h : ℕ) (c : Fin n→ℤ) : ℤ := (cyclotomic h ℤ).resultant (word c)

private lemma normRel_ne_of_not_dvd {n h : ℕ} (hh : 0<h) (c : Fin n→ℤ)
    (nd : ¬cyclotomic h ℚ ∣ (word c).map (Int.castRingHom ℚ)) : normRel h c≠0 := by
  let φ := Int.castRingHom ℚ
  let F := cyclotomic h ℚ
  let Q := (word c).map φ
  have dq : Q.natDegree=(word c).natDegree := natDegree_map_eq_of_injective φ.injective_int _
  have cop : IsCoprime F Q := (cyclotomic.irreducible_rat hh).coprime_iff_not_dvd.mpr nd
  have nr := resultant_ne_zero F Q cop
  intro z
  apply nr
  change (cyclotomic h ℚ).resultant ((word c).map φ) _ _ =0
  rw [dq,show F.natDegree=(cyclotomic h ℤ).natDegree by simp [F,natDegree_cyclotomic],
    ←map_cyclotomic h φ,resultant_map_map]
  exact (φ.congr_arg z).trans φ.map_zero

private lemma normRel_ne {n h : ℕ} (hh : 0<h) (hn : n≤h.totient) (c : Fin n→ℤ) (cw : word c≠0) :
    normRel h c≠0 := by
  apply normRel_ne_of_not_dvd hh
  intro d
  let φ := Int.castRingHom ℚ
  have qnz : (word c).map φ≠0 := fun e => cw ((Polynomial.map_eq_zero_iff φ.injective_int).mp e)
  have bound := natDegree_le_of_dvd d qnz
  rw [natDegree_cyclotomic,natDegree_map_eq_of_injective φ.injective_int] at bound
  have := degree_lt c cw
  omega

private lemma norm_bound {n h : ℕ} (hh : 0<h) (c : Fin n→ℤ) :
    (normRel h c).natAbs ≤ (∑i : Fin n,(c i).natAbs)^h.totient := by
  let φ := Int.castRingHom ℂ
  let Q := (word c).map φ
  let L : ℕ := ∑i : Fin n,(c i).natAbs
  have prim := Complex.isPrimitiveRoot_exp h hh.ne'
  have factor : ((normRel h c:ℤ):ℂ) = ∏z∈primitiveRoots h ℂ,Q.eval z := by
    change φ (_)=_
    rw [normRel,←resultant_map_map,map_cyclotomic]
    rw [show (cyclotomic h ℤ).natDegree=(cyclotomic h ℂ).natDegree by simp [natDegree_cyclotomic],
      cyclotomic_eq_prod_X_sub_primitiveRoots prim,resultant_prod_left]
    · apply prod_congr rfl
      intro z _
      rw [natDegree_X_sub_C,resultant_X_sub_C_left]
      exact natDegree_map_le
    · simp
    · exact natDegree_map_le
  have each (z : ℂ) (hz : z∈primitiveRoots h ℂ) : ‖Q.eval z‖≤L := by
    have rt := (mem_primitiveRoots hh).mp hz
    have zn : ‖z‖=1 := by
      have e := congrArg norm rt.pow_eq_one
      rw [norm_one,norm_pow] at e
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh.ne').mp e
    change ‖((word c).map (Int.castRingHom ℂ)).eval z‖≤_
    rw [eval_word]
    calc _ ≤ ∑i : Fin n,‖(c i:ℂ)*z^i.val‖ := norm_sum_le ..
         _ = _ := by simp [L,norm_pow,zn,Complex.norm_intCast]
  have val := congrArg norm factor
  rw [norm_prod] at val
  have b := Finset.prod_le_prod₀ (fun z _ => norm_nonneg (Q.eval z)) each
  rw [prod_const,prim.card_primitiveRoots,←val,Complex.norm_intCast] at b
  have realEq : |((normRel h c:ℤ):ℝ)|=((normRel h c).natAbs:ℝ) := by simp
  rw [realEq] at b
  exact_mod_cast b

private lemma divides_norm {h n p : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    (c : Fin n→ℤ) (vanish : ∑i : Fin n,(c i:ZMod p)*g^i.val=0) : p∣(normRel h c).natAbs := by
  have pos := Nat.totient_pos.mpr hh
  have nzdeg : (cyclotomic h ℤ).natDegree≠0 := by rw [natDegree_cyclotomic]; omega
  obtain ⟨a,b,_,_,id⟩ := exists_mul_add_mul_eq_C_resultant (cyclotomic h ℤ) (word c) le_rfl le_rfl (Or.inl nzdeg)
  let E := eval₂RingHom (Int.castRingHom (ZMod p)) g
  have cg : E (cyclotomic h ℤ)=0 := by change eval₂ _ _ _=_; rw [←eval_map,map_cyclotomic]; exact hg.isRoot_cyclotomic hh
  have wg : E (word c)=0 := by change eval₂ _ _ _=_; rw [←eval_map,eval_word,vanish]
  have ev := congrArg E id
  change E (_*_+_*_)=_ at ev
  simp only [map_add,map_mul,cg,wg,zero_mul,add_zero] at ev
  change 0=eval₂ _ _ _ at ev
  rw [eval₂_C] at ev
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd (normRel h c) p).mp ev.symm
  simpa using Int.natAbs_dvd_natAbs.mpr dv

/-- A short integral relation at an element of exact order h forces the
prime p to be at most the Euler-totient power of its coefficient ℓ¹ norm. -/
theorem relation_bound {h n p : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    (hn : n≤h.totient) (c : Fin n→ℤ) (nz : ∃i,c i≠0)
    (vanish : ∑i : Fin n,(c i:ZMod p)*g^i.val=0) : p≤(∑i : Fin n,(c i).natAbs)^h.totient := by
  have cw : word c≠0 := by
    obtain ⟨i,non⟩ := nz
    intro eq
    exact non (by rw [←word_coeff c i,eq,coeff_zero])
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (normRel_ne hh hn c cw)) (divides_norm hh hg c vanish)).trans (norm_bound hh c)

/-- Integer coefficients bounded by K vanish separately as soon as the
characteristic exceeds (nK)^φ(h). -/
theorem bounded_independent {h n p K : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (hn : n≤h.totient) (large : (n*K)^h.totient<p)
    (c : Fin n→ℤ) (bound : ∀i,(c i).natAbs≤K)
    (vanish : ∑i : Fin n,(c i:ZMod p)*g^i.val=0) : ∀i,c i=0 := by
  by_contra! nz
  have few : (∑i : Fin n,(c i).natAbs)≤n*K := by
    simpa using (sum_le_sum (s:=univ) fun i _ => bound i)
  exact large.not_ge ((relation_bound hh hg hn c nz vanish).trans (Nat.pow_le_pow_left few _))

def powers {p : ℕ} (g : ZMod p) (n : ℕ) : Finset (ZMod p) := (range n).image (g^·)

theorem powers_card {p h n : ℕ} {g : ZMod p} (hg : IsPrimitiveRoot g h) (hn : n≤h.totient) :
    (powers g n).card=n := by
  rw [powers,card_image_of_injOn,card_range]
  exact hg.injOn_pow.mono (by exact_mod_cast range_mono (hn.trans (Nat.totient_le h)))

/-- The first n powers of g have distinct subset sums. -/
theorem powers_dissociated {p h n : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (hn : n≤h.totient) (large : n^h.totient<p) :
    AddDissociated (↑(powers g n) : Set (ZMod p)) := by
  classical
  intro S hs T ht eq
  let v := fun i : Fin n => g^i.val
  let tag (U : Finset (ZMod p)) := fun i : Fin n => if v i∈U then (1:ℤ) else 0
  have inj : Function.Injective v := fun i j e => Fin.ext (hg.pow_inj
    (i.isLt.trans_le (hn.trans (Nat.totient_le _))) (j.isLt.trans_le (hn.trans (Nat.totient_le _))) e)
  have repr (U : Finset (ZMod p)) (sub : (U : Set (ZMod p))⊆powers g n) :
      ∑i : Fin n,(tag U i:ZMod p)*v i=∑t∈U,t := by
    let L := univ.filter fun i : Fin n => v i∈U
    have image_eq : L.image v=U := by
      ext x
      constructor
      · intro z
        obtain ⟨i,hi,rfl⟩ := mem_image.mp z
        exact (mem_filter.mp hi).2
      · intro z
        obtain ⟨i,hi,e⟩ := mem_image.mp (sub z)
        refine mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
        change g^i∈U
        rwa [e]
    calc _ = ∑i∈L,v i := by
           dsimp only [tag,L]
           simp [ite_mul,Int.cast_ite,sum_filter]
         _ = ∑z∈L.image v,z := (sum_image (f:=id) inj.injOn).symm
         _ = _ := by rw [image_eq]
  let c := fun i => tag S i-tag T i
  have bound (i : Fin n) : (c i).natAbs≤1 := by
    by_cases a : v i∈S <;> by_cases b : v i∈T <;> simp [c,tag,a,b]
  have van : ∑i : Fin n,(c i:ZMod p)*g^i.val=0 := by
    change ∑i : Fin n,((tag S i-tag T i:ℤ):ZMod p)*v i=0
    simp_rw [Int.cast_sub,sub_mul]
    rw [sum_sub_distrib,repr S hs,repr T ht]
    exact sub_eq_zero.mpr eq
  have zero := bounded_independent hh hg hn (K:=1) (by simpa using large) c bound van
  ext x
  by_cases pos : x∈powers g n
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pos
    have found := zero ⟨i,mem_range.mp hi⟩
    change (if g^i∈S then (1:ℤ) else 0)-(if g^i∈T then 1 else 0)=0 at found
    by_cases s : g^i∈S <;> by_cases t : g^i∈T <;> simp_all
  · exact ⟨fun y => (pos (hs y)).elim,fun y => (pos (ht y)).elim⟩

theorem prime_powers {p h : ℕ} [Fact p.Prime] (hh : h.Prime) {g : ZMod p}
    (hg : orderOf g=h) (large : (h-1)^(h-1)<p) :
    AddDissociated (↑(powers g (h-1)) : Set (ZMod p)) := by
  have prim : IsPrimitiveRoot g h := hg ▸ IsPrimitiveRoot.orderOf g
  exact powers_dissociated hh.pos prim (by rw [Nat.totient_prime hh]) (by simpa only [Nat.totient_prime hh] using large)

/-- Every congruence of sufficiently small coefficient ℓ¹ norm, even
among the *entire* orbit, holds for every complex primitive root of the
same order. There is no degree restriction on its test polynomial. -/
theorem lift_relation {h n p : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    (c : Fin n→ℤ) (large : (∑i : Fin n,(c i).natAbs)^h.totient<p)
    (vanish : ∑i : Fin n,(c i:ZMod p)*g^i.val=0) {z : ℂ} (hz : IsPrimitiveRoot z h) :
    ∑i : Fin n,(c i:ℂ)*z^i.val=0 := by
  have divides : cyclotomic h ℚ∣(word c).map (Int.castRingHom ℚ) := by
    by_contra bad
    have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (normRel_ne_of_not_dvd hh c bad)) (divides_norm hh hg c vanish)
    exact large.not_ge (lower.trans (norm_bound hh c))
  have mapdiv := Polynomial.map_dvd (Rat.castHom ℂ) divides
  rw [map_cyclotomic,Polynomial.map_map] at mapdiv
  have rt := (hz.isRoot_cyclotomic hh).dvd mapdiv
  rw [←eval_word]
  exact rt

private def spike {n : ℕ} (x : Fin n) (i : Fin n) : ℤ := if i=x then 1 else 0

private theorem eval_spike {n : ℕ} {R : Type*} [CommRing R] (g : R) (x : Fin n) :
    ∑i : Fin n,(spike x i:R)*g^i.val=g^x.val := by simp [spike,ite_mul]

/-- The full h-th root orbit is free of nonconstant midpoint triples
once p>4^φ(h), including at composite orders. -/
theorem orbit_three_free {h p : ℕ} [Fact p.Prime] (hh : 0<h) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    (large : 4^h.totient<p) : ThreeAPFree (↑(powers g h) : Set (ZMod p)) := by
  intro a ha b hb c hc eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  let I : Fin h := ⟨i,mem_range.mp hi⟩
  let J : Fin h := ⟨j,mem_range.mp hj⟩
  let K : Fin h := ⟨k,mem_range.mp hk⟩
  let w := fun l : Fin h => spike I l+spike K l-spike J l-spike J l
  have evaluate {R : Type} [CommRing R] (x : R) :
      ∑l : Fin h,(w l:R)*x^l.val=x^i+x^k-x^j-x^j := by
    dsimp only [w]
    simp only [Int.cast_sub,Int.cast_add,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,eval_spike,I,J,K]
  have sn (t : Fin h) : ∑l : Fin h,(spike t l).natAbs=1 := by simp [spike,apply_ite Int.natAbs]
  have bound : (∑l : Fin h,(w l).natAbs)≤4 := calc
    _ ≤ ∑l : Fin h,((spike I l).natAbs+(spike K l).natAbs+(spike J l).natAbs+(spike J l).natAbs) := by
      apply sum_le_sum
      intro l _
      dsimp only [w]
      simp only [spike]
      split_ifs <;> decide
    _ = _ := by simp only [sum_add_distrib,sn]
  let z := Complex.exp (2*Real.pi*Complex.I/h)
  have hz : IsPrimitiveRoot z h := Complex.isPrimitiveRoot_exp _ hh.ne'
  have rt := lift_relation hh hg w ((Nat.pow_le_pow_left bound _).trans_lt large)
    (by rw [evaluate g]; linear_combination eq) hz
  rw [evaluate z] at rt
  have normz : ‖z‖=1 := by
    have e := congrArg norm hz.pow_eq_one
    rw [norm_one,norm_pow] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh.ne').mp e
  have sphere (l : ℕ) : z^l∈Metric.sphere (0:ℂ) 1 := by simp [normz,norm_pow]
  have xy := threeAPFree_sphere (0:ℂ) 1 (sphere i) (sphere j) (sphere k) (by linear_combination rt)
  exact congrArg (g^·) (hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) xy)

end Erdos142OrbitIndependence
