import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Common isotropic subspaces and affine fibers of simultaneous quadratic equations. -/

namespace Erdos142QuadraticAtoms

open Finset Module MvPolynomial

section Field

variable {q r : ℕ} [Fact q.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

/-- A bilinear form on the diagonal, written as a polynomial in basis coordinates. -/
noncomputable def diagPoly {d : ℕ} (b : Basis (Fin d) (ZMod q) V)
    (B : LinearMap.BilinForm (ZMod q) V) : MvPolynomial (Fin d) (ZMod q) :=
  ∑ i, ∑ j, C (B (b j) (b i)) * X i * X j

theorem diagPoly_degree {d : ℕ} (b : Basis (Fin d) (ZMod q) V)
    (B : LinearMap.BilinForm (ZMod q) V) : (diagPoly b B).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by
    have h := totalDegree_mul (C (B (b j) (b i))) (X i)
    simp only [totalDegree_C, totalDegree_X, zero_add] at h
    rw [totalDegree_X]
    omega)

theorem eval_diagPoly {d : ℕ} (b : Basis (Fin d) (ZMod q) V) (B : LinearMap.BilinForm (ZMod q) V)
    (x : Fin d → (ZMod q)) : eval x (diagPoly b B) = B (∑ i, x i • b i) (∑ i, x i • b i) := by
  classical
  simp [diagPoly, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [FiniteDimensional (ZMod q) V]

/-- A common nonzero zero for fewer than half the dimension in homogeneous quadratics. -/
theorem exists_common_zero (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (hd : 2 * r < finrank (ZMod q) V) : ∃ x : V, x ≠ 0 ∧ ∀ i, B i x x = 0 := by
  classical
  let b := Module.finBasis (ZMod q) V
  let p := fun i => diagPoly b (B i)
  have hdeg : (∑ i, (p i).totalDegree) < Fintype.card (Fin (finrank (ZMod q) V)) := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin r)))
      (fun i _ => diagPoly_degree b (B i))
    simpa [p, Nat.mul_comm] using lt_of_le_of_lt h (by simpa [Nat.mul_comm] using hd :
      (∑ _i : Fin r, 2) < Fintype.card (Fin (finrank (ZMod q) V)))
  have hc := char_dvd_card_solutions_of_fintype_sum_lt q hdeg
  by_contra! hn
  let W := {x : Fin (finrank (ZMod q) V) → (ZMod q) // ∀ i, eval x (p i) = 0}
  have ident (x : W) : x.val = 0 := by
    let z := ∑ i, x.val i • b i
    have hz : ∀ i, B i z z = 0 := fun i => (eval_diagPoly b (B i) x.val).symm.trans (x.property i)
    have hzero : z = 0 := by
      by_contra he
      obtain ⟨i,hi⟩ := hn z he
      exact hi (hz i)
    funext i
    have hz' := congrArg (fun w => b.repr w i) hzero
    simpa [z, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using hz'
  have : Subsingleton W := ⟨fun x y => Subtype.ext ((ident x).trans (ident y).symm)⟩
  have finish {X : Type} (t : Fintype X) (hdv : q ∣ @Fintype.card X t) [Subsingleton X] (e : X) : False := by
    rw [@Fintype.card_unique X (uniqueOfSubsingleton e) t] at hdv
    exact (Fact.out : q.Prime).not_dvd_one hdv
  exact finish _ hc (show W from ⟨0,fun i => by simp [p,diagPoly]⟩)

/-- All homogeneous parts vanish throughout the subspace. -/
def Isotropic (B : Fin r → LinearMap.BilinForm (ZMod q) V) (W : Submodule (ZMod q) V) : Prop :=
  ∀ i, ∀ x ∈ W, B i x x = 0

private theorem maximal_isotropic (B : Fin r → LinearMap.BilinForm (ZMod q) V) :
    ∃ W : Submodule (ZMod q) V, Isotropic B W ∧ ∀ U : Submodule (ZMod q) V,
      Isotropic B U → finrank (ZMod q) U ≤ finrank (ZMod q) W := by
  classical
  let dims := (range (finrank (ZMod q) V + 1)).filter
    (fun n => ∃ U : Submodule (ZMod q) V, Isotropic B U ∧ finrank (ZMod q) U = n)
  have hz : 0 ∈ dims := by
    refine mem_filter.mpr ⟨by simp, ⊥, ?_, by simp⟩
    intro i x hx
    have h : x = 0 := by simpa using hx
    simp [h]
  obtain ⟨n, hn, hmax⟩ := dims.exists_max_image id ⟨0,hz⟩
  obtain ⟨W,hW,rfl⟩ := (mem_filter.mp hn).2
  refine ⟨W,hW,?_⟩
  intro U hU
  exact hmax _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le U.finrank_le), U,hU,rfl⟩)

/-- Every family of r quadratics in dimension D admits a common isotropic subspace W
with D ≤ (r+1)dim W+2r, in arbitrary characteristic. -/
theorem exists_isotropic (B : Fin r → LinearMap.BilinForm (ZMod q) V) :
    ∃ W : Submodule (ZMod q) V, Isotropic B W ∧
      finrank (ZMod q) V ≤ (r+1) * finrank (ZMod q) W + 2*r := by
  classical
  obtain ⟨W,hw,hmax⟩ := maximal_isotropic B
  refine ⟨W,hw,?_⟩
  obtain ⟨C,hc⟩ := Submodule.exists_isCompl W
  let constraints : C →ₗ[ZMod q] (Fin r → Module.Dual (ZMod q) W) :=
    LinearMap.pi fun i => (((B i) + (B i).flip).domRestrict₂ W).comp C.subtype
  let T := LinearMap.ker constraints
  have hdim : finrank (ZMod q) V = finrank (ZMod q) W + finrank (ZMod q) C :=
    (Submodule.finrank_add_eq_of_isCompl hc).symm
  have hrank := constraints.finrank_range_add_finrank_ker
  have hupper := constraints.range.finrank_le
  have hcod : finrank (ZMod q) (Fin r → Module.Dual (ZMod q) W) = r * finrank (ZMod q) W := by
    simp [Module.finrank_pi_fintype, Subspace.dual_finrank_eq]
  rw [hcod] at hupper
  by_contra! hfail
  have hT : 2*r < finrank (ZMod q) T := by
    dsimp [T]
    rw [Nat.add_mul, one_mul] at hfail
    omega
  obtain ⟨e,he,heB⟩ := exists_common_zero (fun i => ((B i).restrict C).restrict T) hT
  let x : V := e.val.val
  have hx : x ∉ W := by
    intro h
    have hzero : x = 0 := Submodule.disjoint_def.mp hc.disjoint x h e.val.property
    exact he (Subtype.ext (Subtype.ext hzero))
  have hxx (i : Fin r) : B i x x = 0 := heB i
  have horth (i : Fin r) (w : V) (hs : w ∈ W) : B i x w + B i w x = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp e.property) i
    exact congrArg (fun f : Module.Dual (ZMod q) W => f ⟨w,hs⟩) h
  let P := W ⊔ Submodule.span (ZMod q) {x}
  have hP : Isotropic B P := by
    intro i z hz
    obtain ⟨w,hw',y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have ha := horth i w hw'
    simp [map_add, map_smul, hw i w hw', hxx]
    linear_combination t * ha
  have hlt : W < P := lt_of_le_of_ne le_sup_left (by
    intro heq
    apply hx
    rw [heq]
    exact (le_sup_right : Submodule.span (ZMod q) {x} ≤ P) (Submodule.mem_span_singleton_self x))
  exact (not_lt_of_ge (hmax P hP)) (Submodule.finrank_lt_finrank_of_lt hlt)

/-- Linear equations defining the fiber of the inhomogeneous quadratics on `x+W`. -/
noncomputable def fiberMap (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (W : Submodule (ZMod q) V) (x : V) :
    W →ₗ[ZMod q] (Fin r → ZMod q) :=
  LinearMap.pi fun i => (B i x + (B i).flip x + L i).comp W.subtype

noncomputable def fiberDir (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (W : Submodule (ZMod q) V) (x : V) :
    Submodule (ZMod q) V := ((fiberMap B L W x).ker).map W.subtype

theorem fiberDir_large (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (W : Submodule (ZMod q) V) (x : V) :
    finrank (ZMod q) W ≤ finrank (ZMod q) (fiberDir B L W x) + r := by
  let f := fiberMap B L W x
  have h := f.finrank_range_add_finrank_ker
  have hr : finrank (ZMod q) f.range ≤ r := by simpa [Module.finrank_pi] using f.range.finrank_le
  have he := (f.ker.equivMapOfInjective W.subtype W.injective_subtype).finrank_eq
  change finrank (ZMod q) W ≤ finrank (ZMod q) (f.ker.map W.subtype) + r
  omega

/-- An atom in ordinary coordinates, including arbitrary linear and constant terms. -/
def InAtom (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q) (x : V) : Prop :=
  ∀ i, B i x x + L i x = c i

omit [FiniteDimensional (ZMod q) V] in
/-- Intersecting an isotropic coset with the quadratic level set is exactly an affine flat. -/
theorem slice_iff (B : Fin r → LinearMap.BilinForm (ZMod q) V)
    (L : Fin r → V →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q) (W : Submodule (ZMod q) V)
    (hW : Isotropic B W) {x y : V} (hx : InAtom B L c x) :
    (W.mkQ y = W.mkQ x ∧ InAtom B L c y) ↔ y - x ∈ fiberDir B L W x := by
  have hquot : W.mkQ y = W.mkQ x ↔ y-x ∈ W := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  rw [hquot]
  constructor
  · rintro ⟨hd, hy⟩
    refine ⟨⟨y-x,hd⟩, LinearMap.mem_ker.mpr (funext fun i => ?_), rfl⟩
    change B i x (y-x) + B i (y-x) x + L i (y-x) = 0
    have het := hW i (y-x) hd
    simp [map_sub] at het ⊢
    linear_combination hy i - hx i - het
  · rintro ⟨w,hw,hw'⟩
    have heq : y = x+w.val := by
      change w.val = y - x at hw'
      rw [hw']
      abel
    subst y
    refine ⟨by simp, ?_⟩
    intro i
    have hlin := congrFun (LinearMap.mem_ker.mp hw) i
    change B i x w.val + B i w.val x + L i w.val = 0 at hlin
    simp [map_add, hW i w.val w.property]
    linear_combination hx i + hlin

end Field

section Digits

variable {q D : ℕ} [Fact q.Prime]

/-- Pigeonhole in the quotient by U produces a short integer direction reducing into U. -/
theorem short_vector (U : Submodule (ZMod q) (Fin D → ZMod q)) (H : ℕ)
    (hsize : q^(D-finrank (ZMod q) U) < (H+1)^D) (_hH : H<q) :
    ∃ v : Fin D → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (H:ℤ)) ∧ (fun i => (v i : ZMod q)) ∈ U := by
  classical
  let emb (x : Fin D → Fin (H+1)) : Fin D → ZMod q := fun i => ((x i).val : ZMod q)
  let f := fun x => U.mkQ (emb x)
  let : Fintype ((Fin D → ZMod q) ⧸ U) := Fintype.ofFinite _
  have hdim := U.finrank_quotient_add_finrank
  have hd : finrank (ZMod q) (Fin D → ZMod q) = D := by simp
  have hc : Fintype.card ((Fin D → ZMod q) ⧸ U) = q^(D-finrank (ZMod q) U) := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]
    congr 1
    omega
  obtain ⟨x,y,hxy,eqxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [hc] using hsize)
  let v := fun i => ((x i).val:ℤ)-(y i).val
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv
    apply hxy
    ext i
    have h := congrFun hv i
    dsimp [v] at h
    omega
  · intro i
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp [v]
    rw [abs_le]
    omega
  · have he : emb x - emb y ∈ U := by
      rw [← Submodule.ker_mkQ U, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr eqxy
    convert he using 1
    ext i
    simp [emb,v]

/-- The quadratic atom in the full digit cube. -/
noncomputable def atom {r : ℕ}
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q) :
    Finset (Fin D → ZMod q) := by
  classical
  exact univ.filter (InAtom B L c)

/-- Transfer any uniform integer-line counting inequality to every simultaneous quadratic atom.
The powers condition is a short-vector pigeonhole bound and does not involve the atom density. -/
theorem count_atom_of_lines {r t H a b : ℕ}
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (P : (Fin D → ZMod q) → Prop) [DecidablePred P]
    (hd : (r+1)*(t+r)+2*r ≤ D) (hs : q^(D-t) < (H+1)^D) (hH : H<q)
    (line : ∀ (S : Finset (Fin D → ZMod q)) (v : Fin D → ℤ), v ≠ 0 →
      (∀ i, |v i| ≤ (H:ℤ)) →
      (∀ y ∈ S, ∀ z : ZMod q, y + z • (fun i => (v i : ZMod q)) ∈ S) →
      a * (S.filter P).card ≤ b * S.card) :
    a * ((atom B L c).filter P).card ≤ b * (atom B L c).card := by
  classical
  obtain ⟨W,hW,hWdim⟩ := exists_isotropic B
  let : Fintype ((Fin D → ZMod q) ⧸ W) := Fintype.ofFinite _
  let X := atom B L c
  let S (z : (Fin D → ZMod q) ⧸ W) := X.filter (fun y => W.mkQ y = z)
  have hcnt (z) : a * ((S z).filter P).card ≤ b * (S z).card := by
    by_cases h : (S z).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hxa,hxz⟩ := Finset.mem_filter.mp hx
      have hax : InAtom B L c x := (Finset.mem_filter.mp hxa).2
      let U := fiberDir B L W x
      have hdim := fiberDir_large B L W x
      have hWle : (r+1)*(t+r) ≤ (r+1)*finrank (ZMod q) W := by
        simp only [Module.finrank_pi,Fintype.card_fin] at hWdim
        omega
      have htu : t ≤ finrank (ZMod q) U := by
        have HH := Nat.le_of_mul_le_mul_left hWle (by omega : 0 < r+1)
        dsimp [U]
        omega
      have hsize : q^(D-finrank (ZMod q) U) < (H+1)^D :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : q.Prime).pos (by omega)) hs
      obtain ⟨v,hv,hvb,hvu⟩ := short_vector U H hsize hH
      apply line _ v hv hvb
      intro y hy s
      have hy' : W.mkQ y = W.mkQ x ∧ InAtom B L c y :=
        ⟨(mem_filter.mp hy).2.trans hxz.symm,(mem_filter.mp (mem_filter.mp hy).1).2⟩
      have hdif := (slice_iff B L c W hW hax).mp hy'
      have hadd : (y + s • (fun i => (v i : ZMod q))) - x ∈ U := by
        rw [add_sub_right_comm]
        exact U.add_mem hdif (U.smul_mem s hvu)
      obtain ⟨hmod,hatom⟩ := (slice_iff B L c W hW hax).mpr hadd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hatom⟩,hmod.trans hxz⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hleft : (∑ z, ((S z).filter P).card) = (X.filter P).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := X.filter P) (t := univ) (f := W.mkQ) (by simp)]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    ext x
    simp only [S,Finset.mem_filter]
    tauto
  have hright : (∑ z, (S z).card) = X.card :=
    (Finset.card_eq_sum_card_fiberwise (s := X) (t := univ) (f := W.mkQ) (by simp)).symm
  have hsum := Finset.sum_le_sum (s := univ) (fun z _ => hcnt z)
  simpa only [← Finset.mul_sum, hleft, hright] using hsum

/-- A simple sufficient alphabet threshold. The lost fraction of each line is at most `1/K`. -/
theorem choose_height {t E M K : ℕ} (hD : 0 < D) (hM : 0 < M) (hK : 0 < K)
    (ht : t ≤ D) (hE : D ≤ E*t) (hq : (2*D*M*K)^E ≤ q) :
    ∃ H : ℕ, H < q ∧ q^(D-t) < (H+1)^D ∧ 2*D*M*K*H ≤ q := by
  let stride := 2*D*M*K
  have hs : 1 < stride := by
    have hh : 0 < D*M*K := by positivity
    dsimp [stride]
    nlinarith only [hh]
  let H := q / stride
  refine ⟨H,Nat.div_lt_self (Fact.out : q.Prime).pos hs,?_,Nat.mul_div_le q stride⟩
  have hpow : stride^D ≤ q^t := calc
    stride^D ≤ stride^(E*t) := Nat.pow_le_pow_right (by omega) hE
    _ = (stride^E)^t := pow_mul _ _ _
    _ ≤ q^t := Nat.pow_le_pow_left hq t
  have hlt := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ q (by omega : 0<stride)) hD.ne'
  rw [mul_pow] at hlt
  apply Nat.lt_of_mul_lt_mul_right (a := q^t)
  rw [pow_sub_mul_pow _ ht]
  calc
    q^D < stride^D * (H+1)^D := hlt
    _ ≤ q^t * (H+1)^D := Nat.mul_le_mul_right _ hpow
    _ = (H+1)^D * q^t := Nat.mul_comm _ _

/-- Dimension at least `4(r+1)²` allows the threshold exponent `3(r+1)` uniformly. -/
theorem choose_dimension (r D : ℕ) (hD : 4*(r+1)^2 ≤ D) :
    ∃ t : ℕ, (r+1)*(t+r)+2*r ≤ D ∧ t ≤ D ∧ D ≤ (3*(r+1))*t := by
  let t := D / (2*(r+1))
  have hpos : 0 < 2*(r+1) := by omega
  have ht : 2*(r+1) ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (by nlinarith only [hD])
  have hl : (2*(r+1))*t ≤ D := Nat.mul_div_le D _
  have hu : D < (2*(r+1))*(t+1) := Nat.lt_mul_div_succ D hpos
  refine ⟨t,?_,Nat.div_le_self _ _,?_⟩
  · nlinarith only [hl,Nat.mul_le_mul_left (r+1) ht]
  · nlinarith only [hu,Nat.mul_le_mul_left (r+1) ht]

end Digits

end Erdos142QuadraticAtoms
