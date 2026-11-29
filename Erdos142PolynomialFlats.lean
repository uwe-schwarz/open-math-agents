import Erdos142QuadraticAtoms
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Simultaneous isotropic subspaces of bounded-order tensors over prime fields. -/

noncomputable section
namespace Erdos142PolynomialFlats
open Finset Module MvPolynomial

variable {q s n : ℕ} [Fact q.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

abbrev Tensor (q s : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod q) V] :=
  MultilinearMap (RingHom.id (ZMod q)) (fun _ : Fin s => V) (ZMod q)

private def coordinate : Option (Fin n) → MvPolynomial (Fin n) (ZMod q)
  | none => 1
  | some j => X j

/-- Polynomial in x obtained by putting an affine-linear expression into each multilinear slot. -/
def tensorPoly (T : Tensor q s V) (a : Fin s → V) (b : Fin s → Fin n → V) :
    MvPolynomial (Fin n) (ZMod q) :=
  ∑ f : Fin s → Option (Fin n), C (T (fun i => (f i).elim (a i) (b i))) * ∏ i, coordinate (f i)

theorem tensorPoly_degree (T : Tensor q s V) (a : Fin s → V) (b : Fin s → Fin n → V) :
    (tensorPoly T a b).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro f _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd ..).trans
  have atMost (i : Fin s) : (coordinate (q:=q) (f i)).totalDegree ≤ 1 := by
    cases f i <;> simp [coordinate]
  simpa using sum_le_sum (s := univ) (fun i _ => atMost i)

theorem tensorPoly_eval (T : Tensor q s V) (a : Fin s → V) (b : Fin s → Fin n → V)
    (x : Fin n → ZMod q) : eval x (tensorPoly T a b) = T (fun i => a i + ∑ j, x j • b i j) := by
  let v (i : Fin s) (j : Option (Fin n)) := eval x (coordinate j) • j.elim (a i) (b i)
  have expansion (i : Fin s) : a i + ∑ j, x j • b i j = ∑ j : Option (Fin n), v i j := by
    simp [v, Fintype.sum_option, coordinate]
  simp only [expansion, MultilinearMap.map_sum, tensorPoly, map_sum, map_mul, map_prod, eval_C]
  apply sum_congr rfl
  intro f _
  dsimp [v]
  rw [T.map_smul_univ]
  simp [mul_comm]

private theorem nonzero_solution {I : Type*} [Fintype I] (P : I → MvPolynomial (Fin n) (ZMod q))
    (deg : (∑ i, (P i).totalDegree) < n) (zero : ∀ i, eval 0 (P i) = 0) :
    ∃ x : Fin n → ZMod q, x ≠ 0 ∧ ∀ i, eval x (P i) = 0 := by
  classical
  have dv := char_dvd_card_solutions_of_fintype_sum_lt q (by simpa using deg :
    (∑ i, (P i).totalDegree) < Fintype.card (Fin n))
  let S := {x : Fin n → ZMod q // ∀ i, eval x (P i) = 0}
  by_contra! h
  have eq (x : S) : x.val = 0 := by
    by_contra ne
    obtain ⟨i, hi⟩ := h x.val ne
    exact hi (x.property i)
  let : Unique S := { default := ⟨0, zero⟩, uniq := fun x => Subtype.ext (eq x) }
  have hx {X : Type} [Unique X] (t : Fintype X) (h : q ∣ @Fintype.card X t) : False := by
    rw [@Fintype.card_unique X inferInstance t] at h
    exact (Fact.out : q.Prime).not_dvd_one h
  exact hx (X:=S) _ dv

/-- A multilinear form vanishes on the span once it vanishes on all basis tuples. -/
private theorem on_span {I : Type*} [Fintype I] (e : I → V) (T : Tensor q s V)
    (basis_zero : ∀ f : Fin s → I, T (fun i => e (f i)) = 0)
    (y : Fin s → V) (hy : ∀ i, y i ∈ Submodule.span (ZMod q) (Set.range e)) : T y = 0 := by
  classical
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp (hy i)
  have hy' : y = fun i => ∑ j, c i j • e j := funext fun i => (hc i).symm
  rw [hy', T.map_sum]
  apply sum_eq_zero
  intro f _
  rw [T.map_smul_univ, basis_zero f, smul_zero]

variable [FiniteDimensional (ZMod q) V]

private theorem extend_basis {r m : ℕ} (T : Fin r → Tensor q s V) (e : Fin m → V)
    (he : LinearIndependent (ZMod q) e)
    (hz : ∀ i, ∀ f : Fin s → Fin m, T i (fun j => e (f j)) = 0)
    (hd : m + r * (m+1)^s * s < finrank (ZMod q) V) :
    ∃ e' : Fin (m+1) → V, LinearIndependent (ZMod q) e' ∧
      ∀ i, ∀ f : Fin s → Fin (m+1), T i (fun j => e' (f j)) = 0 := by
  classical
  let W := Submodule.span (ZMod q) (Set.range e)
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let n := finrank (ZMod q) U
  let b := Module.finBasis (ZMod q) U
  have dim : r * (m+1)^s * s < n := by
    have hw : finrank (ZMod q) W = m := by simpa [W] using finrank_span_eq_card he
    have hd' := Submodule.finrank_add_eq_of_isCompl hU
    dsimp [n]
    omega
  let a (f : Fin s → Fin (m+1)) (j : Fin s) : V := Fin.cons (α := fun _ => V) 0 e (f j)
  let l (f : Fin s → Fin (m+1)) (j : Fin s) (t : Fin n) : V :=
    if f j = 0 then (b t).val else 0
  let P (i : Fin r × (Fin s → Fin (m+1))) := tensorPoly (T i.1) (a i.2) (l i.2)
  have degree : (∑ i, (P i).totalDegree) < n := by
    apply lt_of_le_of_lt _ dim
    have hsum := sum_le_sum (s := univ) (fun (i : Fin r × (Fin s → Fin (m+1))) _ => tensorPoly_degree (T i.1) (a i.2) (l i.2))
    simpa [P] using hsum
  have zero (i) : eval 0 (P i) = 0 := by
    rw [show P i = _ from rfl, tensorPoly_eval]
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero]
    apply on_span e (T i.1) (hz i.1)
    intro j
    dsimp [a]
    generalize i.2 j = t
    induction t using Fin.cases with
    | zero => simp
    | succ y => simpa using (Submodule.subset_span (R:=ZMod q) (Set.mem_range_self y) : e y ∈ W)
  obtain ⟨x,nz,hx⟩ := nonzero_solution P degree zero
  let v : U := ∑ j, x j • b j
  have nv : v ≠ 0 := by
    intro eq
    apply nz
    funext j
    have h := congrArg (fun w => b.repr w j) eq
    simpa [v, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using h
  have out : (v:V) ∉ W := by
    intro h
    exact nv (Subtype.ext (Submodule.disjoint_def.mp hU.disjoint v h v.property))
  refine ⟨Fin.cons v.val e, he.finCons out, ?_⟩
  intro i f
  have h := hx (i,f)
  change eval x (tensorPoly (T i) (a f) (l f)) = 0 at h
  rw [tensorPoly_eval] at h
  convert h using 2
  funext j
  dsimp [a,l]
  generalize f j = t
  induction t using Fin.cases with
  | zero => simp [v]
  | succ y => simp

/-- Each tensor vanishes on all tuples from the same m-dimensional subspace. -/
theorem exists_isotropic {r m : ℕ} (hs : 0 < s) (T : Fin r → Tensor q s V)
    (hd : m + r * (m+1)^s * s ≤ finrank (ZMod q) V) :
    ∃ W : Submodule (ZMod q) V, finrank (ZMod q) W = m ∧
      ∀ i, ∀ y : Fin s → V, (∀ j, y j ∈ W) → T i y = 0 := by
  classical
  have build (u : ℕ) (hu : u ≤ m) : ∃ e : Fin u → V, LinearIndependent (ZMod q) e ∧
      ∀ i, ∀ f : Fin s → Fin u, T i (fun j => e (f j)) = 0 := by
    induction u with
    | zero =>
      refine ⟨fun j => Fin.elim0 j, linearIndependent_empty_type, ?_⟩
      intro _ f
      exact Fin.elim0 (f ⟨0,hs⟩)
    | succ u ih =>
      obtain ⟨e,he,hz⟩ := ih (by omega)
      apply extend_basis T e he hz
      have hle := Nat.mul_le_mul_right s (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega : u+1 ≤ m+1) s))
      omega
  obtain ⟨e,he,hz⟩ := build m le_rfl
  exact ⟨Submodule.span (ZMod q) (Set.range e), by simpa using finrank_span_eq_card he,
    fun i => on_span e (T i) (hz i)⟩

/-- Homogenize by using a final scalar coordinate. Its value is one in the affine chart. -/
def value (T : Tensor q s (V × ZMod q)) (x : V) : ZMod q := T (fun _ => (x,1))

private def high (T : Tensor q s (V × ZMod q)) : Tensor q s V :=
  T.compLinearMap (fun _ => LinearMap.inl (ZMod q) V (ZMod q))

omit [FiniteDimensional (ZMod q) V] in
/-- On a coset of a subspace where the top tensor vanishes, lower the degree by one.
A proper subset of varying slots has a fixed slot at which one can curry the tensor. -/
private theorem lower_on_coset (T : Tensor q (s+1) (V × ZMod q))
    (W : Submodule (ZMod q) V) (x : V)
    (hz : ∀ y : Fin (s+1) → V, (∀ j, y j∈W) → high T y=0) :
    ∃ S : Tensor q s (W × ZMod q), ∀ w : W, value S w = value T (x+w.val) := by
  classical
  let e : (W × ZMod q) →ₗ[ZMod q] (V × ZMod q) :=
    (LinearMap.inl (ZMod q) V (ZMod q)).comp (W.subtype.comp (LinearMap.fst (ZMod q) W (ZMod q)))
  let c : (W × ZMod q) →ₗ[ZMod q] (V × ZMod q) :=
    (LinearMap.snd (ZMod q) W (ZMod q)).smulRight (x,1)
  have term (u : Finset (Fin (s+1))) : ∃ S : Tensor q s (W × ZMod q), ∀ w : W,
      value S w = T (u.piecewise (fun _ => (w.val,0)) (fun _ => (x,1))) := by
    by_cases whole : u=univ
    · subst u
      refine ⟨0, fun w => ?_⟩
      simpa [value,high] using (hz (fun _ => w.val) (fun _ => w.property)).symm
    · have missing : ∃ j, j∉u := by simpa [Finset.eq_univ_iff_forall] using whole
      obtain ⟨j,hj⟩ := missing
      let m (k : Fin s) := if j.succAbove k∈u then e else c
      refine ⟨(T.curryMid j (x,1)).compLinearMap m, fun w => ?_⟩
      change T (j.insertNth (x,1) (fun k => m k (w,1))) = _
      apply congrArg T
      rw [Fin.insertNth_eq_iff]
      constructor
      · simp [hj]
      · funext k
        by_cases hk : j.succAbove k∈u <;> simp [Fin.removeNth, m,hk,e,c]
  choose S hS using term
  refine ⟨∑ u, S u, fun w => ?_⟩
  have add : (fun _ : Fin (s+1) => (x+w.val,(1:ZMod q))) =
      (fun _ => (w.val,(0:ZMod q)))+(fun _ => (x,(1:ZMod q))) := by ext <;> simp [add_comm]
  simp only [value, add, T.map_add_univ, sum_apply]
  exact sum_congr rfl (fun u _ => hS u w)

/-- Dimension sufficient to partition all simultaneous levels into affine flats of dimension ≥ t. -/
def cutoff (r t : ℕ) : ℕ → ℕ
  | 0 => t
  | s+1 => let m := cutoff r t s; m + r*(m+1)^(s+1)*(s+1)

/-- A single partition of the whole vector space works for every level of the family. The flat
at x is x + dir x, and its direction is identical at every point of that flat. -/
theorem flat_partition {r t : ℕ} (s : ℕ) (T : Fin r → Tensor q s (V × ZMod q))
    (hd : cutoff r t s ≤ finrank (ZMod q) V) :
    ∃ dir : V → Submodule (ZMod q) V, ∀ x,
      t ≤ finrank (ZMod q) (dir x) ∧ ∀ y, y-x∈dir x →
        dir y=dir x ∧ ∀ i, value (T i) y=value (T i) x := by
  classical
  induction s generalizing V with
  | zero =>
    refine ⟨fun _ => ⊤, fun x => ⟨by simpa [cutoff] using hd, fun y _ => ⟨rfl, fun i => ?_⟩⟩⟩
    apply congrArg (T i)
    funext j
    exact Fin.elim0 j
  | succ s ih =>
    obtain ⟨W,hW,hz⟩ := exists_isotropic (m:=cutoff r t s) (Nat.succ_pos s) (fun i => high (T i)) hd
    let rep (u : V ⧸ W) := (W.mkQ_surjective u).choose
    have hrep u : W.mkQ (rep u) = u := (W.mkQ_surjective u).choose_spec
    let off (x : V) : W := ⟨x-rep (W.mkQ x), by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (x-rep (W.mkQ x)) = 0
      rw [map_sub, hrep, sub_self]⟩
    choose S hS using fun (u : V ⧸ W) i => lower_on_coset (T i) W (rep u) (hz i)
    choose d prop using fun (u : V ⧸ W) => ih (V:=W) (S u) hW.ge
    let dir (x : V) := (d (W.mkQ x) (off x)).map W.subtype
    refine ⟨dir, fun x => ⟨?_,?_⟩⟩
    · have he := ((d (W.mkQ x) (off x)).equivMapOfInjective W.subtype W.injective_subtype).finrank_eq
      exact he ▸ (prop (W.mkQ x) (off x)).1
    · intro y hy
      obtain ⟨v,hv,hxy⟩ := hy
      change v.val = y-x at hxy
      have eqQ : W.mkQ y = W.mkQ x := by
        rw [←sub_eq_zero, ←map_sub, ←LinearMap.mem_ker, Submodule.ker_mkQ, ←hxy]
        exact v.property
      have veq : v = off y - off x := by
        apply Subtype.ext
        change v.val = (y-rep (W.mkQ y)) - (x-rep (W.mkQ x))
        rw [eqQ,hxy]
        abel
      obtain ⟨deq, same⟩ := (prop (W.mkQ x) (off x)).2 (off y) (veq ▸ hv)
      constructor
      · dsimp only [dir]
        rw [eqQ,deq]
      · intro i
        have h := same i
        rw [hS,hS] at h
        simpa only [off, ←eqQ, add_sub_cancel] using h

end Erdos142PolynomialFlats
