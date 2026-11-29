import Erdos142FieldPaletteSize

/-! Projecting the field labels of an integer chart detects vertices with few
projective directions among the progressions starting there. -/
noncomputable section
namespace Erdos142General.FieldDirections
open Finset
open scoped Classical

variable {p d k : ℕ} [Fact p.Prime] [NeZero d]
variable {K V : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
variable [AddCommGroup V] [Fintype V] [Module (ZMod p) V]

/-- Every nonconstant source row has a nonzero field slope whose projective
class occurs among the representatives listed at the initial vertex. -/
def Covers (k : ℕ) (B : Finset (ZMod d)) (f : ZMod d → K)
    (dirs : ZMod d → Finset K) : Prop :=
  ∀ a s : ZMod d, s ≠ 0 → (∀ i<k, a+(i:ZMod d)*s∈B) →
    ∃ y v : K, ∃ e ∈ dirs a, ∃ c : ZMod p, c ≠ 0 ∧ v = c • e ∧
      ∀ i<k, f (a+(i:ZMod d)*s) = y+(i:K)*v

private def good (π : K →ₗ[ZMod p] V) (D : Finset K) : Finset K :=
  univ.filter fun u => ∀e∈D, π (u*e) ≠ 0

private theorem good_count (π : K →ₗ[ZMod p] V) (surj : Function.Surjective π)
    (D : Finset K) (nz : ∀e∈D,e ≠ 0) :
    (Fintype.card V - D.card)*Fintype.card (π.toAddMonoidHom.ker) ≤ (good π D).card := by
  classical
  let z := (univ.filter fun u : K => π u=0).card
  have kerSize : z = Fintype.card π.toAddMonoidHom.ker := by
    symm
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext u; rfl)
  have sizes : z*Fintype.card V=Fintype.card K := by
    rw [kerSize]
    simpa only [Nat.card_eq_fintype_card] using
      (AddSubgroup.card_ker_mul_card_of_surjective (f:=π.toAddMonoidHom) surj)
  let killed (e : K) := univ.filter fun u : K=>π (u*e)=0
  have each (e : K) (ne : e≠0) : (killed e).card=z := by
    calc
      _ = ∑u : K, if π (u*e)=0 then 1 else 0 := card_filter ..
      _ = ∑u : K, if π u=0 then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight₀ e ne) (fun u : K => if π u=0 then (1:ℕ) else 0)
      _ = _ := (card_filter ..).symm
  have cover : (good π D)ᶜ = D.biUnion killed := by
    ext u
    simp [good,killed]
  have bad : (good π D)ᶜ.card ≤ D.card*z := calc
    _ ≤ ∑e∈D,(killed e).card := cover ▸ card_biUnion_le
    _ = _ := by rw [sum_congr rfl (fun e he => each e (nz e he))]; simp
  have total := card_compl_add_card (good π D)
  rw [← kerSize]
  by_cases le : D.card≤Fintype.card V
  · have eql := congrArg (·*z) (Nat.sub_add_cancel le)
    rw [add_mul] at eql
    rw [mul_comm z] at sizes
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : Fintype.card V≤D.card)]

/-- The deficit in the number of directions is summed site by site. The
subtraction in ℕ gives weight zero to sites with at least |V| directions. -/
theorem local_budget (hk : 3≤k) (B : Finset (ZMod d)) (f : ZMod d→K)
    (dirs : ZMod d→Finset K) (nz : ∀x∈B,∀e∈dirs x,e≠0) (cover : Covers (p:=p) k B f dirs)
    (π : K →ₗ[ZMod p] V) (surj : Function.Surjective π) (C : Finset V)
    (cap : ∀ a v : V, (∀ i<k, a+i•v∈C) → v=0) :
    C.card*(∑x∈B,(Fintype.card V-(dirs x).card)) ≤ Fintype.card V^2*r k d := by
  classical
  let part (u : K) (b : V) := B.filter (fun x => u∈good π (dirs x) ∧ π (u*f x)+b∈C)
  have per (u : K) (b : V) : (part u b).card ≤ r k d := by
    have free : Folds.Free k (part u b) := by
      intro a s sites
      by_contra ne
      obtain ⟨y,v,e,he,c,hc,hv,row⟩ := cover a s ne (fun i hi => (mem_filter.mp (sites i hi)).1)
      have az : a∈part u b := by simpa using sites 0 (by omega)
      have nonzero := (mem_filter.mp (mem_filter.mp az).2.1).2 e he
      have van : π (u*v)=0 := cap (π (u*y)+b) (π (u*v)) (fun i hi => by
        have mem := (mem_filter.mp (sites i hi)).2.2
        rw [row i hi, mul_add, mul_left_comm, ← nsmul_eq_mul, map_add, map_nsmul] at mem
        convert mem using 1; abel)
      rw [hv, mul_smul_comm, map_smul] at van
      exact nonzero ((smul_eq_zero.mp van).resolve_left hc)
    have pos := NeZero.pos d
    have wid : d≤(k-1)*d := by simpa using Nat.mul_le_mul_right d (show 1≤k-1 by omega)
    exact Nat.le_of_mul_le_mul_left (Erdos142ExteriorPeriod.crop (by omega : 2≤k) pos _
      (ParityLift.boundedFree free (by omega : d-1<d)) wid) pos
  have translate (y : V) : (∑ b : V, if y+b∈C then 1 else 0)=C.card := by
    calc
      _ = ∑ b : V, if b∈C then 1 else 0 := Equiv.sum_comp (Equiv.addLeft y)
        (fun b : V=>if b∈C then (1:ℕ) else 0)
      _ = _ := by simp
  have point (x : ZMod d) (u : K) :
      (∑ b : V, if u∈good π (dirs x) ∧ π (u*f x)+b∈C then 1 else 0)=
        if u∈good π (dirs x) then C.card else 0 := by
    by_cases g : u∈good π (dirs x) <;> simp [g,translate]
  have total : (∑u : K, ∑b : V,(part u b).card)=(∑x∈B,(good π (dirs x)).card)*C.card := by
    simp only [part,card_filter]
    conv_lhs => arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    simp_rw [point]
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [←sum_filter]
    simp
  have upper : (∑u : K,∑b : V,(part u b).card)≤Fintype.card K*(Fintype.card V*r k d) :=
    (sum_le_sum (fun u _ => sum_le_sum (fun b _ => per u b))).trans_eq (by simp)
  have lower := sum_le_sum (fun x hx => good_count π surj (dirs x) (nz x hx))
  rw [←sum_mul] at lower
  have sizes : Fintype.card π.toAddMonoidHom.ker*Fintype.card V=Fintype.card K := by
    simpa only [Nat.card_eq_fintype_card] using
      (AddSubgroup.card_ker_mul_card_of_surjective (f:=π.toAddMonoidHom) surj)
  have bound := (Nat.mul_le_mul_right C.card lower).trans (total ▸ upper)
  rw [← sizes] at bound
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=π.toAddMonoidHom.ker))
  convert bound using 1 <;> ring

/-- The actual oriented field slopes of rows starting at a given cyclic site. -/
def slopes (k : ℕ) (B : Finset (ZMod d)) (f : ZMod d→K) (a : ZMod d) : Finset K :=
  (univ.filter fun s : ZMod d => s≠0 ∧ ∀i<k,a+(i:ZMod d)*s∈B).image
    (fun s => f (a+s)-f a)

/-- Projective direction count uses one subspace per distinct slope line. -/
def directions (k : ℕ) (B : Finset (ZMod d)) (f : ZMod d→K) (a : ZMod d) :
    Finset (Submodule (ZMod p) K) :=
  (slopes k B f a).image fun v => Submodule.span (ZMod p) ({v}:Set K)

/-- Fully intrinsic version for charts with free constant-label fibers. -/
theorem projective_budget (hk : 3≤k) (B : Finset (ZMod d)) (f : ZMod d→K)
    (aff : NormTags.AffineOnRows k B f)
    (fib : ∀y, Folds.Free k (B.filter fun x=>f x=y)) (π : K →ₗ[ZMod p] V)
    (surj : Function.Surjective π) (C : Finset V)
    (cap : ∀ a v : V, (∀ i<k, a+i•v∈C) → v=0) :
    C.card*(∑x∈B,(Fintype.card V-(directions (p:=p) k B f x).card)) ≤
      Fintype.card V^2*r k d := by
  classical
  let line (v : K) := Submodule.span (ZMod p) ({v}:Set K)
  let rep (a : ZMod d) (S : Submodule (ZMod p) K) : K :=
    if h : ∃e∈slopes k B f a, line e=S then h.choose else 0
  let D (a : ZMod d) := (directions (p:=p) k B f a).image (rep a)
  have prop {a S} (hS : S∈directions (p:=p) k B f a) :
      rep a S∈slopes k B f a ∧ line (rep a S)=S := by
    have ex : ∃e∈slopes k B f a, line e=S := mem_image.mp hS
    simpa [rep,ex] using ex.choose_spec
  have rowSlope (a s : ZMod d) (hs : s≠0) (row : ∀i<k,a+(i:ZMod d)*s∈B) :
      ∃ y : K, f (a+s)-f a≠0 ∧ ∀ i<k, f (a+(i:ZMod d)*s)=y+(i:K)*(f (a+s)-f a) := by
    obtain ⟨y,v,ev⟩ := aff a s hs row
    have z : f a=y := by simpa using ev 0 (by omega)
    have o : f (a+s)=y+v := by simpa using ev 1 (by omega)
    have val : f (a+s)-f a=v := by rw [z,o]; abel
    rw [val]
    refine ⟨y,?_,ev⟩
    intro eq
    exact hs (fib y a s (fun i hi => mem_filter.mpr ⟨row i hi,by simpa [eq] using ev i hi⟩))
  have nonzero (a : ZMod d) (e : K) (he : e∈slopes k B f a) : e≠0 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨ne,row⟩ := (mem_filter.mp hs).2
    obtain ⟨_,nz,_⟩ := rowSlope a s ne row
    exact nz
  have nz : ∀a∈B,∀e∈D a,e≠0 := by
    intro a _ e he
    obtain ⟨S,hS,rfl⟩ := mem_image.mp he
    exact nonzero _ _ (prop hS).1
  have lifted : Covers (p:=p) k B f D := by
    intro a s ne row
    obtain ⟨y,nzv,ev⟩ := rowSlope a s ne row
    let v := f (a+s)-f a
    have raw : v∈slopes k B f a := mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,ne,row⟩,rfl⟩
    have hv : line v∈directions (p:=p) k B f a := mem_image.mpr ⟨v,raw,rfl⟩
    let e := rep a (line v)
    have hits : v∈line e := (prop hv).2 ▸ Submodule.mem_span_singleton_self v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hits
    refine ⟨y,v,e,mem_image.mpr ⟨line v,hv,rfl⟩,c,?_,hc.symm,ev⟩
    intro zero
    exact nzv (by simpa [zero,v] using hc.symm)
  refine (Nat.mul_le_mul_left C.card (sum_le_sum (fun x _ => ?_))).trans
    (local_budget hk B f D nz lifted π surj C cap)
  exact Nat.sub_le_sub_left (card_image_le (s:=directions (p:=p) k B f x)) _

end Erdos142General.FieldDirections
