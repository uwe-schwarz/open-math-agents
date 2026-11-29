import Erdos142FoldPalette
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.GroupTheory.Index

/-! Compressing several affine coordinates of a folded progression into a single tag. -/
noncomputable section
namespace Erdos142General.NormTags

open Finset Polynomial FoldPalette

variable {p d k : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K]

section Norm
variable [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]

/-- The norm of a nonconstant affine line agrees with a polynomial whose degree
equals the degree of the extension. -/
theorem norm_polynomial (u v : K) (hv : v≠0) :
    ∃ P : (ZMod p)[X], P.natDegree=Module.finrank (ZMod p) K ∧
      ∀ t : ZMod p, P.eval t=Algebra.norm (ZMod p) (u+algebraMap (ZMod p) K t*v) := by
  let z := -u/v
  let M := Algebra.lmul (ZMod p) K z
  refine ⟨C (Algebra.norm (ZMod p) v)*M.charpoly,?_,?_⟩
  · rw [natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hv), LinearMap.charpoly_natDegree]
  · intro t
    have prod : u+algebraMap (ZMod p) K t*v=v*(algebraMap (ZMod p) K t-z) := by
      dsimp [z]
      field_simp
      ring
    rw [eval_mul,eval_C,prod,map_mul,LinearMap.eval_charpoly]
    congr 1
    rw [Algebra.norm_apply]
    apply congrArg LinearMap.det
    change _ = (Algebra.lmul (ZMod p) K) (_-z)
    rw [map_sub (Algebra.lmul (ZMod p) K), (Algebra.lmul (ZMod p) K).commutes t]

/-- At least one of the first k norm tags breaks the affine pattern unless
the extension-field line is constant. -/
theorem constant_of_affine_norm (hk : 3≤k) (kp : k≤p)
    (hdim : Module.finrank (ZMod p) K=k-1) {u v : K} {a s : ZMod p}
    (eq : ∀ i<k, Algebra.norm (ZMod p) (u+(i:K)*v)=a+(i:ZMod p)*s) : v=0 := by
  by_contra hv
  obtain ⟨P,degree,ev⟩ := norm_polynomial (p:=p) u v hv
  let Q : (ZMod p)[X] := C a+C s*X
  have small : Q.natDegree≤1 := (natDegree_add_le ..).trans (max_le
    (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
  have deg : (P-Q).natDegree=k-1 := (natDegree_sub_eq_left_of_natDegree_lt
    (by omega : Q.natDegree<P.natDegree)).trans (degree.trans hdim)
  have inj : Function.Injective (fun i : Fin k => (i.val:ZMod p)) := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le kp),
      ZMod.val_natCast_of_lt (j.isLt.trans_le kp)] using congrArg ZMod.val h
  have root (i : Fin k) : (P-Q).eval (i.val:ZMod p)=0 := by
    rw [eval_sub,ev, map_natCast,eq i.val i.isLt]
    simp only [Q, eval_add, eval_mul, eval_C, eval_X, mul_comm s (i.val:ZMod p), sub_self]
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P-Q) inj root
    (by simpa [deg] using (show k-1<k by omega))
  rw [zero,natDegree_zero] at deg
  omega

end Norm

/-- An extension-field label whose restriction to every projected row is affine. -/
def AffineOnRows (k : ℕ) (B : Finset (ZMod d)) (f : ZMod d → K) : Prop :=
  ∀ a s : ZMod d, s≠0 → (∀ i<k, a+(i:ZMod d)*s∈B) →
    ∃ u v : K, ∀ i<k, f (a+(i:ZMod d)*s)=u+(i:K)*v

/-- No nonconstant extension-field line is affine after application of this tag. -/
def Encoder (k : ℕ) (g : K → ZMod p) : Prop :=
  ∀ u v : K, ∀ a s : ZMod p, (∀ i<k, g (u+(i:K)*v)=a+(i:ZMod p)*s) → v=0

/-- Every compatible row is contained in one encoder-input fiber. -/
theorem monochrome_of_encoder {g : K → ZMod p} (enc : Encoder k g)
    {B W : Finset (ZMod d)} {f : ZMod d → K} (aff : AffineOnRows k B f)
    (row : Row k B (fun x => g (f x)) W) :
    ∃ y : K, ∀ x∈W, f x=y := by
  obtain ⟨a,s,hs,a',s',sites,rfl⟩ := row
  obtain ⟨u,v,ev⟩ := aff a s hs (fun i hi => (sites i hi).1)
  have vz := enc u v a' s'
    (fun i hi => (ev i hi) ▸ (sites i hi).2)
  refine ⟨u,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  simpa [vz] using ev i (mem_range.mp hi)

/-- If each fiber of an affine label contains no cyclic row, the chosen sites
can repeat twice in an ordinary interval of length 2pd. -/
theorem pack_fibers [NeZero d] [DecidableEq K] (hk : 3≤k) (cop : p.Coprime d)
    {g : K → ZMod p} (enc : Encoder k g)
    (B : Finset (ZMod d)) (f : ZMod d → K) (aff : AffineOnRows k B f)
    (free : ∀ y : K, Folds.Free k (B.filter (fun x => f x=y))) :
    2*B.card≤r k (2*(p*d)) := by
  obtain ⟨F,rows,_,cost⟩ := matching hk cop B (fun x => g (f x))
  have empty : F=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro W hw
    obtain ⟨y,hy⟩ := monochrome_of_encoder enc aff (rows W hw)
    obtain ⟨a,s,hs,_,_,sites,hW⟩ := rows W hw
    exact hs (free y a s (fun i hi => mem_filter.mpr ⟨(sites i hi).1,
      hy _ (hW ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)⟩))
  simpa [empty] using cost

/-- Every nonconstant base row, oriented by its initial site and step. -/
def lines [NeZero d] (k : ℕ) (B : Finset (ZMod d)) : Finset (ZMod d × ZMod d) :=
  univ.filter (fun e => e.2≠0 ∧ ∀ i<k, e.1+(i:ZMod d)*e.2∈B)

/-- The loss can be charged to one start per row with zero label difference. -/
theorem start_cost [NeZero d] [DecidableEq K] (hk : 3≤k) (cop : p.Coprime d)
    {g : K → ZMod p} (enc : Encoder k g) (B : Finset (ZMod d)) (f : ZMod d → K)
    (aff : AffineOnRows k B f) :
    2*B.card≤r k (2*(p*d))+2*((lines k B).filter (fun e => f (e.1+e.2)=f e.1)).card := by
  classical
  let E := (lines k B).filter (fun e => f (e.1+e.2)=f e.1)
  let T := B\(E.image Prod.fst)
  have sub : T⊆B := sdiff_subset
  have af : AffineOnRows k T f := fun a s hs sites => aff a s hs (fun i hi => sub (sites i hi))
  have free (y : K) : Folds.Free k (T.filter (fun x => f x=y)) := by
    intro a s row
    by_contra ne
    have first : a∈T ∧ f a=y := by simpa using mem_filter.mp (row 0 (by omega))
    have second : f (a+s)=y := by simpa using (mem_filter.mp (row 1 (by omega))).2
    apply (mem_sdiff.mp first.1).2
    apply mem_image.mpr
    exact ⟨(a,s), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,
      fun i hi => sub (mem_filter.mp (row i hi)).1⟩,second.trans first.2.symm⟩,rfl⟩
  have upper := pack_fibers hk cop enc T f af free
  have rem : B.card≤T.card+(E.image Prod.fst).card := card_le_card_sdiff_add_card
  have starts : (E.image Prod.fst).card≤E.card := card_image_le
  change B.card≤T.card+_ at rem
  change _≤_+2*E.card
  omega

/-- All labels preserving the affine form of every base progression constitute
a linear space over the extension field. -/
def charts (k : ℕ) (B : Finset (ZMod d)) : Submodule K (ZMod d → K) where
  carrier := {f | AffineOnRows k B f}
  zero_mem' := fun _ _ _ _ => ⟨0,0,fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg a s ne sites
    obtain ⟨u,v,h⟩ := hf a s ne sites
    obtain ⟨w,z,j⟩ := hg a s ne sites
    exact ⟨u+w,v+z,fun i hi => by simp only [Pi.add_apply,h i hi,j i hi]; ring⟩
  smul_mem' := by
    intro c f hf a s ne sites
    obtain ⟨u,v,h⟩ := hf a s ne sites
    exact ⟨c*u,c*v,fun i hi => by simp only [Pi.smul_apply,smul_eq_mul,h i hi]; ring⟩

/-- Evaluate the slope of a chart on a specified base row. -/
def slope (B : Finset (ZMod d)) (e : ZMod d × ZMod d) : charts (K:=K) k B →ₗ[K] K where
  toFun f := f.val (e.1+e.2)-f.val e.1
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [mul_sub]

local instance [NeZero d] [Fintype K] (B : Finset (ZMod d)) :
    Fintype (charts (K:=K) k B) := Fintype.ofFinite _

open scoped Classical

private theorem slope_count [NeZero d] [Fintype K] [DecidableEq K]
    (B : Finset (ZMod d)) (e : ZMod d × ZMod d)
    (ne : slope (K:=K) (k:=k) B e≠0) :
    (univ.filter (fun f : charts (K:=K) k B => slope B e f=0)).card * Fintype.card K =
      Fintype.card (charts (K:=K) k B) := by
  classical
  let L := slope (K:=K) (k:=k) B e
  have witness : ∃ f, L f≠0 := by
    by_contra! all
    exact ne (LinearMap.ext all)
  obtain ⟨f,hf⟩ := witness
  have surj : Function.Surjective L.toAddMonoidHom := by
    intro y
    refine ⟨(y/L f) • f,?_⟩
    change L (_ • _) = y
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hf]
  have count := AddSubgroup.card_ker_mul_card_of_surjective surj
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at count
  convert count using 2
  exact (Fintype.card_subtype (fun f => L f=0)).symm

/-- A finite rank test for obtaining a large cyclic lift. A forced row has
zero slope on the entire space of charts. Every other row incurs only
the reciprocal of the extension-field cardinality in the mean erasure cost. -/
theorem rank_bound_of_encoder [NeZero d] [Fintype K] [DecidableEq K] (hk : 3≤k)
    (cop : p.Coprime d) {g : K → ZMod p} (enc : Encoder k g) (B : Finset (ZMod d)) :
    Fintype.card K*(2*B.card) ≤ Fintype.card K*r k (2*(p*d)) +
      2*∑ e∈lines k B, (if slope (K:=K) (k:=k) B e=0 then Fintype.card K else 1) := by
  classical
  let V := charts (K:=K) k B
  let Q := Fintype.card K
  let C := Fintype.card V
  let charge (e : ZMod d × ZMod d) := if slope (K:=K) (k:=k) B e=0 then Q else 1
  let count (f : V) := ((lines k B).filter (fun e => slope B e f=0)).card
  have per (f : V) : 2*B.card≤r k (2*(p*d))+2*count f := by
    simpa [count,slope,sub_eq_zero] using start_cost hk cop enc B f.val f.property
  have sums := sum_le_sum (s:=univ) (fun f _ => per f)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at sums
  have split (e : ZMod d × ZMod d) :
      Q*(univ.filter (fun f : V => slope B e f=0)).card=C*charge e := by
    by_cases z : slope (K:=K) (k:=k) B e=0
    · simp [z,charge,Q,C,V,mul_comm]
    · simpa [charge,z,Q,C,V,mul_comm] using slope_count (k:=k) B e z
  have swapped : (∑ f : V, count f)=
      ∑ e∈lines k B, (univ.filter (fun f : V => slope B e f=0)).card := by
    simp only [count,card_filter]
    exact sum_comm
  have mass : Q*(∑ f : V, count f)=C*(∑ e∈lines k B, charge e) := by
    rw [swapped,mul_sum,mul_sum]
    exact sum_congr rfl (fun e _ => split e)
  have positive : 0<C := Fintype.card_pos
  change Q*(2*B.card)≤Q*r k (2*(p*d))+2*∑ e∈lines k B, charge e
  apply Nat.le_of_mul_le_mul_left (c:=C) _ positive
  change C*(2*B.card)≤C*r k (2*(p*d))+2*(∑ f : V, count f) at sums
  nlinarith only [Nat.mul_le_mul_left Q sums,mass]

/-- The norm gives the rank estimate directly in extension degree k−1. -/
theorem rank_bound [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    [NeZero d] [Fintype K] [DecidableEq K] (hk : 3≤k) (kp : k≤p)
    (cop : p.Coprime d) (hdim : Module.finrank (ZMod p) K=k-1) (B : Finset (ZMod d)) :
    Fintype.card K*(2*B.card) ≤ Fintype.card K*r k (2*(p*d)) +
      2*∑ e∈lines k B, (if slope (K:=K) (k:=k) B e=0 then Fintype.card K else 1) :=
  rank_bound_of_encoder hk cop (g:=Algebra.norm (ZMod p)) (fun _ _ _ _ =>
    constant_of_affine_norm hk kp hdim) B

/-- Forced rows can instead be charged to any set of sites meeting all of
them. A chart that separated a surviving row continues to do so on a subset. -/
theorem transversal_bound [NeZero d] [Fintype K] [DecidableEq K] (hk : 3≤k)
    (cop : p.Coprime d) {g : K → ZMod p} (enc : Encoder k g) (B X : Finset (ZMod d))
    (hit : ∀ e∈lines k B, slope (K:=K) (k:=k) B e=0 →
      ∃ i<k, e.1+(i:ZMod d)*e.2∈X) :
    Fintype.card K*(2*B.card)≤Fintype.card K*r k (2*(p*d))+
      2*Fintype.card K*X.card+
      2*((lines k B).filter (fun e => slope (K:=K) (k:=k) B e≠0)).card := by
  classical
  let T := B\X
  have sub : T⊆B := sdiff_subset
  have older {e} (he : e∈lines k T) : e∈lines k B := by
    obtain ⟨_,ne,sites⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,ne,fun i hi => sub (sites i hi)⟩
  have sep {e} (he : e∈lines k T) : slope (K:=K) (k:=k) B e≠0 := by
    intro z
    obtain ⟨i,hi,hx⟩ := hit e (older he) z
    exact (mem_sdiff.mp ((mem_filter.mp he).2.2 i hi)).2 hx
  have newSep {e} (he : e∈lines k T) : slope (K:=K) (k:=k) T e≠0 := by
    intro z
    apply sep he
    apply LinearMap.ext
    intro f
    let restricted : charts (K:=K) k T :=
      ⟨f.val,fun a s ne sites => f.property a s ne (fun i hi => sub (sites i hi))⟩
    exact DFunLike.congr_fun z restricted
  have tot : (∑ e∈lines k T,
      (if slope (K:=K) (k:=k) T e=0 then Fintype.card K else 1))=(lines k T).card := by
    calc
      _ = ∑ _∈lines k T, 1 := sum_congr rfl (fun _ he => by simp [newSep he])
      _ = _ := by simp
  have upper := rank_bound_of_encoder hk cop enc T
  rw [tot] at upper
  have num := card_le_card (show lines k T⊆(lines k B).filter
    (fun e => slope (K:=K) (k:=k) B e≠0) from fun _ he => mem_filter.mpr ⟨older he,sep he⟩)
  have lost : B.card≤T.card+X.card := card_le_card_sdiff_add_card
  nlinarith only [upper,num,Nat.mul_le_mul_left (Fintype.card K) lost]

end Erdos142General.NormTags
