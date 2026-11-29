import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Exact quadratic encoding of an affine transport with a known carry.
All auxiliary energies are scalar, independently of the vector dimension. -/
noncomputable section
namespace Erdos142SparseExpander
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def source (U : V →ₗ[ℝ] V) (a b : ℝ) (x w : V) : ℝ :=
  a*b*‖U x‖^2 + a^2*⟪x,U x⟫_ℝ +
    2*a*(a*⟪w,x⟫_ℝ+b*⟪w,U x⟫_ℝ) + a*b*‖w‖^2

def target (U : V →ₗ[ℝ] V) (a b : ℝ) (y : V) : ℝ :=
  a*b*‖y‖^2 + b^2*⟪y,U y⟫_ℝ

def energy (U : V →ₗ[ℝ] V) (a : ℝ) (z w : V) : ℝ :=
  ⟪z,U z⟫_ℝ + 2*a*⟪w,z⟫_ℝ

/-- The defect for a proposed endpoint pair is a single nonnegative square
when a,b are positive, for any symmetric real linear operator and any carry. -/
theorem defect (U : V →ₗ[ℝ] V) (symm : ∀x y, ⟪U x,y⟫_ℝ=⟪x,U y⟫_ℝ)
    (a b : ℝ) (x y w : V) :
    source U a b x w + target U a b y - energy U a (a • x + b • y) w =
      a*b*‖y-U x-w‖^2 := by
  simp only [source,target,energy,←real_inner_self_eq_norm_sq,map_add,map_smul,
    inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [←symm x y,real_inner_comm (U x) y,real_inner_comm w y,real_inner_comm w (U x)]
  ring

/-- Equal encoded energy pins the transported endpoint exactly. -/
theorem unique (U : V →ₗ[ℝ] V) (symm : ∀x y, ⟪U x,y⟫_ℝ=⟪x,U y⟫_ℝ)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (x y w : V)
    (hit : source U a b x w + target U a b y = energy U a (a • x + b • y) w) :
    y=U x+w := by
  have z := defect U symm a b x y w
  rw [hit,sub_self] at z
  have zero := (mul_eq_zero.mp (Eq.symm z)).resolve_left (mul_pos ha hb).ne'
  have rest := norm_eq_zero.mp (by simpa using zero : ‖y-U x-w‖=0)
  exact sub_eq_iff_eq_add.mp ((sub_eq_zero.mp rest)) |>.trans (add_comm ..)

/-- Every nonconstant (s+1)-term integer line in the lattice simplex
of nonnegative vectors of coordinate sum s runs along a complete edge. -/
theorem simplex_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℤ) (hs : 0<s) (v h : ι → ℤ)
    (lo : ∀i, 0≤v i) (hi : ∀i, 0≤v i+s*h i)
    (start : ∑i,v i=s) (stop : ∑i,(v i+s*h i)=s) (moves : ∃i,h i≠0) :
    ∃i j : ι, i≠j ∧ ∀ n : ℤ, ∀l : ι,
      v l+n*h l=(if l=i then s-n else if l=j then n else 0) := by
  classical
  have trace : ∑i,h i=0 := by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,start] at stop
    exact (mul_eq_zero.mp (by omega : s*(∑i,h i)=0)).resolve_left hs.ne'
  have down : ∃i,h i<0 := by
    by_contra! nonnegative
    obtain ⟨i,ne⟩ := moves
    exact ne ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => nonnegative l)).mp trace i (Finset.mem_univ i))
  have up : ∃i,0<h i := by
    by_contra! nonpositive
    obtain ⟨i,ne⟩ := moves
    have tr : ∑i,-h i=0 := by simp [trace]
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => neg_nonneg.mpr (nonpositive l))).mp tr i (Finset.mem_univ i)
    omega
  have bound (z : ι→ℤ) (hz : ∀l,0≤z l) (total : ∑l,z l=s) (i : ι) : z i≤s :=
    total ▸ Finset.single_le_sum (fun l _ => hz l) (Finset.mem_univ i)
  have vertex (z : ι→ℤ) (hz : ∀l,0≤z l) (total : ∑l,z l=s)
      (i : ι) (apex : z i=s) {l : ι} (ne : l≠i) : z l=0 := by
    have sum := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
    have rem : ∑x∈Finset.univ.erase i,z x=0 := by rw [total,apex] at sum; omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hz x)).mp rem l (by simpa)
  obtain ⟨i,ni⟩ := down
  obtain ⟨j,pj⟩ := up
  let z (l : ι) := v l+s*h l
  have vb (l : ι) := bound v lo start l
  have zb (l : ι) := bound z hi stop l
  have imin : -1≤h i := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have hh := hi i
    have bb := vb i
    nlinarith
  have jmax : h j≤1 := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have hh := lo j
    have bb := zb j
    dsimp [z] at bb
    nlinarith
  have di : h i= -1 := by omega
  have dj : h j=1 := by omega
  have topI : v i=s := by have h₁ := hi i; rw [di,mul_neg_one] at h₁; have := vb i; omega
  have bottomJ : v j=0 := by
    have b := zb j
    dsimp [z] at b
    rw [dj,mul_one] at b
    have := lo j
    omega
  have topJ : z j=s := by simp [z,dj,bottomJ]
  have neij : i≠j := fun e => by subst j; omega
  refine ⟨i,j,neij,fun n l => ?_⟩
  by_cases li : l=i
  · subst l; simp [topI,di,sub_eq_add_neg]
  by_cases lj : l=j
  · subst l; simp [li,bottomJ,dj]
  have v0 := vertex v lo start i topI li
  have z0 := vertex z hi stop j topJ lj
  change v l+s*h l=0 at z0
  rw [v0,zero_add] at z0
  have h0 := (mul_eq_zero.mp z0).resolve_left hs.ne'
  simp [li,lj,v0,h0]

end Erdos142SparseExpander
