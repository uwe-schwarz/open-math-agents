import Erdos142DilationBounds
import Erdos142BohrUpper
import Erdos142DensityCells

/-!
# Repacking three portions of one extremizer

A translation by i*g in band i preserves midpoint equations involving all
three bands. The source intervals on the two ends are disjoint. The output
gaps rule out progressions that use exactly two bands.
-/

namespace Erdos142ThreeBandGrowth

open Finset Erdos142General Erdos142DensityCells

def cut (A : Finset ℕ) (a b : ℕ) := A ∩ Ico a b

/-- Translate three ranges of one progression-free input. The two inequalities
with a unit allowance bound the span of a progression that repeats a band. -/
theorem bands {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (lo hi : Fin 3 → ℕ) (g T : ℕ)
    (fit : ∀ i, hi i+i.val*g ≤ T)
    (apart : ∀ i j : Fin 3, i<j → hi i+i.val*g ≤ lo j+j.val*g)
    (left : ∀ i j : Fin 3, i<j →
      2*(hi i+i.val*g) ≤ lo i+i.val*g+(lo j+j.val*g)+1)
    (right : ∀ i j : Fin 3, i<j →
      hi i+i.val*g+(hi j+j.val*g) ≤ 2*(lo j+j.val*g)+1)
    (ends : hi 0 ≤ lo 2) :
    ∑ i : Fin 3, (cut A (lo i) (hi i)).card ≤ r 3 T := by
  classical
  let piece (i : Fin 3) := (cut A (lo i) (hi i)).image (i.val*g+·)
  let out := univ.biUnion piece
  have pts {i : Fin 3} {x : ℕ} (h : x∈piece i) :
      ∃ z∈A, lo i≤z ∧ z<hi i ∧ i.val*g+z=x := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    obtain ⟨hA,hb⟩ := mem_inter.mp hz
    exact ⟨z,hA,(mem_Ico.mp hb).1,(mem_Ico.mp hb).2,eq⟩
  have ordered {i j : Fin 3} {x y : ℕ} (before : i<j) (px : x∈piece i) (py : y∈piece j) :
      x<y := by
    obtain ⟨z,_,zl,zu,zx⟩ := pts px
    obtain ⟨w,_,wl,wu,wy⟩ := pts py
    have := apart i j before
    omega
  have disj : ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)), i≠j →
      Disjoint (piece i) (piece j) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x xi xj
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact (lt_irrefl x) (ordered ij xi xj)
    · exact (lt_irrefl x) (ordered ji xj xi)
  have inside : out ⊆ range T := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    obtain ⟨z,_,_,zu,zx⟩ := pts xi
    have := fit i
    exact mem_range.mpr (by omega)
  have cap : APFree 3 out := by
    intro a d line
    by_contra! positive
    have ax : a∈out := by simpa using line 0 (by decide)
    have ay : a+d∈out := by simpa using line 1 (by decide)
    obtain ⟨i,_,px⟩ := mem_biUnion.mp ax
    obtain ⟨j,_,py⟩ := mem_biUnion.mp ay
    obtain ⟨k,_,pz⟩ := mem_biUnion.mp (line 2 (by decide))
    have ij : i≤j := le_of_not_gt (fun h => by have := ordered h py px; omega)
    have jk : j≤k := le_of_not_gt (fun h => by have := ordered h pz py; omega)
    obtain ⟨x,hx,xl,xu,xe⟩ := pts px
    obtain ⟨y,hy,yl,yu,ye⟩ := pts py
    obtain ⟨z,hz,zl,zu,ze⟩ := pts pz
    rcases lt_or_eq_of_le ij with ij|ei
    · rcases lt_or_eq_of_le jk with jk|ej
      · have i0 : i=0 := Fin.ext (by omega)
        have j1 : j=1 := Fin.ext (by omega)
        have k2 : k=2 := Fin.ext (by omega)
        subst i; subst j; subst k
        simp at xe ye ze
        have xy := free (a:=x) (b:=y) (c:=z) hx hy hz (by omega)
        omega
      · subst k
        have := right i j ij
        omega
    · subst j
      rcases lt_or_eq_of_le jk with ik|ei
      · have := left i k ik
        omega
      · subst k
        have xy := free (a:=x) (b:=y) (c:=z) hx hy hz (by omega)
        omega
  have size : out.card = ∑ i : Fin 3, (cut A (lo i) (hi i)).card := by
    rw [show out=univ.biUnion piece from rfl,card_biUnion disj]
    exact sum_congr rfl (fun i _ => card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he))
  simpa [size] using le_r inside cap

private theorem pair {u v T : ℕ} (order : u ≤ v) (fit : 2*v+u ≤ T+1) :
    r 3 u+r 3 v ≤ r 3 T := by
  by_cases hv : v=0
  · have hu : u=0 := by omega
    have rz : r 3 0=0 := by
      obtain ⟨S,sub,_,sz⟩ := r_spec (k:=3) (by decide) 0
      have eq : S=∅ := Finset.subset_empty.mp (by simpa using sub)
      simpa [eq] using sz.symm
    simp [hu,hv,rz]
  have packed := pack_of_gap (k:=3) (by decide) u v (v-1) (Or.inr ⟨by omega,by omega⟩)
  exact packed.trans (r_mono 3 (by omega))

private theorem cut_add {A : Finset ℕ} {a b : ℕ} (ab : a≤b) :
    (cut A 0 a).card+(cut A a b).card=(cut A 0 b).card := by
  have split := Erdos142DensityCells.mass_add A 0 a (b-a)
  simpa [cut,mass,Nat.add_sub_of_le ab] using split.symm

private theorem cut_bound {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ)) (a b : ℕ) :
    (cut A a b).card ≤ r 3 (b-a) := by
  have sf : ThreeAPFree ((cut A a b : Finset ℕ) : Set ℕ) :=
    fun _ hx _ hy _ hz eq => free (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 eq
  have size := sf.le_addRothNumber (show cut A a b ⊆ Ico a b from inter_subset_right)
  simpa [Erdos142BohrUpper.r_three_eq_roth,addRothNumber_Ico] using size

private structure Parameters (N g a b c : ℕ) : Prop where
  a_le : a ≤ b
  b_le : b ≤ c
  end_le : 2*c ≤ N
  half : 2*g ≤ N
  seam : N ≤ 2*b+c+1
  gap8 : c ≤ 2*a+1
  sep2 : a ≤ g
  gap3 : a+b ≤ g+1
  gap2 : 2*a ≤ g+1
  gap5 : 2*b ≤ g+c+1
  gap7 : N+b ≤ g+2*c+1
  inner : 3*a+c ≤ N+1

private theorem round_parameters (N : ℕ) :
    Parameters N (N/2) ((2*N+5)/10) ((3*N+5)/10) ((4*N+5)/10) := by
  have div := Nat.div_add_mod N 10
  have small := Nat.mod_lt N (by decide : 0<10)
  generalize N%10=e at div small
  interval_cases e <;> constructor <;> omega

set_option maxHeartbeats 3000000 in
private theorem repack {N g a b c : ℕ} (P : Parameters N g a b c)
    {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ)) :
    (cut A 0 a).card+(cut A 0 b).card+(cut A c N).card ≤ r 3 (2*N) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := P
  have h := bands free ![0,0,c] ![a,b,N] g (2*N)
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  have vals (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  apply h
  · intro i
    rcases vals i with rfl|rfl|rfl <;> dsimp <;> omega
  · intro i j ord
    rcases vals i with rfl|rfl|rfl <;> rcases vals j with rfl|rfl|rfl <;>
      first | (exact absurd ord (by decide)) | (dsimp; omega)
  · intro i j ord
    rcases vals i with rfl|rfl|rfl <;> rcases vals j with rfl|rfl|rfl <;>
      first | (exact absurd ord (by decide)) | (dsimp; omega)
  · intro i j ord
    rcases vals i with rfl|rfl|rfl <;> rcases vals j with rfl|rfl|rfl <;>
      first | (exact absurd ord (by decide)) | (dsimp; omega)
  · change a≤c
    omega

/-- The finite doubling inequality for every interval length, including rounding. -/
theorem doubling (N : ℕ) : 13*r 3 N ≤ 11*r 3 (2*N) := by
  let a := (2*N+5)/10
  let b := (3*N+5)/10
  let c := (4*N+5)/10
  let g := N/2
  have par : Parameters N g a b c := round_parameters N
  obtain ⟨A,fit,freeA,size⟩ := r_spec (k:=3) (by decide) N
  have free := (Erdos142BohrUpper.apFree_three_iff A).mp freeA
  have copied := repack par free
  obtain ⟨ab,bc,order,_,seam,gap,_,_,_,_,_,inner⟩ := par
  have split2 := r_add_le 3 a (N-a) (by decide)
  have split4 := r_add_le 3 c (N-c) (by decide)
  rw [Nat.add_sub_of_le (by omega)] at split2 split4
  have p2 := pair (u:=a) (v:=a) (T:=N-c) le_rfl (by omega)
  have p7 := pair (u:=N-c) (v:=N-b) (T:=2*N) (by omega) (by omega)
  have p8 := pair (u:=c) (v:=N-a) (T:=2*N) (by omega) (by omega)
  have wa := cut_bound free a N
  have wb := cut_bound free b N
  have wc := cut_bound free 0 c
  simp only [Nat.sub_zero] at wc
  have full : (cut A 0 N).card = r 3 N := by
    simpa only [cut,Nat.Ico_zero_eq_range,inter_eq_left.mpr fit] using size
  have d1 := cut_add (A:=A) (a:=a) (b:=N) (by omega)
  have d2 := cut_add (A:=A) (a:=b) (b:=N) (by omega)
  have d3 := cut_add (A:=A) (a:=c) (b:=N) (by omega)
  have triple : 3*r 3 N ≤ r 3 (2*N)+r 3 (N-a)+r 3 (N-b)+r 3 c := by
    omega
  linarith only [split2,split4,p2,p7,p8,triple]

/-- The previously established three-halves bound covers every longer progression. -/
theorem all_lengths {k : ℕ} (hk : 3 ≤ k) (N : ℕ) : 13*r k N ≤ 11*r k (2*N) := by
  rcases eq_or_lt_of_le hk with eq|lt
  · subst k
    exact doubling N
  · have := doubling_three_halves_exact (k:=k) (by omega) N
    omega

end Erdos142ThreeBandGrowth
