import Erdos142DifferenceCriterion

/-! Reflected copies tested by the first exterior site of a long run. -/
noncomputable section
namespace Erdos142General.BoundaryRuns

open Finset
open scoped Classical

/-- Ordinary values to the right of the interval obtained by extending an
m-term progression inside A by one further step. -/
def exits (m N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range (2*N+1)).filter (fun e => N≤e ∧ ∃ x d : ℕ, 0<d ∧ e=x+m*d ∧ ∀ i<m, x+i*d∈A)

private def blocked (m N t : ℕ) (A : Finset ℕ) := A.filter (fun z => ∃ e∈exits m N A, z+e=2*N+t)

private theorem reflected {k m N : ℕ} (hk : 3≤k) (hm : 2≤m) (majority : 2*m≤k+1)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (t : ℕ) :
    2*A.card≤r k (2*N+t+1)+2*(blocked m N t A).card := by
  classical
  let v := 2*N+t
  let D := A\blocked m N t A
  let flip (z : ℕ) := v-z
  let U := D∪D.image flip
  have inside {z : ℕ} (hz : z∈D) : z<N := mem_range.mp (fit (mem_sdiff.mp hz).1)
  have high {z : ℕ} (hz : z∈D.image flip) : ∃ y∈D, z+y=v ∧ N≤z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have := inside hy
    exact ⟨y,hy,by dsimp [flip,v]; omega⟩
  have bound {z : ℕ} (hz : z∈U) : z≤v := by
    rcases mem_union.mp hz with lo|hi
    · have := inside lo; dsimp [v]; omega
    · obtain ⟨_,_,eq,_⟩ := high hi; omega
  have loSide {z : ℕ} (hz : z∈U) (lo : z<N) : z∈D := by
    rcases mem_union.mp hz with ok|hi
    · exact ok
    · obtain ⟨_,_,_,bad⟩ := high hi; omega
  have hiSide {z : ℕ} (hz : z∈U) (hi : N≤z) : flip z∈D := by
    rcases mem_union.mp hz with lo|yes
    · have := inside lo; omega
    · obtain ⟨y,hy,eq,_⟩ := high yes
      rwa [show flip z=y by dsimp [flip]; omega]
  have symmetric {z : ℕ} (hz : z∈U) : flip z∈U := by
    by_cases h : z<N
    · exact mem_union_right _ (mem_image.mpr ⟨z,loSide hz h,rfl⟩)
    · exact mem_union_left _ (hiSide hz (by omega))
  have propagate (a d : ℕ) (pos : 0<d) (row : ∀ j<k, a+j*d∈U)
      (prefixIn : ∀ i<m, a+i*d∈D) : d=0 := by
    apply cap a d
    have all (j : ℕ) (hj : j<k) : a+j*d∈D := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        by_cases early : j<m
        · exact prefixIn j early
        by_cases below : a+j*d<N
        · exact loSide (row j hj) below
        obtain ⟨z,hz,eq,_⟩ := high ((mem_union.mp (row j hj)).resolve_left
          (fun h => below (inside h)))
        let base := a+(j-m)*d
        have prev (i : ℕ) (hi : i<m) : base+i*d∈D := by
          have lt : j-m+i<j := by omega
          have h := ih _ lt (lt.trans hj)
          simpa [base,Nat.add_mul,Nat.add_assoc] using h
        have h₀ := inside (prev 0 (by omega))
        have h₁ := inside (prev 1 (by omega))
        simp only [zero_mul,one_mul,add_zero] at h₀ h₁
        have endpoint : a+j*d=base+m*d := by
          dsimp [base]
          rw [Nat.sub_mul, Nat.add_assoc, Nat.sub_add_cancel
            (Nat.mul_le_mul_right d (by omega : m≤j))]
        have last := inside (prev (m-1) (by omega))
        have split : (m-1)*d+d=m*d := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
        have ex : a+j*d∈exits m N A := by
          apply mem_filter.mpr
          refine ⟨mem_range.mpr (by omega),by omega,base,d,pos,endpoint,?_⟩
          exact fun i hi => (mem_sdiff.mp (prev i hi)).1
        exact False.elim ((mem_sdiff.mp hz).2 (mem_filter.mpr
          ⟨(mem_sdiff.mp hz).1,a+j*d,ex,by dsimp [v] at eq; omega⟩))
    exact fun j hj => (mem_sdiff.mp (all j hj)).1
  have free : APFree k U := by
    intro a d row
    by_contra nz
    have pos := Nat.pos_of_ne_zero nz
    let ell := k-1
    have last := bound (row ell (by dsimp [ell]; omega))
    let a' := v-(a+ell*d)
    have rev (j : ℕ) (hj : j<k) : a'+j*d=flip (a+(ell-j)*d) := by
      have split := Nat.mul_le_mul_right d (show j≤ell by dsimp [ell]; omega)
      dsimp only [a',flip]
      rw [Nat.sub_mul ell j d]
      omega
    have revRow (j : ℕ) (hj : j<k) : a'+j*d∈U := by
      rw [rev j hj]; exact symmetric (row (ell-j) (by dsimp [ell]; omega))
    by_cases low : a+(m-1)*d<N
    · exact nz (propagate a d pos row (fun i hi => loSide (row i (by omega))
        (by have := Nat.mul_le_mul_right d (show i≤m-1 by omega); omega)))
    · apply nz (propagate a' d pos revRow ?_)
      intro i hi
      have boundIndex : m-1≤ell-i := by dsimp [ell]; omega
      have ge := Nat.mul_le_mul_right d boundIndex
      rw [rev i (by omega)]
      exact hiSide (row _ (by dsimp [ell]; omega)) (by omega)
  have result := le_r (S:=U) (N:=2*N+t+1) (fun x hx => mem_range.mpr
    (by have := bound hx; dsimp [v] at this; omega)) free
  have dis : Disjoint D (D.image flip) := disjoint_left.mpr (fun {x} hx hy => by
    obtain ⟨_,_,_,left⟩ := high hy
    have := inside hx; omega)
  have img : (D.image flip).card=D.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := inside hx; have := inside hy
    dsimp [flip,v] at eq; omega
  change (D∪D.image flip).card≤_ at result
  rw [card_union_of_disjoint dis,img] at result
  have lost := card_le_card_sdiff_add_card (s:=A) (t:=blocked m N t A)
  change A.card≤D.card+(blocked m N t A).card at lost
  omega

/-- A fixed right exterior value can meet a reflected site of the original
cap at only a cap of shifts. -/
private theorem shift_budget {k : ℕ} (hk : 2≤k) (m N H : ℕ) (A : Finset ℕ) (cap : APFree k A) :
    (∑ t∈range H, (blocked m N t A).card)≤(exits m N A).card*r k H := by
  classical
  let hit (e t : ℕ) := A.filter (fun z => z+e=2*N+t)
  have per (e : ℕ) : (∑ t∈range H, (hit e t).card)≤r k H := by
    let T := (range H).filter (fun t => (hit e t).Nonempty)
    have point (t : ℕ) : (hit e t).card ≤ (if (hit e t).Nonempty then 1 else 0) := by
      split_ifs with he
      · apply card_le_one.mpr
        exact fun x hx y hy => Nat.add_right_cancel ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      · simp [not_nonempty_iff_eq_empty.mp he]
    have tc : APFree k T := by
      intro a d row
      obtain ⟨x,hx⟩ := (mem_filter.mp (row 0 (by omega))).2
      have start := (mem_filter.mp hx).2
      simp only [zero_mul,add_zero] at start
      apply cap x d
      intro i hi
      obtain ⟨y,hy⟩ := (mem_filter.mp (row i hi)).2
      rw [show x+i*d=y by have := (mem_filter.mp hy).2; omega]
      exact (mem_filter.mp hy).1
    have h := sum_le_sum (s:=range H) (fun t _ => point t)
    rw [←card_filter] at h
    exact h.trans (le_r (filter_subset ..) tc)
  have sub (t : ℕ) : blocked m N t A⊆(exits m N A).biUnion (fun e => hit e t) := by
    intro z hz
    obtain ⟨ha,e,he,eq⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨ha,eq⟩⟩
  calc
    _ ≤ ∑ t∈range H, ∑ e∈exits m N A, (hit e t).card :=
      sum_le_sum (fun t _ => (card_le_card (sub t)).trans card_biUnion_le)
    _ = ∑ e∈exits m N A, ∑ t∈range H, (hit e t).card := sum_comm
    _ ≤ ∑ _∈exits m N A, r k H := sum_le_sum (fun e _ => per e)
    _ = _ := by simp

/-- At a doubling deficit, extending half-length runs of every near-maximum
source beyond its right boundary must produce many distinct integers. -/
theorem boundary_bound {k m : ℕ} (hk : 3≤k) (hm : 2≤m) (majority : 2*m≤k+1)
    (N H : ℕ) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) :
    H*(2*A.card)≤H*r k (2*N+H) + 2*(exits m N A).card*r k H := by
  have per (t : ℕ) (ht : t∈range H) : 2*A.card≤r k (2*N+H)+2*(blocked m N t A).card := by
    apply (reflected hk hm majority A fit cap t).trans
    exact Nat.add_le_add_right (r_mono k (by have := mem_range.mp ht; omega)) _
  have total := sum_le_sum per
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at total
  nlinarith only [total,shift_budget (by omega : 2≤k) m N H A cap]

/-- The error is measured by the extremal number at the number of distinct
exterior sites, even if each such site has many representing runs. -/
theorem finite {k m : ℕ} (hk : 3≤k) (hm : 2≤m) (majority : 2*m≤k+1)
    (N : ℕ) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) :
    2*A.card≤r k (2*N)+3*r k ((exits m N A).card+1) := by
  let H := (exits m N A).card+1
  have pos : 0<H := Nat.succ_pos _
  have sub := Nat.mul_le_mul_left H (r_add_le k (2*N) H (by omega))
  have budget := boundary_bound hk hm majority N H A fit cap
  have extra := Nat.mul_le_mul_right (r k H) (Nat.le_succ (exits m N A).card)
  apply Nat.le_of_mul_le_mul_left _ pos
  change H*(2*A.card)≤H*(r k (2*N)+3*r k H)
  change (exits m N A).card*r k H≤H*r k H at extra
  nlinarith only [budget,sub,extra]

open Filter Periodic
open scoped Asymptotics Topology

/-- One sequence of near-maxima with few distinct right exterior extensions
would suffice for the periodic equivalent at every length. -/
theorem of_sparse_exits {k m : ℕ} (hk : 3≤k) (hm : 2≤m) (majority : 2*m≤k+1)
    (A : ℕ → Finset ℕ) (fit : ∀ n, A n⊆range n) (cap : ∀ n, APFree k (A n))
    (near : Tendsto (fun n : ℕ => ((A n).card:ℝ)/r k n) atTop (𝓝 1))
    (few : Tendsto (fun n : ℕ => ((exits m n (A n)).card:ℝ)/n) atTop (𝓝 0)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  let L (n : ℕ) := (exits m n (A n)).card+1
  have sub : Tendsto (fun n : ℕ => (L n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [L,Nat.cast_add,Nat.cast_one,add_div,add_zero] using
      few.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have shrink := Erdos142DifferenceCriterion.small_windows hk L sub
  have lower := near.sub ((tendsto_const_nhds (x:=(3/2:ℝ))).mul shrink)
  apply (canonical_iff_doubling hk).mpr
  apply Tendsto.squeeze' (by simpa using lower) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
    have b : 2*((A n).card:ℝ)≤(r k (2*n):ℝ)+3*r k (L n) := by
      exact_mod_cast finite hk hm majority n (A n) (fit n) (cap n)
    change ((A n).card:ℝ)/r k n-(3/2)*((r k (L n):ℝ)/r k n)≤(r k (2*n):ℝ)/(2*r k n)
    field_simp [rp.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
    apply (div_le_iff₀ (show 0<2*(r k n:ℝ) by positivity)).mpr
    simp only [one_mul,two_mul]
    exact_mod_cast r_add_le k n n (by omega)

end Erdos142General.BoundaryRuns
