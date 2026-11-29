import Erdos142IntervalCross
import Erdos142HalfExterior
import Erdos142StrictSixDoubling

/-! # Half-length extrapolations from the outer quarters

Two caps in the first and last quarters automatically have the full separation
needed for the doubling gluing estimate. A Fibonacci-type growth inequality
forces enough mass in those quarters for the two-sheet packing theorem. -/

namespace Erdos142OuterQuarters
open Finset Erdos142General Erdos142CrossSheets Erdos142IntervalCross Erdos142DensityCells
open scoped Classical Pointwise

private theorem r_pos {k n : ℕ} (hk : 3≤k) (hn : 0<n) : 0<r k n := by
  have one : ({0}:Finset ℕ)⊆range n := by simpa using hn
  have fr : APFree k ({0}:Finset ℕ) := by
    intro a h hit
    have q := hit 1 (by omega)
    simp at q
    omega
  have p := le_r one fr
  rw [card_singleton] at p
  omega

private theorem block_bound {k : ℕ} (hk : 3≤k) (A : Finset ℕ) (free : APFree k A) (u w : ℕ) :
    (block A u w).card≤r k w := by
  have b := Erdos142IntervalSumset.window (N:=w) (block A u w) (bfree (by omega) A free u w) 0
  have e : (block A u w).filter (fun z => 0≤z ∧ z<0+(w:ℤ))=block A u w :=
    filter_true_of_mem (fun z hz => by simpa using bfit A u w z hz)
  rwa [e] at b

private theorem parts {k n : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (4*n))
    (free : APFree k A) :
    A.card ≤ (block A 0 n).card+(block A (3*n) n).card+r k (2*n) := by
  have a := mass_add A 0 n (3*n)
  have b := mass_add A n (2*n) n
  have c := block_bound hk A free n (2*n)
  rw [bmass] at c ⊢
  rw [bmass]
  have e : mass A 0 (4*n)=A.card := by rw [mass,zero_add,Nat.Ico_zero_eq_range,inter_eq_left.mpr fit]
  rw [show n+3*n=4*n by omega,zero_add,e] at a
  rw [show 2*n+n=3*n by omega,show n+2*n=3*n by omega] at b
  omega

private theorem footprint {n : ℕ} (A : Finset ℕ) :
    (ext (block A 0 n) (block A (3*n) n)).card+(ext (block A (3*n) n) (block A 0 n)).card≤
      (Erdos142HalfExterior.exterior (2*n) A).card := by
  classical
  let U := ext (block A 0 n) (block A (3*n) n)
  let V := ext (block A (3*n) n) (block A 0 n)
  have left (u : ℤ) (hu : u∈U) : u-3*n∈Erdos142HalfExterior.exterior (2*n) A ∧ u-3*n<0 := by
    obtain ⟨v,hv,z,hz,rfl⟩ := mem_sub.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have xp := mem_Ico.mp (mem_inter.mp hx).2
    have yp := mem_Ico.mp (mem_inter.mp hy).2
    simp only [Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    have out : (x:ℤ)+x-(y-3*n)-3*n<0 := by omega
    refine ⟨mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,?_,?_⟩,?_⟩,Or.inl out⟩,out⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inl (by omega)
    · simp; ring
  have right (v : ℤ) (hv : v∈V) : v+6*n∈Erdos142HalfExterior.exterior (2*n) A ∧ 0≤v+6*n := by
    obtain ⟨c,hc,z,hz,rfl⟩ := mem_sub.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have xp := mem_Ico.mp (mem_inter.mp hx).2
    have yp := mem_Ico.mp (mem_inter.mp hy).2
    simp only [Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    have out : (2:ℤ)*↑(2*n)≤(y-3*(n:ℤ))+(y-3*n)-x+6*n := by push_cast; omega
    refine ⟨mem_filter.mpr ⟨mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_inter.mp hy).1,(mem_inter.mp hx).1⟩,?_,?_⟩,?_⟩,Or.inr out⟩,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
    · exact Or.inr (by omega)
    · simp; ring
  let L := U.image (fun u => u-3*(n:ℤ))
  let R := V.image (fun v => v+6*(n:ℤ))
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro z hl hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨v,hv,eq⟩ := mem_image.mp hr
    have a := (left u hu).2
    have b := (right v hv).2
    omega
  have sub : L∪R⊆Erdos142HalfExterior.exterior (2*n) A := by
    intro z hz
    rcases mem_union.mp hz with hl|hr
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
      exact (left u hu).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      exact (right v hv).1
  have sz := card_le_card sub
  rwa [card_union_of_disjoint dis,show L.card=U.card from card_image_of_injective _
    (fun _ _ eq => sub_left_inj.mp eq),show R.card=V.card from card_image_of_injective _
      (add_left_injective _)] at sz

/-- Finite comparison using only extrapolates whose generators are separated
by at least half of the original interval. -/
theorem finite {k n h : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (4*n))
    (free : APFree k A) :
    2*h*A.card≤2*h*(r k (2*n)+r k n+r k h)+2*r k n*(Erdos142HalfExterior.exterior (2*n) A).card := by
  let X := block A 0 n
  let Y := block A (3*n) n
  have p := parts hk A fit free
  have q := short (H:=h) hk X Y (bfit A 0 n) (bfit A (3*n) n)
    (bfree (by omega) A free 0 n) (bfree (by omega) A free (3*n) n)
  have sz : X.card+Y.card≤2*r k n := by
    have x := block_bound hk A free 0 n
    have y := block_bound hk A free (3*n) n
    change X.card≤_ at x
    change Y.card≤_ at y
    omega
  have foot := Nat.mul_le_mul sz (footprint (n:=n) A)
  change _ ≤ X.card+Y.card+r k (2*n) at p
  change (X.card+Y.card)*((ext X Y).card+(ext Y X).card)≤_ at foot
  nlinarith only [q,foot,Nat.mul_le_mul_left (2*h) p]

private theorem triadic {k : ℕ} (hk : 3≤k) (n B : ℕ) :
    2^B*r k (n/3^B)≤r k n := by
  let h := n/3^B
  have rep (j : ℕ) : 2^j*r k h≤r k (3^j*h) := by
    induction j with
    | zero => simp
    | succ j ih => calc
        _ = 2*(2^j*r k h) := by rw [pow_succ]; ring
        _ ≤ 2*r k (3^j*h) := Nat.mul_le_mul_left _ ih
        _ ≤ r k (3*(3^j*h)) := Erdos142PrimeDilation.prime_dilation (p:=3) (by decide) hk _
        _ = _ := by rw [pow_succ]; ring_nf
  exact (rep B).trans (r_mono k (Nat.mul_div_le ..))

/-- A numerical surplus beyond the middle half and one quarter forces a
positive exterior cardinality at a specified scale. -/
theorem surplus_at {k n h B : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (4*n)) (free : APFree k A)
    (mass : (B+2)*r k n+B*r k (2*n)≤B*A.card) (sm : B*r k h≤r k n) (hn : 0<n) :
    h≤B*(Erdos142HalfExterior.exterior (2*n) A).card := by
  have f := finite (h:=h) hk A fit free
  have a := Nat.mul_le_mul_left (2*h) mass
  have b := Nat.mul_le_mul_left B f
  have c := Nat.mul_le_mul_left (2*h) sm
  apply Nat.le_of_mul_le_mul_left (c:=r k n) _ (r_pos hk hn)
  nlinarith only [a,b,c]

theorem surplus {k n B : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (4*n)) (free : APFree k A)
    (mass : (B+2)*r k n+B*r k (2*n)≤B*A.card) :
    n/3^B≤B*(Erdos142HalfExterior.exterior (2*n) A).card := by
  by_cases nz : n=0
  · simp [nz]
  exact surplus_at hk A fit free mass ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le : B≤2^B)).trans
    (triadic hk n B)) (Nat.pos_of_ne_zero nz)

/-- Uniformly over all k≥6 and all n, a sufficiently near-maximum source
has linearly many half-length-separated exterior extrapolates. -/
theorem six : ∃B : ℕ, 0<B ∧ ∀k≥6, ∀n, ∀A : Finset ℕ, A⊆range (4*n) → APFree k A →
    B*r k (4*n)≤B*A.card+r k n →
    n/3^B ≤ B*(Erdos142HalfExterior.exterior (2*n) A).card := by
  obtain ⟨z,hz,grow⟩ := Erdos142StrictSixDoubling.uniform
  let φ := (1+Real.sqrt 5)/2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have root := Real.sqrt_nonneg 5
  have f1 : 1<φ := by dsimp [φ]; nlinarith
  have poly : φ*(φ-1)=1 := by dsimp [φ]; nlinarith
  change φ<z at hz
  have e : 0<z*(z-1)-1 := by nlinarith only [mul_pos (sub_pos.mpr hz) (show 0<z+φ-1 by linarith),poly]
  obtain ⟨B,big⟩ := exists_nat_gt (3/(z*(z-1)-1))
  have room := (div_lt_iff₀ e).mp big
  have bp : 0<B := by
    by_contra! h
    have eq : B=0 := by omega
    rw [eq] at room
    norm_num at room
  refine ⟨B,bp,?_⟩
  intro k hk n A fit free near
  apply surplus (by omega) A fit free
  have a := grow k hk n
  have b := grow k hk (2*n)
  rw [show 2*(2*n)=4*n by ring] at b
  have x := mul_le_mul_of_nonneg_left a (show 0≤z-1 by linarith)
  have y := mul_le_mul_of_nonneg_right room.le (show 0≤(r k n:ℝ) by positivity)
  have m : (B:ℝ)*(r k (4*n):ℝ)≤(B:ℝ)*A.card+r k n := by exact_mod_cast near
  have q := mul_le_mul_of_nonneg_left (show (z*(z-1))*(r k n:ℝ)+(r k (2*n):ℝ)≤r k (4*n) by
    nlinarith only [x,b]) (show 0≤(B:ℝ) by positivity)
  exact_mod_cast (show ((B:ℝ)+2)*r k n+(B:ℝ)*r k (2*n)≤(B:ℝ)*A.card by
    nlinarith only [q,m,y])

/-- Within a fixed number of factor-four dilations every k≥3 has a surplus
over the middle half and three halves of a quarter. The number of dilations
is independent of k and the starting length. -/
theorem adaptive : ∃J : ℕ, ∀k≥3, ∀n, 0<n → ∃i<J,
    3*r k (4^i*n)+2*r k (2*(4^i*n)) < 2*r k (4*(4^i*n)) := by
  obtain ⟨j,m,jp,mp,fit,pilot⟩ := Erdos142SubThreshold.pilot_powers (q:=13) (L:=16) (by decide) (by decide)
  refine ⟨2*j,?_⟩
  intro k hk n hn
  by_contra! no
  have one (i : ℕ) (hi : i<2*j) : 2*r k (4*(4^i*n))≤7*r k (4^i*n) := by
    have a := no i hi
    have b := r_add_le k (4^i*n) (4^i*n) (by omega)
    rw [←two_mul] at b
    omega
  have pair (i : ℕ) (hi : i<j) : r k (16*(16^i*n))≤13*r k (16^i*n) := by
    have e : 4^(2*i)=16^i := by rw [pow_mul]; norm_num
    have a := one (2*i) (by omega)
    have b := one (2*i+1) (by omega)
    rw [pow_succ,e] at b
    rw [e] at a
    have id : (16^i*4)*n=4*(16^i*n) := by ring
    rw [id,show 4*(4*(16^i*n))=16*(16^i*n) by ring] at b
    omega
  have iter (i : ℕ) (hi : i≤j) : r k (16^i*n) ≤13^i*r k n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ 16,pow_succ 13,show 16^i*16*n=16*(16^i*n) by ring]
      exact (pair i (by omega)).trans ((Nat.mul_le_mul_left 13 (ih (by omega))).trans_eq (by ring))
  have cap := (Erdos142SubThreshold.pilot_lift hk mp n).trans ((r_mono k (Nat.mul_le_mul_right n fit)).trans (iter j le_rfl))
  exact (not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_right pilot (r_pos hk hn))

/-- At one of these scales the HalfExterior footprint is large for every
cap whose deficit is at most one eighth of the quarter extremal number. -/
theorem syndetic : ∃J : ℕ, ∀k≥3, ∀n, 0<n → ∃i<J,
    ∀A : Finset ℕ, A⊆range (4*(4^i*n)) → APFree k A →
      8*r k (4*(4^i*n))≤8*A.card+r k (4^i*n) →
      (4^i*n)/3^8 ≤ 8*(Erdos142HalfExterior.exterior (2*(4^i*n)) A).card := by
  obtain ⟨J,good⟩ := adaptive
  refine ⟨J,?_⟩
  intro k hk n hn
  obtain ⟨i,hi,gain⟩ := good k hk n hn
  refine ⟨i,hi,?_⟩
  intro A fit free near
  apply surplus hk A fit free
  omega

/-- At least one of two adjacent dyadic lengths has a linearly large
half-distance exterior. Both sources may independently lose one part in a
thousand of the corresponding extremal cardinality. -/
theorem adjacent {k n : ℕ} (hk : 3≤k) (A B : Finset ℕ)
    (aFit : A⊆range (4*n)) (aFree : APFree k A) (aNear : 999*r k (4*n)≤1000*A.card)
    (bFit : B⊆range (8*n)) (bFree : APFree k B) (bNear : 999*r k (8*n)≤1000*B.card) :
    n/81 ≤ 64*(Erdos142HalfExterior.exterior (2*n) A).card ∨
      (2*n)/243 ≤ 32*(Erdos142HalfExterior.exterior (4*n) B).card := by
  classical
  let w := n/81
  by_cases first : w≤64*(Erdos142HalfExterior.exterior (2*n) A).card
  · exact Or.inl first
  right
  have wp : 0<w := by omega
  have ap := le_r aFit aFree
  have bad : 64*(Erdos142HalfExterior.exterior (2*n) A).card≤w := by omega
  have glue := Erdos142HalfExterior.doubling (h:=2*n) hk wp A
    (by rwa [show 2*(2*n)=4*n by ring]) aFree
  rw [show 4*(2*n)=8*n by ring] at glue
  have rw₀ := triadic hk n 4
  norm_num at rw₀
  change 16*r k w≤r k n at rw₀
  have rw := rw₀.trans (r_mono k (show n≤4*n by omega))
  have hit := Nat.mul_le_mul ap bad
  have scaled := Nat.mul_le_mul_left w rw
  have deficit := Nat.mul_le_mul_left w aNear
  have grown : 1904*r k (4*n)≤1000*r k (8*n) := by
    apply Nat.le_of_mul_le_mul_left (c:=w) _ wp
    nlinarith only [glue,hit,scaled,deficit]
  have earlier := Erdos142ThreeBandGrowth.all_lengths hk (2*n)
  rw [show 2*(2*n)=4*n by ring] at earlier
  have gain : (32+2)*r k (2*n)+32*r k (2*(2*n))≤32*B.card := by
    rw [show 2*(2*n)=4*n by ring]
    omega
  have small := triadic hk (2*n) 5
  norm_num at small
  have hn : 0<2*n := by dsimp [w] at wp; omega
  have pay := surplus_at hk B (by rwa [show 4*(2*n)=8*n by ring]) bFree gain small hn
  rwa [show 2*(2*n)=4*n by ring] at pay

end Erdos142OuterQuarters
