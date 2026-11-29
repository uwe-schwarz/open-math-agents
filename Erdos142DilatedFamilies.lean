import Erdos142DilatedCubes

/-! Simultaneous erasure of all occupied translates of punctured ternary
cubes, over a family of dilations with exponentially many members. -/
namespace Erdos142DilatedFamilies
open Finset Filter Erdos142General Erdos142CantorPruning Erdos142AlmostCubes Erdos142DilatedCubes
open scoped Classical

def nearPopulation (A : Finset ℕ) (N q j h : ℕ) : Finset ℕ :=
  assemble q (fun t => occupied (row A q t) N j h)

def scaledBlock (q : ℕ) (M : Finset ℕ) (x : ℕ) : Finset ℕ := M.image fun i => x+q*i

/-- Every occupied point of a translated, q-dilated cube with at most h
missing sites belongs to the common set being erased. -/
theorem contains {A : Finset ℕ} {N q j h x z : ℕ} (qp : 0<q) (xn : x<N)
    (small : (scaledBlock q (cube j) x\A).card≤h) (zA : z∈A) (zx : z∈scaledBlock q (cube j) x) :
    z∈nearPopulation A N q j h := by
  let t := x%q
  let a := x/q
  have ht : t<q := Nat.mod_lt _ qp
  have eq : t+q*a=x := Nat.mod_add_div _ _
  let F := fun k => t+q*k
  have inj : Function.Injective F := fun _ _ h => Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel h)
  have sub : (block (cube j) a\row A q t).image F⊆scaledBlock q (cube j) x\A := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    obtain ⟨here,missing⟩ := mem_sdiff.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp here
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hi,?_⟩,?_⟩
    · dsimp [F]
      rw [Nat.mul_add,←Nat.add_assoc,eq]
    · exact fun h => missing ((row_iff ht).mpr h)
  have few := (card_le_card sub).trans small
  rw [card_image_of_injective _ inj] at few
  have origin : a∈centers (row A q t) N j h :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self x q).trans_lt xn),few⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp zx
  have same : F (a+v)=x+q*v := by dsimp [F]; rw [Nat.mul_add,←Nat.add_assoc,eq]
  apply mem_biUnion.mpr
  refine ⟨t,mem_range.mpr ht,mem_image.mpr ⟨a+v,mem_inter.mpr ⟨(row_iff ht).mpr ?_,?_⟩,same⟩⟩
  · change F (a+v)∈A
    rwa [same]
  · exact mem_biUnion.mpr ⟨a,origin,mem_image_of_mem _ hv⟩

private lemma finite {A : Finset ℕ} {N q : ℕ} (fit : A⊆range N) (free : APFree 3 A) (qp : 0<q)
    (l t s h : ℕ) (depth : s≤l+t) (split : 2*h≤2^t) : ∃c : ℕ,
    (nearPopulation A N q (l+t) h).card≤core A q s+c*(2^s*h) ∧ c*r 3 (diameter l+1)≤2*r 3 N := by
  let C := fun u => (centers (row A q u) N (l+t) h).card
  let c := ∑u∈range q,C u
  refine ⟨c,?_,?_⟩
  · rw [nearPopulation,assemble_card qp,core,show c=∑u∈range q,C u from rfl,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have count := occupied_bound (row A q u) N (l+t) s h depth
    exact count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) _)
  · have count := sum_le_sum (s:=range q) fun u _ => centers_count (row A q u) N l t h
    rw [←mul_sum,←mul_sum] at count
    change (2^t-h)*c≤2^t*(∑u∈range q,(starts (row A q u) (cube l)).card) at count
    have mult : c≤2*(∑u∈range q,(starts (row A q u) (cube l)).card) := by
      apply Nat.le_of_mul_le_mul_left (c:=2^t) _ (pow_pos (by decide) _)
      have ba : 2^t≤2*(2^t-h) := by omega
      nlinarith only [count,Nat.mul_le_mul_right c ba]
    have bd := Nat.mul_le_mul_right (r 3 (diameter l+1)) mult
    rw [Nat.mul_assoc] at bd
    exact bd.trans (Nat.mul_le_mul_left 2 (joint_centers fit free qp l))

/-- An entire family of dilations can be chosen after observing the cap.
At depth (u+v)i+1 each cube may miss 2^(ui) leaves, and there may be
2^(bi) different dilations of arbitrary size. -/
theorem family (b u v w : ℕ) (smallCore : 2^(b+w)<3^w) (fewHoles : 2^(b+w+u)<3^v)
    (depth : w≤u+v) (ε : ℝ) (ep : 0<ε) : ∀ᶠ i : ℕ in atTop, ∀ {N : ℕ} {A Q : Finset ℕ},
    A⊆range N → APFree 3 A → (∀q∈Q,0<q) → Q.card≤2^(b*i) →
    ((Q.biUnion (fun q => nearPopulation A N q ((u+v)*i+1) (2^(u*i)))).card:ℝ)≤ε*r 3 N := by
  classical
  have first := gap_ratio (b+w) w smallCore (δ:=ε/2) (by positivity)
  have other := gap_ratio (b+w+u) v fewHoles (δ:=ε/4) (by positivity)
  filter_upwards [first,other] with i coreScale holeScale
  intro N A Q fit free positive few
  let B := 2^(b*i)
  let s := w*i
  let h := 2^(u*i)
  let level := (u+v)*i+1
  let X := fun q => (nearPopulation A N q level h).card
  have sSmall : (B:ℝ)*2^s≤(ε/2)*r 3 (diameter s+1) := by
    change ((2^(b*i):ℕ):ℝ)*2^(w*i)≤_
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,add_mul,pow_add] using coreScale
  have hSmall : (B:ℝ)*2^s*h≤(ε/4)*r 3 (diameter (v*i)+1) := by
    change ((2^(b*i):ℕ):ℝ)*2^(w*i)*((2^(u*i):ℕ):ℝ)≤_
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,add_mul,pow_add] using holeScale
  have sqp : 0<(r 3 (diameter s+1):ℝ) := by
    by_contra! c
    have pos : 0<(B:ℝ)*2^s := by dsimp [B]; positivity
    nlinarith only [sSmall,pos,mul_nonpos_of_nonneg_of_nonpos (le_of_lt (half_pos ep)) c]
  have per (q : ℕ) (qp : 0<q) : (B:ℝ)*X q≤ε*r 3 N := by
    have lev : level=v*i+(u*i+1) := by dsimp [level]; ring
    have dep : s≤v*i+(u*i+1) := by have := Nat.mul_le_mul_right i depth; dsimp [s]; rw [add_mul] at this; omega
    obtain ⟨c,localBound,centBound⟩ := finite fit free qp (v*i) (u*i+1) s h dep
      (by dsimp [h]; rw [pow_succ'])
    have loc : (X q:ℝ)≤core A q s+(c:ℝ)*(2^s*h) := by
      change ((nearPopulation A N q level h).card:ℝ)≤_
      rw [lev]
      exact_mod_cast localBound
    have center : (c:ℝ)*r 3 (diameter (v*i)+1)≤2*r 3 N := by exact_mod_cast centBound
    have coreE : ((core A q s):ℝ)*r 3 (diameter s+1)≤2^s*r 3 N := by exact_mod_cast core_bound fit free qp s
    have Bp : 0≤(B:ℝ) := Nat.cast_nonneg _
    have cc : (B:ℝ)*core A q s≤(ε/2)*r 3 N := by
      apply le_of_mul_le_mul_right (a:= (r 3 (diameter s+1):ℝ)) _ sqp
      nlinarith only [mul_le_mul_of_nonneg_left coreE Bp,mul_le_mul_of_nonneg_right sSmall (Nat.cast_nonneg (r 3 N))]
    nlinarith only [cc,mul_le_mul_of_nonneg_left loc Bp,
      mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg c),mul_le_mul_of_nonneg_left center ((by positivity) : 0≤ε/4)]
  by_cases non : Q.Nonempty
  · obtain ⟨q,mem,big⟩ := exists_max_image Q X non
    have many : (Q.biUnion (fun t => nearPopulation A N t level h)).card≤B*X q := calc
      _ ≤ ∑t∈Q,X t := card_biUnion_le
      _ ≤ ∑_t∈Q,X q := sum_le_sum big
      _ = Q.card*X q := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ few
    have broad : ((Q.biUnion (fun t => nearPopulation A N t level h)).card:ℝ)≤(B:ℝ)*X q := by exact_mod_cast many
    exact broad.trans (per q (positive q mem))
  · simp [not_nonempty_iff_eq_empty.mp non,mul_nonneg ep.le]

/-- One concrete schedule allows 2^i arbitrary dilations and 2^(3i) holes
in each translate of the depth-(7i+1) ternary cube. -/
theorem example_schedule (ε : ℝ) (ep : 0<ε) : ∀ᶠ i : ℕ in atTop, ∀ {N : ℕ} {A Q : Finset ℕ},
    A⊆range N → APFree 3 A → (∀q∈Q,0<q) → Q.card≤2^i →
    ((Q.biUnion (fun q => nearPopulation A N q (7*i+1) (2^(3*i)))).card:ℝ)≤ε*r 3 N := by
  simpa only [one_mul] using family 1 3 4 2 (by decide) (by decide) (by decide) ε ep

private theorem viable {A : Finset ℕ} {N x q j h : ℕ} (fit : A⊆range N) (qp : 0<q)
    (few : (scaledBlock q (cube (j+1)) x\A).card≤h) (many : h<2^j) : q*3^j<N := by
  by_contra! past
  let F := fun a => x+q*(3^j+a)
  have co : (cube j).image F⊆scaledBlock q (cube (j+1)) x\A := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem (3^j+·) ha)),?_⟩
    intro isIn
    have z := mem_range.mp (fit isIn)
    dsimp [F] at z
    have le := Nat.mul_le_mul_left q (Nat.le_add_right (3^j) a)
    omega
  have bound := (card_le_card co).trans few
  have inj : Function.Injective F := by
    intro a b eq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel eq))
  rw [card_image_of_injective _ inj,cube_card] at bound
  omega

/-- With no prescribed list of directions, for every N≤2^i 3^(7i), the
same small erasure contains every occupied translate at every positive
dilation. A translate may have up to 2^(3i) missing vertices. -/
theorem all_dilations (ε : ℝ) (ep : 0<ε) : ∀ᶠ i : ℕ in atTop, ∀ {N : ℕ} {A : Finset ℕ},
    N≤2^i*3^(7*i) → A⊆range N → APFree 3 A → ∃E⊆A,(E.card:ℝ)≤ε*r 3 N ∧
      ∀ {x q : ℕ}, 0<q → (scaledBlock q (cube (7*i+1)) x\A).card≤2^(3*i) →
        A∩scaledBlock q (cube (7*i+1)) x⊆E := by
  classical
  filter_upwards [example_schedule ε ep,eventually_ge_atTop 1] with i erase ip
  intro N A scale fit free
  let Q := Icc 1 (2^i)
  let V := Q.biUnion fun q => nearPopulation A N q (7*i+1) (2^(3*i))
  have posQ : ∀q∈Q,0<q := fun q h => (mem_Icc.mp h).1
  have nq : Q.card≤2^i := by simp [Q,Nat.card_Icc]
  have size := erase fit free posQ nq
  refine ⟨A∩V,inter_subset_left,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans size
  · intro x q qp near z hz
    obtain ⟨zA,zB⟩ := mem_inter.mp hz
    obtain ⟨a,ha,eq⟩ := mem_image.mp zB
    have xn : x<N := (show x≤z by omega).trans_lt (mem_range.mp (fit zA))
    have powlt : 2^(3*i)<2^(7*i) := Nat.pow_lt_pow_right (by decide) (by omega)
    have bnd := (viable fit qp near powlt).trans_le scale
    have qt : q≤2^i := by
      apply Nat.le_of_mul_le_mul_right (c:=3^(7*i)) _ (pow_pos (by decide) _)
      exact bnd.le
    exact mem_inter.mpr ⟨zA,mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨qp,qt⟩,contains qp xn near zA zB⟩⟩

end Erdos142DilatedFamilies
