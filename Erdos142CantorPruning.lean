import Erdos142UnitGap
import Erdos142BohrUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Replicate an unrestricted cap on an additive basis to control the
total population of complete ternary digit cubes in any interval cap. -/
namespace Erdos142CantorPruning
open Finset Erdos142General Erdos142UnitGap

def block (M : Finset ℕ) (x : ℕ) : Finset ℕ := M.image (x+·)

def starts (A M : Finset ℕ) : Finset ℕ := A.filter (fun x => block M x⊆A)

def population (A M : Finset ℕ) : Finset ℕ := (starts A M).biUnion (block M)

private theorem hit {A M : Finset ℕ} {x a : ℕ} (hx : x∈starts A M) (ha : a∈M) : x+a∈A :=
  (mem_filter.mp hx).2 (mem_image_of_mem _ ha)

theorem separated {A M : Finset ℕ} {p : ℕ} (cap : Cap A) (hp : p∈M)
    (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) {x y : ℕ} (hx : x∈starts A M) (hy : y∈starts A M) :
    x=y ∨ x+2*p<y ∨ y+2*p<x := by
  have forward {x y : ℕ} (hx : x∈starts A M) (hy : y∈starts A M) (lt : x<y) : x+2*p<y := by
    by_contra! tight
    obtain ⟨a,ha,b,hb,e⟩ := basis (x+2*p-y) (by omega)
    have ea := cap _ (hit hx ha) _ (hit hx hp) _ (hit hy hb) (by omega)
    have eb := cap _ (hit hx hb) _ (hit hx hp) _ (hit hy ha) (by omega)
    omega
  rcases lt_trichotomy x y with h|h|h
  · exact Or.inr (Or.inl (forward hx hy h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (forward hy hx h))

theorem robust {A M : Finset ℕ} {p : ℕ} (cap : Cap A) (h0 : 0∈M) (hp : p∈M)
    (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d)
    {x y z : ℕ} (hx : x∈starts A M) (hy : y∈starts A M) (hz : z∈starts A M)
    (hl : x+z≤2*y+2*p) (hr : 2*y≤x+z+2*p) : x=y ∧ z=y := by
  have sp₁ := separated cap hp basis hx hy
  have sp₂ := separated cap hp basis hz hy
  have finish {a b c : ℕ} (ha : a∈M) (hb : b∈M) (hc : c∈M)
      (e : x+a+(z+c)=2*(y+b)) : x=y ∧ z=y := by
    have eq := cap _ (hit hx ha) _ (hit hy hb) _ (hit hz hc) e
    have := span a ha
    have := span b hb
    have := span c hc
    omega
  by_cases hs : 2*y≤x+z
  · obtain ⟨a,ha,c,hc,e⟩ := basis (2*y+2*p-(x+z)) (by omega)
    exact finish ha hp hc (by omega)
  · obtain ⟨a,ha,c,hc,e⟩ := basis (2*y-(x+z)) (by omega)
    exact finish ha h0 hc (by omega)

/-- For every additive basis M of [0,2p] contained in [0,p], the vertices
belonging to complete translates of M are at most |M| r(N)/r(p+1). -/
private theorem basis_bounds {A M : Finset ℕ} {N p : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (h0 : 0∈M) (hp : p∈M) (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) :
    (starts A M).card*r 3 (p+1)≤r 3 N ∧ (population A M).card*r 3 (p+1)≤M.card*r 3 N := by
  classical
  have cap := of_free free
  obtain ⟨U,subU,freeU,size⟩ := r_spec (by decide : 0<3) (p+1)
  let X := starts A M
  let Y := X.biUnion (block U)
  have info {w : ℕ} (hw : w∈Y) : ∃x∈X,∃u∈U,w=x+u := by
    obtain ⟨x,hx,bx⟩ := mem_biUnion.mp hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp bx
    exact ⟨x,hx,u,hu,rfl⟩
  have hu {u : ℕ} (h : u∈U) : u≤p := by have := mem_range.mp (subU h); omega
  have sym : Cap Y := by
    intro a ha b hb c hc eq
    obtain ⟨x,hx,i,hi,rfl⟩ := info ha
    obtain ⟨y,hy,j,hj,rfl⟩ := info hb
    obtain ⟨z,hz,k,hk,rfl⟩ := info hc
    have := hu hi
    have := hu hj
    have := hu hk
    obtain ⟨ex,ez⟩ := robust cap h0 hp span basis hx hy hz (by omega) (by omega)
    have := of_free freeU _ hi _ hj _ hk (by omega)
    omega
  have upper : Y.card≤r 3 N := le_r (by
    intro a ha
    obtain ⟨x,hx,u,hu',rfl⟩ := info ha
    have bound := mem_range.mp (fit (hit hx hp))
    exact mem_range.mpr (by have := hu hu'; omega)) (free_of_cap sym)
  have count : Y.card=X.card*U.card := by
    dsimp only [Y]
    rw [card_biUnion]
    · simp [block,card_image_of_injective _ (add_right_injective _)]
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨u,ua,ex⟩ := mem_image.mp ha
      obtain ⟨v,va,ey⟩ := mem_image.mp hb
      have := separated cap hp basis hx hy
      have := hu ua
      have := hu va
      omega
  have W : (population A M).card≤X.card*M.card := calc
    _ ≤ ∑ x∈X,(block M x).card := card_biUnion_le
    _ = _ := by simp [block,card_image_of_injective _ (add_right_injective _)]
  rw [count,size] at upper
  refine ⟨upper,?_⟩
  calc
    _ ≤ (X.card*M.card)*r 3 (p+1) := Nat.mul_le_mul_right _ W
    _ = M.card*(X.card*r 3 (p+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ upper

theorem basis_starts {A M : Finset ℕ} {N p : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (h0 : 0∈M) (hp : p∈M) (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) :
    (starts A M).card*r 3 (p+1)≤r 3 N := (basis_bounds fit free h0 hp span basis).1

theorem basis_population {A M : Finset ℕ} {N p : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (h0 : 0∈M) (hp : p∈M) (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) :
    (population A M).card*r 3 (p+1)≤M.card*r 3 N := (basis_bounds fit free h0 hp span basis).2

def diameter : ℕ → ℕ
  | 0 => 0
  | j+1 => diameter j+3^j

def cube : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => cube j ∪ block (cube j) (3^j)

theorem diameter_eq (j : ℕ) : 2*diameter j+1=3^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [diameter,pow_succ]; omega

theorem digit_span (j : ℕ) : 0∈cube j ∧ diameter j∈cube j ∧ ∀x∈cube j,x≤diameter j := by
  induction j with
  | zero => simp [cube,diameter]
  | succ j ih =>
    obtain ⟨zero,top,span⟩ := ih
    refine ⟨mem_union_left _ zero,mem_union_right _ ?_,?_⟩
    · change diameter j+3^j ∈ (cube j).image (3^j+·)
      exact mem_image.mpr ⟨_,top,Nat.add_comm ..⟩
    · intro x hx
      rcases mem_union.mp hx with l|r
      · exact (span _ l).trans (Nat.le_add_right ..)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp r
        change 3^j+a≤diameter j+3^j
        have := span _ ha
        omega

theorem digit_basis (j : ℕ) : ∀d≤2*diameter j, ∃a∈cube j,∃b∈cube j,a+b=d := by
  induction j with
  | zero =>
    intro d hd
    exact ⟨0,by decide,0,by decide,by simp [diameter] at hd; omega⟩
  | succ j ih =>
    intro d hd
    rw [diameter] at hd
    have eq := diameter_eq j
    have lo {a : ℕ} (h : a∈cube j) : a∈cube (j+1) := mem_union_left _ h
    have hi {a : ℕ} (h : a∈cube j) : 3^j+a∈cube (j+1) := mem_union_right _ (mem_image_of_mem _ h)
    by_cases h : d≤2*diameter j
    · obtain ⟨a,ha,b,hb,e⟩ := ih d h
      exact ⟨a,lo ha,b,lo hb,e⟩
    by_cases h' : d≤3^j+2*diameter j
    · obtain ⟨a,ha,b,hb,e⟩ := ih (d-3^j) (by omega)
      exact ⟨3^j+a,hi ha,b,lo hb,by omega⟩
    · obtain ⟨a,ha,b,hb,e⟩ := ih (d-2*3^j) (by omega)
      exact ⟨3^j+a,hi ha,3^j+b,hi hb,by omega⟩

theorem cube_card (j : ℕ) : (cube j).card=2^j := by
  induction j with
  | zero => simp [cube]
  | succ j ih =>
    have dis : Disjoint (cube j) (block (cube j) (3^j)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,ha,eq⟩ := mem_image.mp hy
      have := (digit_span j).2.2 _ hx
      have := diameter_eq j
      omega
    rw [cube,card_union_of_disjoint dis]
    simp [block,card_image_of_injective _ (add_right_injective _),ih,pow_succ]
    omega

/-- Total cost of simultaneously erasing every complete j-level cube. -/
theorem cost {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) (free : APFree 3 A) (j : ℕ) :
    (population A (cube j)).card*r 3 (diameter j+1)≤2^j*r 3 N := by
  obtain ⟨h0,hp,span⟩ := digit_span j
  simpa only [cube_card] using basis_population fit free h0 hp span (digit_basis j)

theorem starts_cost {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) (free : APFree 3 A) (j : ℕ) :
    (starts A (cube j)).card*r 3 (diameter j+1)≤r 3 N := by
  obtain ⟨h0,hp,span⟩ := digit_span j
  exact basis_starts fit free h0 hp span (digit_basis j)

theorem block_split (j x : ℕ) :
    block (cube (j+1)) x = block (cube j) x ∪ block (cube j) (x+3^j) := by
  simp [block,cube,image_union,image_image,Nat.add_assoc]

theorem block_separate (j x : ℕ) : Disjoint (block (cube j) x) (block (cube j) (x+3^j)) := by
  apply disjoint_left.mpr
  intro y hy hw
  obtain ⟨a,ha,e⟩ := mem_image.mp hy
  obtain ⟨c,hc,e'⟩ := mem_image.mp hw
  have := (digit_span j).2.2 a ha
  have := diameter_eq j
  omega

/-- After erasing all complete small cubes, each punctured larger cube retains
at most 2^j−1 vertices per hole, uniformly in its start and depth. -/
theorem puncture (A : Finset ℕ) (j t x : ℕ) :
    (block (cube (j+t)) x ∩ (A\population A (cube j))).card ≤
      (2^j-1)*(block (cube (j+t)) x\A).card := by
  induction t generalizing x with
  | zero =>
    simp only [Nat.add_zero]
    let B := block (cube j) x
    have card : B.card=2^j := by simp [B,block,card_image_of_injective _ (add_right_injective _),cube_card]
    by_cases sub : B⊆A
    · have hx : x∈starts A (cube j) := mem_filter.mpr ⟨sub
          (by simpa [B,block] using mem_image_of_mem (x+·) (digit_span j).1),sub⟩
      have e : (B∩(A\population A (cube j)))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a h
        exact (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_biUnion.mpr ⟨x,hx,(mem_inter.mp h).1⟩)
      change (B∩_).card≤_
      rw [e]
      simp
    · have miss : 0<(B\A).card := card_pos.mpr (sdiff_nonempty.mpr sub)
      have count := card_sdiff_add_card_inter B A
      have left : (B∩(A\population A (cube j))).card≤(B∩A).card :=
        card_le_card (inter_subset_inter_left sdiff_subset)
      have lim : (B∩A).card≤2^j-1 := by omega
      exact left.trans (lim.trans (Nat.le_mul_of_pos_right _ miss))
  | succ t ih =>
    rw [Nat.add_succ,block_split,union_inter_distrib_right,union_sdiff_distrib]
    rw [card_union_of_disjoint ((block_separate (j+t) x).mono sdiff_subset sdiff_subset),Nat.mul_add]
    exact (card_union_le ..).trans (Nat.add_le_add (ih x) (ih (x+3^(j+t))))

open Filter Real
open scoped Topology

/-- There is growing relative room to replace a ternary cube within its hull. -/
theorem filler_room {ε : ℝ} (he : 0<ε) :
    ∀ᶠ j : ℕ in atTop, (2:ℝ)^j≤ε*r 3 (diameter j+1) := by
  let z := log 3-log 2
  have zp : 0<z := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have jl : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [jl.eventually_ge_atTop (64*log 3/z^2),
    jl.eventually_ge_atTop (2*log (2/ε)/z)] with j sqcut addcut
  change 64*log 3/z^2≤(j:ℝ) at sqcut
  change 2*log (2/ε)/z≤(j:ℝ) at addcut
  have sqc := (div_le_iff₀ (sq_pos_of_pos zp)).mp sqcut
  have addc := (div_le_iff₀ zp).mp addcut
  have j0 : 0≤(j:ℝ) := Nat.cast_nonneg _
  have sqrtcut : √((j:ℝ)*log 3)≤ (j:ℝ)*z/8 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left sqc j0]⟩
  have exponential : 2*(2:ℝ)^j ≤ ε*((3:ℝ)^j*exp (-4*√((j:ℝ)*log 3))) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul he.ne' (by positivity),
      log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp]
    rw [log_div (by norm_num) he.ne'] at addc
    dsimp [z] at sqrtcut addc
    nlinarith
  have low := Behrend.roth_lower_bound (N:=3^j)
  rw [←Erdos142BohrUpper.r_three_eq_roth] at low
  push_cast at low
  rw [log_pow] at low
  have mono := r_mono 3 (show 3^j≤(diameter j+1)+(diameter j+1) by have := diameter_eq j; omega)
  have split := r_add_le 3 (diameter j+1) (diameter j+1) (by decide)
  have up : (r 3 (3^j):ℝ) ≤ 2*r 3 (diameter j+1) := by exact_mod_cast (show r 3 (3^j)≤2*r 3 (diameter j+1) by omega)
  nlinarith [mul_le_mul_of_nonneg_left (low.trans up) he.le]

/-- The population bound consumes a vanishing fraction of the unrestricted
maximum as the depth of the erased cubes grows. -/
theorem small_cost {ε : ℝ} (he : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (N : ℕ) (A : Finset ℕ), A⊆range N → APFree 3 A →
      ((population A (cube j)).card:ℝ) ≤ ε*r 3 N := by
  filter_upwards [filler_room he] with j obs N A fit free
  have established := cost fit free j
  have h : ((population A (cube j)).card:ℝ)*r 3 (diameter j+1) ≤ (2:ℝ)^j*r 3 N := by exact_mod_cast established
  have positive : 0<(r 3 (diameter j+1):ℝ) := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos he.le bad
    have := pow_pos (by norm_num : (0:ℝ)<2) j
    linarith
  exact le_of_mul_le_mul_right (a:=((r 3 (diameter j+1)):ℝ))
    (h.trans ((mul_le_mul_of_nonneg_right obs (Nat.cast_nonneg (r 3 N))).trans_eq (by ring))) positive

def dilatedBlock (M : Finset ℕ) (u x : ℕ) : Finset ℕ := M.image (fun i => x+u*i)

def dilatedStarts (A M : Finset ℕ) (u : ℕ) : Finset ℕ :=
  A.filter (fun x => dilatedBlock M u x⊆A)

def dilatedPopulation (A M : Finset ℕ) (u : ℕ) : Finset ℕ :=
  (dilatedStarts A M u).biUnion (dilatedBlock M u)

private theorem dilated_hit {A M : Finset ℕ} {u x i : ℕ} (hx : x∈dilatedStarts A M u)
    (hi : i∈M) : x+u*i∈A := (mem_filter.mp hx).2 (mem_image_of_mem _ hi)

private theorem unique_shift {A M : Finset ℕ} {p u : ℕ} (pu : 0<u) (cap : Cap A)
    (hp : p∈M) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d)
    {x y i j : ℕ} (hx : x∈dilatedStarts A M u) (hy : y∈dilatedStarts A M u)
    (hi : i≤p) (hj : j≤p) (e : x+u*i=y+u*j) : x=y := by
  have forward {x y i j : ℕ} (hx : x∈dilatedStarts A M u) (hy : y∈dilatedStarts A M u)
      (li : i≤p) (lj : j ≤ i) (e : x+u*i=y+u*j) : x=y := by
    obtain ⟨a,ha,c,hc,eq⟩ := basis (2*p-(i-j)) (by omega)
    have bal : a+c+i=2*p+j := by omega
    have mul := congrArg (u*·) bal
    have ae := cap _ (dilated_hit hx ha) _ (dilated_hit hx hp) _ (dilated_hit hy hc) (by nlinarith)
    have ce := cap _ (dilated_hit hx hc) _ (dilated_hit hx hp) _ (dilated_hit hy ha) (by nlinarith)
    have ap := Nat.eq_of_mul_eq_mul_left pu (Nat.add_left_cancel ae)
    have cp := Nat.eq_of_mul_eq_mul_left pu (Nat.add_left_cancel ce)
    have ij : i=j := by omega
    simpa only [ij,Nat.add_right_cancel_iff] using e
  rcases le_total i j with h|h
  · exact (forward hy hx hj h e.symm).symm
  · exact forward hx hy hi h e

/-- Replacement works across *all* residue rows simultaneously: when a
progression appears in the replacement, its center defect is automatically
a multiple of the chosen direction. The same-direction cost is independent
of the size of the direction. -/
theorem dilated_replacement {A M U : Finset ℕ} {p N u : ℕ}
    (pu : 0<u) (fit : A⊆range N) (free : APFree 3 A) (h0 : 0∈M) (hp : p∈M)
    (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) (sub : U⊆range (p+1))
    (ucap : APFree 3 U) :
    let X := dilatedStarts A M u
    let Y := X.biUnion (dilatedBlock U u)
    Y⊆range N ∧ APFree 3 Y ∧ Y.card=X.card*U.card := by
  classical
  let X := dilatedStarts A M u
  let Y := X.biUnion (dilatedBlock U u)
  have cap := of_free free
  have info {w : ℕ} (hw : w∈Y) : ∃x∈X,∃i∈U,w=x+u*i := by
    obtain ⟨x,hx,bx⟩ := mem_biUnion.mp hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp bx
    exact ⟨x,hx,i,hi,rfl⟩
  have ub {i : ℕ} (hi : i∈U) : i≤p := by have := mem_range.mp (sub hi); omega
  change Y⊆range N ∧ APFree 3 Y ∧ Y.card=X.card*U.card
  refine ⟨?_,free_of_cap ?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,i,hi,rfl⟩ := info hw
    exact mem_range.mpr ((Nat.add_le_add_left (Nat.mul_le_mul_left u (ub hi)) x).trans_lt
      (mem_range.mp (fit (dilated_hit hx hp))))
  · intro a ha b hb c hc eq
    obtain ⟨x,hx,i,hi,rfl⟩ := info ha
    obtain ⟨y,hy,j,hj,rfl⟩ := info hb
    obtain ⟨z,hz,k,hk,rfl⟩ := info hc
    have limI := ub hi
    have limJ := ub hj
    have limK := ub hk
    have existsM : ∃l∈M,∃m∈M,∃n∈M,l+n+2*j=i+k+2*m := by
      by_cases small : i+k≤2*j
      · obtain ⟨l,hl,n,hn,e⟩ := basis (i+k+2*p-2*j) (by omega)
        exact ⟨l,hl,p,hp,n,hn,by omega⟩
      · obtain ⟨l,hl,n,hn,e⟩ := basis (i+k-2*j) (by omega)
        exact ⟨l,hl,0,h0,n,hn,by omega⟩
    obtain ⟨l,hl,m,hm,n,hn,em⟩ := existsM
    have mul := congrArg (u*·) em
    have exactAP : x+u*l+(z+u*n)=2*(y+u*m) := by nlinarith
    have ab := cap _ (dilated_hit hx hl) _ (dilated_hit hy hm) _ (dilated_hit hz hn) exactAP
    have cb : z+u*n=y+u*m := by omega
    have ex := unique_shift pu cap hp basis hx hy (span _ hl) (span _ hm) ab
    have ez := unique_shift pu cap hp basis hz hy (span _ hn) (span _ hm) cb
    have arg : u*(i+k)=u*(2*j) := by nlinarith
    have ij := of_free ucap _ hi _ hj _ hk (Nat.eq_of_mul_eq_mul_left pu arg)
    simp [ex,ij]
  · dsimp only [Y]
    rw [card_biUnion]
    · have inj (x : ℕ) : Function.Injective (fun i => x+u*i) := fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left pu (Nat.add_left_cancel h)
      simp [dilatedBlock,card_image_of_injective _ (inj _)]
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro w hw hw'
      obtain ⟨i,hi,e⟩ := mem_image.mp hw
      obtain ⟨j,hj,e'⟩ := mem_image.mp hw'
      exact ne (unique_shift pu cap hp basis hx hy (ub hi) (ub hj) (e.trans e'.symm))

/-- A direction-uniform population bound for complete dilates of an additive
basis; neither the denominator nor the right-hand side depends on u. -/
theorem dilated_basis_cost {A M : Finset ℕ} {p N u : ℕ} (pu : 0<u)
    (fit : A⊆range N) (free : APFree 3 A) (h0 : 0∈M) (hp : p∈M)
    (span : ∀a∈M,a≤p) (basis : ∀d≤2*p, ∃a∈M,∃b∈M,a+b=d) :
    (dilatedPopulation A M u).card*r 3 (p+1)≤M.card*r 3 N := by
  obtain ⟨U,sub,ufree,size⟩ := r_spec (by decide : 0<3) (p+1)
  obtain ⟨fitY,freeY,count⟩ := dilated_replacement pu fit free h0 hp span basis sub ufree
  have out := le_r fitY freeY
  rw [count,size] at out
  have pop : (dilatedPopulation A M u).card≤(dilatedStarts A M u).card*M.card := calc
    _ ≤ ∑x∈dilatedStarts A M u,(dilatedBlock M u x).card := card_biUnion_le
    _ ≤ ∑_x∈dilatedStarts A M u,M.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp
  calc
    _ ≤ ((dilatedStarts A M u).card*M.card)*r 3 (p+1) := Nat.mul_le_mul_right _ pop
    _ = M.card*((dilatedStarts A M u).card*r 3 (p+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ out

/-- Uniform simultaneous cost over an arbitrary finite list of positive
directions, with no size limitation on the directions themselves. -/
theorem direction_cost {A F : Finset ℕ} {N : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (pos : ∀u∈F,0<u) (j : ℕ) :
    (F.biUnion (dilatedPopulation A (cube j))).card*r 3 (diameter j+1)
      ≤ F.card*2^j*r 3 N := by
  have h0 := (digit_span j).1
  have hp := (digit_span j).2.1
  have span := (digit_span j).2.2
  calc
    _ ≤ (∑u∈F,(dilatedPopulation A (cube j) u).card)*r 3 (diameter j+1) :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑u∈F,(dilatedPopulation A (cube j) u).card*r 3 (diameter j+1) := sum_mul ..
    _ ≤ ∑_u∈F,2^j*r 3 N := sum_le_sum (fun u hu => by
      simpa only [cube_card] using dilated_basis_cost (pos u hu) fit free h0 hp span (digit_basis j))
    _ = _ := by simp [Nat.mul_assoc]

end Erdos142CantorPruning
