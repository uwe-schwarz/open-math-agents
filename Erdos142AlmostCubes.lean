import Erdos142CantorPruning

/-! Simultaneous removal of the entire occupied population of incomplete
translates of a ternary digit cube. Its origin may itself be missing. -/
namespace Erdos142AlmostCubes
open Finset Erdos142General Erdos142CantorPruning
open scoped Classical

def centers (A : Finset ℕ) (N j h : ℕ) :=
  (range N).filter fun x => (block (cube j) x \ A).card ≤ h

def occupied (A : Finset ℕ) (N j h : ℕ) :=
  A ∩ (centers A N j h).biUnion (block (cube j))

private lemma concatenate (l t : ℕ) {a b : ℕ} (ha : a∈cube l) (hb : b∈cube t) :
    3^l*b+a∈cube (l+t) := by
  induction t generalizing b with
  | zero =>
    have z : b=0 := by simpa [cube] using hb
    simpa [z] using ha
  | succ t ih =>
    change _∈cube (l+t) ∪ block (cube (l+t)) (3^(l+t))
    rcases mem_union.mp hb with old|more
    · exact mem_union_left _ (ih old)
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp more
      exact mem_union_right _ (mem_image.mpr ⟨3^l*v+a,ih hv,by rw [pow_add]; ring⟩)

private lemma branches {A : Finset ℕ} (x l t : ℕ) :
    ((cube t).filter (fun v => ¬block (cube l) (x+3^l*v)⊆A)).card ≤
      (block (cube (l+t)) x \ A).card := by
  let I := (cube t).filter (fun v => ¬block (cube l) (x+3^l*v)⊆A)
  let miss v := block (cube l) (x+3^l*v) \ A
  have dis : (↑I : Set ℕ).PairwiseDisjoint miss := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro y hy jy
    obtain ⟨a,ha,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    obtain ⟨b,hb,e'⟩ := mem_image.mp (mem_sdiff.mp jy).1
    have al := (digit_span l).2.2 _ ha
    have bl := (digit_span l).2.2 _ hb
    have width := diameter_eq l
    have eqn : 3^l*i+a=3^l*j+b := by omega
    have divides := congrArg (·/3^l) eqn
    apply ne
    simpa only [Nat.mul_add_div (pow_pos (by decide : 0<3) l),Nat.div_eq_of_lt (show a<3^l by omega),
      Nat.div_eq_of_lt (show b<3^l by omega),Nat.add_zero] using divides
  have all : I.biUnion miss⊆block (cube (l+t)) x \ A := by
    intro y hy
    obtain ⟨b,hb,here⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,e⟩ := mem_image.mp (mem_sdiff.mp here).1
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,concatenate l t ha (mem_filter.mp hb).1,by omega⟩,(mem_sdiff.mp here).2⟩
  calc I.card = ∑_v∈I,1 := by simp
       _ ≤ ∑v∈I,(miss v).card := sum_le_sum (fun v hv => card_pos.mpr
         (sdiff_nonempty.mpr (mem_filter.mp hv).2))
       _ = (I.biUnion miss).card := (card_biUnion dis).symm
       _ ≤ _ := card_le_card all

/-- The number of centers of cubes with at most h holes is controlled by
averaging their intact lower subcubes over all high-digit words. -/
theorem centers_count (A : Finset ℕ) (N l t h : ℕ) :
    (2^t-h)*(centers A N (l+t) h).card≤2^t*(starts A (cube l)).card := by
  classical
  let C := centers A N (l+t) h
  let good (x v : ℕ) := block (cube l) (x+3^l*v)⊆A
  have one (x : ℕ) (hx : x∈C) : 2^t-h≤((cube t).filter (good x)).card := by
    have bad := (branches (A:=A) x l t).trans ((mem_filter.mp hx).2)
    have split := card_filter_add_card_filter_not (s:=cube t) (good x)
    change ((cube t).filter fun v => ¬good x v).card≤h at bad
    rw [cube_card] at split
    omega
  have two (v : ℕ) : (C.filter (fun x => good x v)).card≤(starts A (cube l)).card := by
    let F := C.filter (fun x => good x v)
    have maps : F.image (·+3^l*v)⊆starts A (cube l) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have yes := (mem_filter.mp hx).2
      have origin := yes (mem_image_of_mem (x+3^l*v+·) (digit_span l).1)
      exact mem_filter.mpr ⟨by simpa using origin,yes⟩
    exact (card_image_of_injective F (add_left_injective (3^l*v))).symm.le.trans (card_le_card maps)
  have count : (2^t-h)*C.card≤2^t*(starts A (cube l)).card := calc
    _ = ∑_x∈C,(2^t-h) := by simp [mul_comm]
    _ ≤ ∑x∈C, ((cube t).filter (good x)).card := sum_le_sum one
    _ = ∑x∈C,∑v∈cube t,(if good x v then 1 else 0 : ℕ) := by simp
    _ = ∑v∈cube t,∑x∈C,(if good x v then 1 else 0 : ℕ) := sum_comm
    _ = ∑v∈cube t, (C.filter (fun x => good x v)).card := by simp
    _ ≤ ∑_v∈cube t,(starts A (cube l)).card := sum_le_sum (fun v _ => two v)
    _ = _ := by simp [cube_card]
  exact count

theorem centers_bound {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (l t h : ℕ) : (2^t-h)*(centers A N (l+t) h).card*r 3 (diameter l+1) ≤ 2^t*r 3 N := by
  calc _ ≤ (2^t*(starts A (cube l)).card)*r 3 (diameter l+1) := Nat.mul_le_mul_right _ (centers_count A N l t h)
       _ = 2^t*((starts A (cube l)).card*r 3 (diameter l+1)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (starts_cost fit free l)

/-- Outside the population of complete s-level cubes, the union of all
near-copies contributes at most h(2^s−1) sites per possible center. -/
theorem occupied_bound (A : Finset ℕ) (N j s h : ℕ) (hs : s≤j) :
    (occupied A N j h).card ≤ (population A (cube s)).card+
      (centers A N j h).card*((2^s-1)*h) := by
  let C := centers A N j h
  let P := population A (cube s)
  let rest (x : ℕ) := block (cube j) x ∩ (A\P)
  have cover : occupied A N j h⊆P ∪ C.biUnion rest := by
    intro z hz
    by_cases e : z∈P
    · exact mem_union_left _ e
    · obtain ⟨a,ha,zx⟩ := mem_biUnion.mp (mem_inter.mp hz).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨zx,mem_sdiff.mpr ⟨(mem_inter.mp hz).1,e⟩⟩⟩)
  have per (x : ℕ) (hx : x∈C) : (rest x).card≤(2^s-1)*h := by
    have h := puncture A s (j-s) x
    rw [Nat.add_sub_of_le hs] at h
    exact h.trans (Nat.mul_le_mul_left _ (mem_filter.mp hx).2)
  calc _ ≤ _ := (card_le_card cover).trans (card_union_le _ _)
       _ ≤ P.card + (∑x∈C,(rest x).card) := Nat.add_le_add_left card_biUnion_le _
       _ ≤ P.card + (∑_x∈C, (2^s-1)*h) := Nat.add_le_add_left (sum_le_sum per) _
       _ = _ := by simp [C,P]

open Filter Real
open scoped Topology

/-- Any sequence of hole budgets negligible relative to the lower-level
extremal number permits erasure of the entire occupied population,
uniformly in the ambient interval and cap. -/
theorem negligible (l t h : ℕ→ℕ) (growing : Tendsto (fun i => l i+t i) atTop atTop)
    (split : ∀ᶠ i in atTop, 2*h i≤2^(t i))
    (sparse : ∀δ : ℝ, 0<δ → ∀ᶠ i in atTop, (h i:ℝ)≤δ*r 3 (diameter (l i)+1))
    (ε : ℝ) (he : 0<ε) : ∀ᶠ i : ℕ in atTop, ∀ {N : ℕ} {A : Finset ℕ},
      A⊆range N → APFree 3 A → ((occupied A N (l i+t i) (h i)).card:ℝ)≤ε*r 3 N := by
  obtain ⟨s,small⟩ := (small_cost (half_pos he)).exists
  let C := (2:ℝ)^s
  have cp : 0<C := by dsimp [C]; positivity
  filter_upwards [split,sparse (ε/(4*C)) (by positivity),growing.eventually_ge_atTop s] with i enough scale sj
  intro N A hA free
  let count := (centers A N (l i+t i) (h i)).card
  let R := r 3 (diameter (l i)+1)
  have hC := centers_bound hA free (l i) (t i) (h i)
  change (2^(t i)-h i)*count*R≤2^(t i)*r 3 N at hC
  have multiplicity : count*R≤2*r 3 N := by
    have shrink : 2^(t i)≤2*(2^(t i)-h i) := by omega
    apply Nat.le_of_mul_le_mul_left (c:=2^(t i)) _ (pow_pos (by decide) _)
    nlinarith only [Nat.mul_le_mul_right (count*R) shrink,Nat.mul_le_mul_left 2 hC]
  have card := occupied_bound A N (l i+t i) s (h i) sj
  have weakened := card.trans (Nat.add_le_add_left (Nat.mul_le_mul_left count
      (Nat.mul_le_mul_right (h i) (Nat.sub_le (2^s) 1))) _)
  have bound : ((occupied A N (l i+t i) (h i)).card:ℝ) ≤
      (population A (cube s)).card+(count:ℝ)*(C*h i) := by dsimp [C]; exact_mod_cast weakened
  change (h i:ℝ)≤ε/(4*C)*R at scale
  have weighted : C*h i≤ε/4*R := by
    have q := mul_le_mul_of_nonneg_left scale cp.le
    convert q using 1
    field_simp
  have b : (count:ℝ)*R≤2*r 3 N := by exact_mod_cast multiplicity
  nlinarith only [bound,small N A hA free,mul_le_mul_of_nonneg_left weighted (Nat.cast_nonneg count),
    mul_le_mul_of_nonneg_left b (by positivity : 0≤ε/4)]

lemma gap_ratio (u v : ℕ) (better : 2^u<3^v) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ i : ℕ in atTop, ((2^(u*i):ℕ):ℝ)≤δ*r 3 (diameter (v*i)+1) := by
  let c := (v:ℝ)*log 3
  let z := c-(u:ℝ)*log 2
  have cb : 0≤c := by dsimp [c]; positivity
  have gt : (2:ℝ)^u<3^v := by exact_mod_cast better
  have lt := log_lt_log (by positivity) gt
  rw [log_pow,log_pow] at lt
  have zp : 0<z := sub_pos.mpr lt
  have top : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (64*c/z^2),top.eventually_ge_atTop (2*log (2/δ)/z)] with i sqcut addcut
  change 64*c/z^2≤(i:ℝ) at sqcut
  change 2*log (2/δ)/z≤(i:ℝ) at addcut
  have sqc := (div_le_iff₀ (sq_pos_of_pos zp)).mp sqcut
  have addc := (div_le_iff₀ zp).mp addcut
  have sqrtcut : √((i:ℝ)*c)≤(i:ℝ)*z/8 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left sqc (Nat.cast_nonneg (α:=ℝ) i)]⟩
  have expbd : 2*(2:ℝ)^(u*i)≤δ*((3:ℝ)^(v*i)*exp (-4*√((i:ℝ)*c))) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul hd.ne' (by positivity),
      log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp]
    push_cast
    rw [log_div (by norm_num) hd.ne'] at addc
    dsimp [z,c] at sqrtcut addc ⊢
    nlinarith only [sqrtcut,addc]
  have lower := Behrend.roth_lower_bound (N:=3^(v*i))
  rw [←Erdos142BohrUpper.r_three_eq_roth] at lower
  push_cast at lower
  rw [log_pow] at lower
  push_cast at lower
  have eq : (v:ℝ)*i*log 3=i*c := by dsimp [c]; ring
  rw [eq] at lower
  have asc := r_mono 3 (show 3^(v*i)≤(diameter (v*i)+1)+(diameter (v*i)+1) by
    have := diameter_eq (v*i); omega)
  have upper := r_add_le 3 (diameter (v*i)+1) (diameter (v*i)+1) (by decide)
  have ref : (r 3 (3^(v*i)):ℝ)≤2*r 3 (diameter (v*i)+1) := by
    exact_mod_cast (show r 3 (3^(v*i))≤2*r 3 (diameter (v*i)+1) by omega)
  push_cast
  nlinarith only [expbd,mul_le_mul_of_nonneg_left (lower.trans ref) hd.le]

/-- For any u,v with 2^u<3^v, all translates missing up to 2^(u i)
leaves at depth (u+v)i+1 together contain only o(r₃(N)) occupied points. -/
theorem geometric_holes (u v : ℕ) (better : 2^u<3^v) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ i : ℕ in atTop, ∀ {N : ℕ} {A : Finset ℕ}, A⊆range N → APFree 3 A →
      ((occupied A N ((u+v)*i+1) (2^(u*i))).card:ℝ)≤ε*r 3 N := by
  have vp : 0<v := by
    by_contra! h
    have vz : v=0 := by omega
    rw [vz,pow_zero] at better
    have := Nat.one_le_pow u 2 (by decide)
    omega
  have growth : Tendsto (fun i : ℕ => v*i+(u*i+1)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun i : ℕ => i) _ tendsto_id
    intro i
    have := Nat.le_mul_of_pos_left i vp
    omega
  have work := negligible (fun i => v*i) (fun i => u*i+1) (fun i => 2^(u*i)) growth
    (Eventually.of_forall fun i => (show 2*2^(u*i)≤2^(u*i+1) by simp only [pow_succ']; exact le_rfl))
    (fun _ h => gap_ratio u v better h) ε he
  filter_upwards [work] with i bound N A fit free
  rw [show (u+v)*i+1=v*i+(u*i+1) by ring]
  exact bound fit free

end Erdos142AlmostCubes
