import Erdos142CantorPruning

/-! Near-perfect matchings at successive ternary differences force complete
ternary cubes, and so cannot persist in near-extremal interval caps. -/
namespace Erdos142CantorMatchings
open Finset Erdos142UnitGap Erdos142General Erdos142CantorPruning
open scoped Classical

private lemma overlap {M : Finset ℕ} (cap : Cap M) {x y : ℕ} (ne : x≠y) :
    2*(block M x∩block M y).card≤M.card := by
  have forward (a b : ℕ) (lt : a<b) : 2*(block M a∩block M b).card≤M.card := by
    let d:=b-a
    have dp : 0<d := by dsimp [d]; omega
    have fit : block M a∩block M b⊆(pairs M d).image (b+·) := by
      intro z hz
      obtain ⟨u,hu,ue⟩ := mem_image.mp (mem_inter.mp hz).1
      obtain ⟨v,hv,ve⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,(show v+d=u by dsimp [d]; omega) ▸ hu⟩,ve⟩
    have bound := (card_le_card fit).trans card_image_le
    exact (Nat.mul_le_mul_left 2 bound).trans ((covered_card cap dp).symm.le.trans (card_le_card (covered_sub M d)))
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact forward x y lt
  · simpa only [inter_comm] using forward y x lt

private def Contact (x p d y : ℕ) (forward : Bool) : Prop :=
  if forward then x+d≤y+p ∧ y≤x+d+p else y+d≤x+p ∧ x≤y+d+p

private def Neighbor (w : ℕ) (Y : Finset ℕ) (d : ℕ) (forward : Bool) : Prop :=
  if forward then w+d∈Y else ∃v∈Y,v+d=w

private lemma contact_unique {A M : Finset ℕ} {p x y z d : ℕ} (cap : Cap A)
    (zero : 0∈M) (top : p∈M) (span : ∀a∈M,a≤p) (basis : ∀e≤2*p, ∃a∈M,∃b∈M,a+b=e)
    (hx : x∈starts A M) (hy : y∈starts A M) (hz : z∈starts A M) (large : p<d)
    {f g : Bool} (c₁ : Contact x p d y f) (c₂ : Contact x p d z g) : y=z ∧ f=g := by
  have sep := separated cap top basis hy hz
  cases f <;> cases g <;> simp only [Contact,ite_true,ite_false,Bool.false_eq_true] at c₁ c₂
  · exact ⟨by omega,rfl⟩
  · have := robust cap zero top span basis hy hx hz (by omega) (by omega)
    omega
  · have := robust cap zero top span basis hy hx hz (by omega) (by omega)
    omega
  · exact ⟨by omega,rfl⟩

private lemma partner {A M : Finset ℕ} {p x d w : ℕ} (span : ∀a∈M,a≤p)
    (here : w∈block M x) (matched : w∈covered (population A M) d) :
    ∃ y∈starts A M, ∃ f : Bool, Contact x p d y f ∧ Neighbor w (block M y) d f := by
  obtain ⟨u,hu,ue⟩ := mem_image.mp here
  have ub := span _ hu
  obtain ⟨c,hc,atc|atc⟩ := covered_iff.mp matched
  · obtain ⟨y,hy,other⟩ := mem_biUnion.mp (mem_filter.mp hc).2
    obtain ⟨v,hv,ve⟩ := mem_image.mp other
    have vb := span _ hv
    exact ⟨y,hy,true,by change _ ∧ _; omega,by simpa [Neighbor,atc] using other⟩
  · obtain ⟨y,hy,other⟩ := mem_biUnion.mp (mem_filter.mp hc).1
    obtain ⟨v,hv,ve⟩ := mem_image.mp other
    have vb := span _ hv
    exact ⟨y,hy,false,by change _ ∧ _; omega,by exact ⟨c,other,atc.symm⟩⟩

/-- A complete translated additive basis that has no aligned partner at d
has at most half of its sites matched at d inside the exact-copy population. -/
theorem unmatched_block {A M : Finset ℕ} {p x d : ℕ} (cap : Cap A)
    (zero : 0∈M) (top : p∈M) (span : ∀a∈M,a≤p) (basis : ∀e≤2*p, ∃a∈M,∃b∈M,a+b=e)
    (hx : x∈starts A M) (large : p<d) (isolated : ∀y∈starts A M, x+d≠y ∧ y+d≠x) :
    (block M x).card ≤ 2*(block M x \ covered (population A M) d).card := by
  classical
  let L := block M x ∩ covered (population A M) d
  have cm : Cap M := by
    intro a ha b hb c hc mid
    have add {i} (hi : i∈M) : x+i∈A := (mem_filter.mp hx).2 (mem_image_of_mem _ hi)
    have := cap _ (add ha) _ (add hb) _ (add hc) (by omega)
    omega
  have half : 2*L.card≤M.card := by
    by_cases non : L.Nonempty
    · obtain ⟨z,hz⟩ := non
      obtain ⟨y,hy,f,con,_⟩ := partner span (mem_inter.mp hz).1 (mem_inter.mp hz).2
      have same {w} (hw : w∈L) : Neighbor w (block M y) d f := by
        obtain ⟨a,ha,g,c,n⟩ := partner span (mem_inter.mp hw).1 (mem_inter.mp hw).2
        obtain ⟨rfl,rfl⟩ := contact_unique cap zero top span basis hx hy ha large con c
        exact n
      rcases f with _|_
      · have incl : L⊆block M x ∩ block M (y+d) := by
          intro w hw
          obtain ⟨z,hz,e⟩ := same hw
          obtain ⟨a,ha,ae⟩ := mem_image.mp hz
          exact mem_inter.mpr ⟨(mem_inter.mp hw).1,mem_image.mpr ⟨a,ha,by omega⟩⟩
        exact (Nat.mul_le_mul_left 2 (card_le_card incl)).trans (overlap cm (isolated y hy).2.symm)
      · have incl : L.image (·+d)⊆block M (x+d) ∩ block M y := by
          intro w hw
          obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
          obtain ⟨a,ha,ae⟩ := mem_image.mp (mem_inter.mp hz).1
          exact mem_inter.mpr ⟨mem_image.mpr ⟨a,ha,by omega⟩,same hz⟩
        have sz := card_le_card incl
        rw [card_image_of_injective _ (add_left_injective _)] at sz
        exact (Nat.mul_le_mul_left 2 sz).trans (overlap cm (isolated y hy).1)
    · simp [not_nonempty_iff_eq_empty.mp non]
  have sizes := card_sdiff_add_card_inter (block M x) (covered (population A M) d)
  have eq : (block M x).card=M.card := card_image_of_injective _ (add_right_injective x)
  change 2*(block M x∩covered (population A M) d).card≤M.card at half
  omega

/-- Sites lying outside every complete cube of the given depth. -/
def outside (A : Finset ℕ) (j : ℕ) : ℕ := (A \ population A (cube j)).card

/-- Sites that belong to no pair at the given difference. -/
def unmatched (A : Finset ℕ) (d : ℕ) : ℕ := (A \ covered A d).card

private lemma pop_sub (A M : Finset ℕ) : population A M⊆A := by
  intro z hz
  obtain ⟨x,hx,w⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hx).2 w

private lemma loss (A : Finset ℕ) (cap : Cap A) (j : ℕ) :
    (population A (cube j) \ population A (cube (j+1))).card≤2*unmatched (population A (cube j)) (3^j) := by
  classical
  let M := cube j
  let C := starts A M
  let W := population A M
  let d := 3^j
  let U := C.filter fun x => ∀y∈C, x+d≠y ∧ y+d≠x
  let F (x : ℕ) := block M x \ covered W d
  obtain ⟨zero,top,span⟩ := digit_span j
  have basis := digit_basis j
  have large : diameter j<d := by dsimp [d]; have := diameter_eq j; omega
  have aligned {x : ℕ} (hx : x∈C) (hy : x+d∈C) : x∈starts A (cube (j+1)) := by
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hx).1,?_⟩
    rw [block_split]
    exact union_subset (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have sub : (W \ population A (cube (j+1)))⊆U.biUnion (block M) := by
    intro z hz
    obtain ⟨hw,out⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,site⟩ := mem_biUnion.mp hw
    apply mem_biUnion.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,site⟩
    intro y hy
    constructor
    · intro eq
      have parent := aligned hx (eq ▸ hy)
      apply out
      exact mem_biUnion.mpr ⟨x,parent,by rw [block_split]; exact mem_union_left _ site⟩
    · intro eq
      have parent := aligned hy (eq ▸ hx)
      apply out
      exact mem_biUnion.mpr ⟨y,parent,by rw [block_split]; exact mem_union_right _ (eq ▸ site)⟩
  have once : (U : Set ℕ).PairwiseDisjoint F := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨u,hu,eq⟩ := mem_image.mp (mem_sdiff.mp a).1
    obtain ⟨v,hv,eq'⟩ := mem_image.mp (mem_sdiff.mp b).1
    have := span _ hu
    have := span _ hv
    have sep := separated cap top basis (mem_filter.mp hx).1 (mem_filter.mp hy).1
    omega
  have rest : U.biUnion F⊆W \ covered W d := by
    intro z hz
    obtain ⟨x,hx,hr⟩ := mem_biUnion.mp hz
    obtain ⟨here,out⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,here⟩,out⟩
  calc
    _ ≤ (U.biUnion (block M)).card := card_le_card sub
    _ ≤ ∑x∈U,(block M x).card := card_biUnion_le
    _ ≤ ∑x∈U,2*(F x).card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨h,iso⟩ := mem_filter.mp hx
      exact unmatched_block cap zero top span basis h large iso
    _ = 2*(U.biUnion F).card := by rw [card_biUnion once,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_card rest)

/-- One step of the ternary rigidity recursion. -/
theorem recurrence {A : Finset ℕ} (cap : Cap A) (j : ℕ) :
    outside A (j+1) ≤ 3*outside A j+2*unmatched A (3^j) := by
  let W := population A (cube j)
  let V := population A (cube (j+1))
  let d := 3^j
  have hd : 0<d := pow_pos (by decide) _
  have sub := pop_sub A (cube j)
  have capW : Cap W := fun a ha b hb c hc => cap _ (sub ha) _ (sub hb) _ (sub hc)
  have rest (S : Finset ℕ) (good : Cap S) : unmatched S d+2*(pairs S d).card=S.card := by
    rw [unmatched,←covered_card good hd]
    exact card_sdiff_add_card_eq_card (covered_sub S d)
  have cut : unmatched W d ≤ unmatched A d+outside A j := by
    have eq : outside A j+W.card=A.card := card_sdiff_add_card_eq_card sub
    have del := delete_pairs (P:=W) cap hd
    have r₁ := rest W capW
    have r₂ := rest A cap
    change (pairs A d).card≤(pairs W d).card+outside A j at del
    omega
  have inc : A\V ⊆ (A\W) ∪ (W\V) := by
    intro z hz
    obtain ⟨ha,hv⟩ := mem_sdiff.mp hz
    by_cases hw : z∈W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hv⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hw⟩)
  have step := (card_le_card inc).trans (card_union_le _ _)
  change outside A (j+1) ≤ outside A j+(W\V).card at step
  have defects := loss A cap j
  change (W\V).card≤2*unmatched W d at defects
  change outside A (j+1)≤3*outside A j+2*unmatched A d
  omega

theorem initial (A : Finset ℕ) : outside A 0=0 := by
  classical
  simp [outside,population,starts,cube,block]
  intro x hx
  exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨0,by simp,by simp⟩⟩

/-- Uniformly small matching defects force most of a cap into complete cubes. -/
theorem ladder {A : Finset ℕ} (cap : Cap A) (j T : ℕ)
    (good : ∀i<j, unmatched A (3^i)≤T) : outside A j+T≤3^j*T := by
  induction j with
  | zero => simp [initial]
  | succ j ih =>
    have prev := ih (fun i hi => good i (by omega))
    have next := recurrence cap j
    have localBound := good j (by omega)
    rw [pow_succ']
    nlinarith only [prev,next,localBound]

open Filter in
/-- A near-maximizer has a positive proportion of unmatched sites at one of
a fixed, finite set of consecutive ternary differences. -/
theorem near_extremal_gap : ∃j : ℕ, 0<j ∧ ∀ {N : ℕ} {A : Finset ℕ}, A⊆range N →
    APFree 3 A → r 3 N≤2*A.card → ∃i<j,A.card≤2*3^j*unmatched A (3^i) := by
  classical
  obtain ⟨j,small,jb⟩ := ((small_cost (show (0:ℝ)<1/4 by norm_num)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨j,by omega,?_⟩
  intro N A fit free near
  let m := fun i => unmatched A (3^i)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range j) m ⟨0,mem_range.mpr (by omega)⟩
  have up := ladder (of_free free) j (m i) (fun k hk => hmax k (mem_range.mpr hk))
  have sz : outside A j+(population A (cube j)).card=A.card := card_sdiff_add_card_eq_card (pop_sub _ _)
  have core := small N A fit free
  have nearR : (r 3 N:ℝ)≤2*A.card := by exact_mod_cast near
  have halfR : 2*((population A (cube j)).card:ℝ)≤A.card := by linarith only [nearR,core]
  have half : 2*(population A (cube j)).card≤A.card := by exact_mod_cast halfR
  refine ⟨i,mem_range.mp hi,?_⟩
  change A.card≤2*3^j*m i
  rw [Nat.mul_assoc]
  omega

end Erdos142CantorMatchings
