import Erdos142MidpointGuard
import Erdos142BohrUpper
import Mathlib.Data.Nat.Choose.Bounds
import Erdos142GuardColors
import Mathlib.Data.Finset.Sort

/-! Disjoint shifts of missing centers in a 3AP-free source produce a finite
Ramsey obstruction. -/
noncomputable section
namespace Erdos142GuardRamsey
open Finset Erdos142General Erdos142MidpointGuard Erdos142WindowCopies
open scoped Classical

private def link (p : Bool) (q : ℕ) (A : Finset ℕ) (x z : ℕ) : Prop :=
  ∃y∈A,Signed (!p) q x y z

private theorem flip {p : Bool} {q : ℕ} {A : Finset ℕ} {x z : ℕ}
    (yes : link p q A x z) : link p q A z x := by
  obtain ⟨y,hy,h⟩ := yes
  exact ⟨y,hy,by simpa [Signed,Nat.add_comm z x] using h⟩

private theorem loop {p : Bool} {q : ℕ} {A : Finset ℕ} (unit : Excludes q A)
    {x : ℕ} (hx : x∈A) : ¬link p q A x x := by
  rintro ⟨y,hy,h⟩
  have no := unit x hx x hx y hy
  cases p <;> simp [Signed] at h <;> omega

private theorem opposite {p : Bool} {A : Finset ℕ} {q v w t u : ℕ} (cap : APFree 3 A)
    (ne : t≠u) (left : link p q A (v+t) (w+t)) (right : link p q A (v+u) (w+u)) :
    ¬link p q A (v+t) (w+u) := by
  obtain ⟨b,hb,eb⟩ := left
  obtain ⟨c,hc,ec⟩ := right
  rintro ⟨a,ha,ea⟩
  have free := (Erdos142BohrUpper.apFree_three_iff A).mp cap
  cases p <;> simp [Signed] at eb ea ec <;>
    have eq := free hb ha hc (by omega) <;> omega

private theorem independent {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N)
    (cap : APFree 3 A) (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d)
    (p : Bool) (V : Finset ℕ) (sub : V⊆missing A p q)
    (no : ∀x∈V,∀z∈V,¬link p q A x z) : V.card≤d := by
  have compare := augment (by decide) A fit cap unit p V sub
    (fun x hx z hz y hy yes=>no x hx z hz ⟨y,hy,yes⟩)
  omega

/-- A fixed pattern of d+1 distinct translates cannot occur in the missing
class at as many as pairBound(d+1,d+2) different base positions. -/
private theorem no_grid_aux {q d : ℕ} {A S : Finset ℕ} (sa : S⊆A) (cap : APFree 3 A)
    (unit : Excludes q A) (p : Bool)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬link p q A x z) → U.card≤d)
    (t : Fin (d+1)→ℕ) (inc : StrictMono t) (V : Finset ℕ) (grid : ∀v∈V,∀i,v+t i∈S) :
    V.card<pairBound (d+1) (d+2) := by
  classical
  by_contra! enough
  let edge (v w : ℕ) (i : Fin (d+1)) := link p q A (v+t i) (w+t i)
  let col (v w : ℕ) : Fin (d+2) := if bad : ∃i,¬edge v w i then
    (Classical.choose bad).castSucc else Fin.last (d+1)
  have tag (v w : ℕ) : ((col v w).val=d+1 ∧ ∀i,edge v w i) ∨
      ∃i : Fin (d+1),(col v w).val=i.val ∧ ¬edge v w i := by
    by_cases bad : ∃i,¬edge v w i
    · exact Or.inr ⟨Classical.choose bad,by simp [col,bad],Classical.choose_spec bad⟩
    · exact Or.inl ⟨by simp [col,bad],fun i=>not_not.mp (fun no=>bad ⟨i,no⟩)⟩
  obtain ⟨B,bsub,bsize,u,hom⟩ := monochrome (by omega) col (d+1) V enough
  have good (v : ℕ) (hv : v∈B) (w : ℕ) (hw : w∈B) (vw : v<w) (i : Fin (d+1)) :
      edge v w i := by
    by_contra no
    rcases tag v w with yes|⟨j,ej,_⟩
    · exact no (yes.2 i)
    rw [hom v hv w hw vw] at ej
    have bad (x : ℕ) (hx : x∈B) (y : ℕ) (hy : y∈B) (xy : x<y) : ¬edge x y j := by
      have same := congrArg Fin.val (hom x hx y hy xy)
      rcases tag x y with yes|⟨z,ez,fail⟩
      · have small := j.isLt
        omega
      · have same' : z=j := Fin.ext (by omega)
        exact same' ▸ fail
    let P := B.image (·+t j)
    have sub : P⊆S := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact grid x (bsub hx) j
    have bound := small P sub (by
      intro x hx y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      rcases lt_trichotomy v w with lt|rfl|gt
      · exact bad v hv w hw lt
      · exact loop unit (sa (grid v (bsub hv) j))
      · exact fun yes=>bad w hw v hv gt (flip yes))
    rw [show P.card=B.card from card_image_of_injective _ (fun _ _ e=>Nat.add_right_cancel e)] at bound
    omega
  let v (i : Fin (d+1)) := B.orderEmbOfFin rfl (i.castLE bsize)
  have strict : StrictMono v := fun i j h=> (B.orderEmbOfFin rfl).strictMono h
  have here (i : Fin (d+1)) : v i∈B := B.orderEmbOfFin_mem rfl _
  let pick (i : Fin (d+1)) := v i+t i
  have increase : StrictMono pick := fun i j ij=>Nat.add_lt_add (strict ij) (inc ij)
  let U := univ.image pick
  have sub : U⊆S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact grid _ (bsub (here i)) i
  have avoid {i j : Fin (d+1)} (ij : i<j) : ¬link p q A (pick i) (pick j) :=
    opposite cap (inc ij).ne (good _ (here i) _ (here j) (strict ij) i)
      (good _ (here i) _ (here j) (strict ij) j)
  have bound := small U sub (by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with ij|rfl|ji
    · exact avoid ij
    · exact loop unit (sa (grid _ (bsub (here i)) i))
    · exact fun yes=>avoid ji (flip yes))
  simp [U,card_image_of_injective _ increase.injective] at bound

theorem no_grid {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d) (p : Bool)
    (t : Fin (d+1)→ℕ) (inc : StrictMono t) (V : Finset ℕ)
    (grid : ∀v∈V,∀i,v+t i∈missing A p q) : V.card<pairBound (d+1) (d+2) := by
  exact no_grid_aux (filter_subset _ _) cap unit p (independent fit cap unit cost p) t inc V grid

private def anchor (U : Finset ℕ) := if h : U.Nonempty then U.min' h else 0

private theorem anchor_mem {U : Finset ℕ} (h : U.Nonempty) : anchor U∈U := by
  simpa [anchor,h] using U.min'_mem h

private theorem anchor_le {U : Finset ℕ} {x : ℕ} (h : x∈U) : anchor U≤x := by
  have ne : U.Nonempty := ⟨x,h⟩
  simpa [anchor,ne] using U.min'_le x h

private def gaps (U : Finset ℕ) := (U.erase (anchor U)).image (fun x=>x-anchor U)

private theorem gaps_size {U : Finset ℕ} (h : U.Nonempty) : (gaps U).card=U.card-1 := by
  rw [gaps,card_image_of_injOn,card_erase_of_mem (anchor_mem h)]
  intro x hx y hy e
  have ax := anchor_le (mem_erase.mp hx).2
  have ay := anchor_le (mem_erase.mp hy).2
  change x-anchor U=y-anchor U at e
  omega

private theorem zero_not_gaps (U : Finset ℕ) : 0∉gaps U := by
  rintro hit
  obtain ⟨x,hx,e⟩ := mem_image.mp hit
  obtain ⟨ne,h⟩ := mem_erase.mp hx
  have := anchor_le h
  omega

private theorem rebuild {U : Finset ℕ} (h : U.Nonempty) :
    (insert 0 (gaps U)).image (anchor U+·)=U := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hz with rfl|z'
    · simpa using anchor_mem h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp z'
      have inU := (mem_erase.mp hy).2
      rwa [Nat.add_sub_of_le (anchor_le inU)]
  · intro hx
    by_cases same : x=anchor U
    · exact mem_image.mpr ⟨0,mem_insert_self ..,by omega⟩
    · exact mem_image.mpr ⟨x-anchor U,mem_insert_of_mem
        (mem_image.mpr ⟨x,mem_erase.mpr ⟨same,hx⟩,rfl⟩),Nat.add_sub_of_le (anchor_le hx)⟩

/-- Polynomial sparsity of either missing-sign class, with explicit constants.
Normalizing each (d+1)-element subset leaves a shape determined by d gaps. -/
private theorem choose_aux {N q d : ℕ} {A S : Finset ℕ} (fit : A⊆range N) (sa : S⊆A)
    (cap : APFree 3 A) (unit : Excludes q A) (p : Bool)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬link p q A x z) → U.card≤d) :
    S.card.choose (d+1)≤N.choose d*pairBound (d+1) (d+2) := by
  let P := S.powersetCard (d+1)
  let shapes := (range N).powersetCard d
  have occupied {U : Finset ℕ} (hu : U∈P) : U.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp hu).2];omega)
  have belongs (U : Finset ℕ) (hu : U∈P) : gaps U∈shapes := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    apply mem_powersetCard.mpr
    refine ⟨?_,by rw [gaps_size (occupied hu),sz];omega⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have below := mem_range.mp (fit (sa (sub (mem_erase.mp hx).2)))
    exact mem_range.mpr (by omega)
  have count (G : Finset ℕ) (hg : G∈shapes) :
      (P.filter (fun U=>gaps U=G)).card≤pairBound (d+1) (d+2) := by
    let F := P.filter (fun U=>gaps U=G)
    by_cases empty : F=∅
    · change F.card≤_
      simp [empty]
    obtain ⟨U,inF⟩ := nonempty_iff_ne_empty.mpr empty
    have g0 : 0∉G := by rw [←(mem_filter.mp inF).2];exact zero_not_gaps U
    let T := insert 0 G
    have size : T.card=d+1 := by rw [show T=insert 0 G by rfl,card_insert_of_notMem g0,(mem_powersetCard.mp hg).2]
    let t := T.orderEmbOfFin size
    have base (Q : Finset ℕ) (hq : Q∈F) : T.image (anchor Q+·)=Q := by
      rw [show T=insert 0 (gaps Q) by rw [(mem_filter.mp hq).2]]
      exact rebuild (occupied (mem_filter.mp hq).1)
    have grid (v : ℕ) (hv : v∈F.image anchor) (i : Fin (d+1)) : v+t i∈S := by
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hv
      apply (mem_powersetCard.mp (mem_filter.mp hq).1).1
      have inside : anchor Q+t i∈T.image (anchor Q+·) := mem_image.mpr ⟨t i,T.orderEmbOfFin_mem size _,rfl⟩
      rw [base Q hq] at inside
      exact inside
    have fewer := no_grid_aux sa cap unit p small t t.strictMono (F.image anchor) grid
    have unique : Set.InjOn anchor (↑F) := by
      intro Q hQ U hU eqn
      rw [←base Q hQ,←base U hU,eqn]
    rw [card_image_of_injOn unique] at fewer
    exact fewer.le
  calc
    _ = P.card := by simp [P]
    _ = ∑G∈shapes,(P.filter (fun U=>gaps U=G)).card := card_eq_sum_card_fiberwise belongs
    _ ≤ ∑_G∈shapes,pairBound (d+1) (d+2) := sum_le_sum count
    _ = _ := by simp [shapes]

theorem missing_choose {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d) (p : Bool) :
    ((missing A p q).card).choose (d+1)≤N.choose d*pairBound (d+1) (d+2) := by
  exact choose_aux fit (filter_subset _ _) cap unit p (independent fit cap unit cost p)

/-- A power bound with coefficients independent of the interval length. -/
theorem missing_power {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d) (p : Bool) :
    ((missing A p q).card-d)^(d+1)≤((d+1).factorial*pairBound (d+1) (d+2))*N^d := by
  let s := (missing A p q).card
  have first := Nat.pow_sub_le_descFactorial s (d+1)
  rw [show s+1-(d+1)=s-d by omega,Nat.descFactorial_eq_factorial_mul_choose] at first
  have middle := missing_choose fit cap unit cost p
  have upper := Nat.mul_le_mul_right (pairBound (d+1) (d+2)) (Nat.choose_le_pow N d)
  calc
    _ ≤ _ := first
    _ ≤ (d+1).factorial*(N^d*pairBound (d+1) (d+2)) := Nat.mul_le_mul_left _ (middle.trans upper)
    _ = _ := by ring

/-- At every fixed order the Behrend lower bound dominates this monomial. -/
theorem dominates (d K : ℕ) : ∀ᶠ N : ℕ in Filter.atTop,K*N^d<(r 3 N)^(d+1) := by
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have roots := Real.tendsto_sqrt_atTop.comp logs
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ),
    roots.eventually_gt_atTop (4*((d:ℝ)+1)+Real.log (K+1)+1)] with N pos large
  have npos : 0<(N:ℝ) := by exact_mod_cast pos
  have nl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast pos)
  have kp : 0<(K:ℝ)+1 := by positivity
  have kl : 0≤Real.log ((K:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg K))
  let z := Real.sqrt (Real.log (N:ℝ))
  change 4*((d:ℝ)+1)+Real.log ((K:ℝ)+1)+1<z at large
  have sq : z*z=Real.log (N:ℝ) := Real.mul_self_sqrt nl
  have lp : Real.log ((K:ℝ)+1)+d*Real.log (N:ℝ)<((d:ℝ)+1)*(Real.log (N:ℝ)-4*z) := by
    have one : 1<z := by linarith only [large,kl,(Nat.cast_nonneg d : (0:ℝ)≤d)]
    have prod := mul_lt_mul_of_pos_right large (by linarith : 0<z)
    have b := mul_le_mul_of_nonneg_left one.le kl
    nlinarith only [prod,b,sq,one]
  have upper := Real.exp_lt_exp.mpr lp
  rw [Real.exp_add,Real.exp_log kp,Real.exp_nat_mul,Real.exp_log npos,
    show (d:ℝ)+1=(d+1:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_sub,Real.exp_log npos] at upper
  have behr := Behrend.roth_lower_bound (N:=N)
  rw [←Erdos142BohrUpper.r_three_eq_roth,neg_mul,Real.exp_neg,←div_eq_mul_inv] at behr
  change (N:ℝ)/Real.exp (4*z)≤r 3 N at behr
  have chain := upper.trans_le (pow_le_pow_left₀ (by positivity) behr (d+1))
  have lhs : (K:ℝ)*(N:ℝ)^d≤((K:ℝ)+1)*(N:ℝ)^d := by gcongr;linarith
  exact_mod_cast lhs.trans_lt chain

open Filter in
/-- For every bounded additive deficit, the proportion of missing centers
of either sign tends to zero uniformly over all eligible sources and shifts. -/
theorem almost_all (d l : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀A : Finset ℕ,A⊆range N → APFree 3 A →
      Excludes q A → r 3 (N+q)≤A.card+d →
      l*((missing A true q).card+(missing A false q).card)≤A.card := by
  let C := (d+1).factorial*pairBound (d+1) (d+2)
  let K := (4*l)^(d+1)*C
  filter_upwards [dominates d K,(r_tendsto 3 (by decide)).eventually_ge_atTop (4*(l*d)+2*d+1)]
    with N big floor
  intro q A fit cap unit cost
  have baseline := (r_mono 3 (Nat.le_add_right N q)).trans cost
  have one (p : Bool) : 2*(l*(missing A p q).card)≤A.card := by
    let s := (missing A p q).card
    have power : (s-d)^(d+1)≤C*N^d := missing_power fit cap unit cost p
    have paid : ((4*l)*(s-d))^(d+1)≤K*N^d := by
      rw [Nat.mul_pow]
      simpa only [K,Nat.mul_assoc] using Nat.mul_le_mul_left ((4*l)^(d+1)) power
    have tiny : 4*l*(s-d)<r 3 N := by
      by_contra! ge
      exact big.not_ge ((Nat.pow_le_pow_left ge (d+1)).trans paid)
    have allowance := Nat.mul_le_mul_left l (show s≤(s-d)+d by omega)
    rw [Nat.mul_add] at allowance
    rw [Nat.mul_assoc] at tiny
    change 2*(l*s)≤A.card
    omega
  have a := one true
  have b := one false
  rw [Nat.mul_add]
  omega

/-- Missing centers whose new translated site remains in the original
interval, at the positive or negative side respectively. -/
def interiorMissing (A : Finset ℕ) (p : Bool) (q N : ℕ) :=
  (missing A p q).filter (fun x=>if p then x+q<N else q≤x)

private theorem interior_independent {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N)
    (cap : APFree 3 A) (unit : Excludes q A) (p : Bool)
    (U : Finset ℕ) (sub : U⊆interiorMissing A p q N)
    (ind : ∀x∈U,∀z∈U,¬link p q A x z) : A.card+U.card≤r 3 N := by
  let f (u : ℕ) := if p then u+q else u-q
  let V := U.image f
  have guard {u} (hu : u∈U) := (mem_filter.mp (sub hu)).2
  have source {u} (hu : u∈U) : u∈A := (mem_filter.mp (mem_filter.mp (sub hu)).1).1
  have rel {u} (hu : u∈U) : if p then f u=u+q else f u+q=u := by
    have bound := guard hu
    cases p <;> simp [f] at bound ⊢
    omega
  have dis : Disjoint A V := by
    apply disjoint_left.mpr
    intro x hx hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have eq := rel hu
    have ban := unit u (source hu) u (source hu) _ hx
    cases p <;> simp at eq <;> omega
  have inj : Set.InjOn f ↑U := by
    intro x hx y hy eqn
    have l := rel hx; have r := rel hy
    cases p <;> simp at l r <;> omega
  have fits : A∪V⊆range N := by
    intro x hx
    rcases mem_union.mp hx with old|added
    · exact fit old
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp added
      have b := guard hu
      have giv := mem_range.mp (fit (source hu));have eq := rel hu
      apply mem_range.mpr
      cases p <;> simp at b eq <;> omega
  have color {x} (hx : x∈A∪V) : ∃u∈A, x=u ∨ (u∈U ∧ (if p then x=u+q else x+q=u)) := by
    rcases mem_union.mp hx with old|new
    · exact ⟨x,old,Or.inl rfl⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp new
      exact ⟨u,source hu,Or.inr ⟨hu,rel hu⟩⟩
  have free := (Erdos142BohrUpper.apFree_three_iff A).mp cap
  have joined : ThreeAPFree ((A∪V : Finset ℕ):Set ℕ) := by
    intro x hx y hy z hz sum
    obtain ⟨a,ha,ax⟩ := color hx
    obtain ⟨b,hb,bb⟩ := color hy
    obtain ⟨c,hc,cz⟩ := color hz
    have ban := unit a ha b hb c hc
    have mid (inB : b∈U) : ¬Signed p q a b c := (mem_filter.mp (mem_filter.mp (sub inB)).1).2 a ha c hc
    have ends (inA : a∈U) (inC : c∈U) : ¬Signed (!p) q a b c := fun h=>ind _ inA _ inC ⟨b,hb,h⟩
    cases p <;> simp [Signed] at ax bb cz mid ends <;>
      rcases ax with ax|⟨au,ax⟩ <;> rcases bb with by'|⟨bu,by'⟩ <;> rcases cz with cz|⟨cu,cz⟩
    all_goals first
      | omega
      | have h := mid bu;omega
      | have h := ends au cu;omega
      | have h := free ha hb hc (by omega);omega
  have size := le_r fits ((Erdos142BohrUpper.apFree_three_iff _).mpr joined)
  simpa only [card_union_of_disjoint dis,V,card_image_of_injOn inj] using size

/-- Interior missing centers cost only the intrinsic deficit at N. -/
theorem interior_choose {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 N≤A.card+d) (p : Bool) :
    (interiorMissing A p q N).card.choose (d+1)≤N.choose d*pairBound (d+1) (d+2) := by
  apply choose_aux fit ((filter_subset _ _).trans (filter_subset _ _)) cap unit p
  intro U us no
  have h := interior_independent fit cap unit p U us no
  omega

/-- At an exact maximum every eligible interior center has the specified
sign, for any shift whose unit defect is absent. -/
theorem exact_interior {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (size : A.card=r 3 N) (p : Bool) : interiorMissing A p q N=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have site := (mem_filter.mp (mem_filter.mp hx).1).1
  have h := interior_independent fit cap unit p {x} (singleton_subset_iff.mpr hx) (by
    intro v hv w hw
    rw [mem_singleton] at hv hw
    subst v;subst w
    exact loop unit site)
  simp only [card_singleton,size] at h
  omega

private theorem unique_difference {A S : Finset ℕ} {p : Bool} {q : ℕ}
    (sa : S⊆A) (cap : APFree 3 A) (unit : Excludes q A)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬link p q A x z) → U.card≤1)
    {x y h : ℕ} (hp : 0<h) (xs : x∈S) (xh : x+h∈S) (ys : y∈S) (yh : y+h∈S) : x=y := by
  have complete {a b : ℕ} (ha : a∈S) (hb : b∈S) (neq : a≠b) : link p q A a b := by
    by_contra no
    have atMost := small {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (by
      intro u hu w hw
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      · exact loop unit (sa ha)
      · exact no
      · exact fun yes=>no (flip yes)
      · exact loop unit (sa hb))
    simp [neq] at atMost
  have order {a b : ℕ} (ab : a<b) (ha : a∈S) (hb : b∈S) (ah : a+h∈S) (bh : b+h∈S) : False := by
    have e := complete ha hb ab.ne
    have f := complete ah bh (by omega)
    have g := complete ha bh (by omega)
    have no := opposite (q:=q) (p:=p) (v:=a) (w:=b) (t:=0) (u:=h) cap (by omega)
    exact (by simpa using no e f : ¬link p q A a (b+h)) g
  rcases lt_trichotomy x y with left|eq|right
  · exact (order left xs ys xh yh).elim
  · exact eq
  · exact (order right ys xs yh xh).elim

/-- With additive slack one, the interior missing class has no repeated
positive difference, even when the two pairs overlap. -/
theorem interior_sidon {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 N≤A.card+1) (p : Bool)
    {x y h : ℕ} (hp : 0<h)
    (xs : x∈interiorMissing A p q N) (xh : x+h∈interiorMissing A p q N)
    (ys : y∈interiorMissing A p q N) (yh : y+h∈interiorMissing A p q N) : x=y :=
  unique_difference ((filter_subset _ _).trans (filter_subset _ _)) cap unit
    (fun U sub no=>by have := interior_independent fit cap unit p U sub no;omega) hp xs xh ys yh

/-- With additive slack one in the enlarged interval, the entire missing
class has no repeated positive difference. -/
theorem missing_sidon {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+1) (p : Bool) {x y h : ℕ} (hp : 0<h)
    (xs : x∈missing A p q) (xh : x+h∈missing A p q)
    (ys : y∈missing A p q) (yh : y+h∈missing A p q) : x=y :=
  unique_difference (filter_subset _ _) cap unit (independent fit cap unit cost p) hp xs xh ys yh

private def endsAt (S : Finset ℕ) (p : Bool) (q y : ℕ) :=
  S.filter (fun x=>∃z∈S,Signed (!p) q x y z)

private theorem signed_swap {p : Bool} {q x y z : ℕ} (e : Signed p q x y z) :
    Signed p q z y x := by simpa [Signed,Nat.add_comm z x] using e

private theorem equal_sum {p : Bool} {q x u y z v : ℕ}
    (e : Signed p q x y z) (f : Signed p q u y v) : x+z=u+v := by
  cases p <;> simp [Signed] at e f <;> omega

private theorem triangle {p : Bool} {A : Finset ℕ} (cap : APFree 3 A) {q y x z v w : ℕ}
    (hy : y∈A) (left : Signed (!p) q x y z) (right : Signed (!p) q v y w)
    (xz : x<z) (vw : v<w) (lower : link p q A x v) : ¬link p q A z w := by
  obtain ⟨u,hu,eu⟩ := lower
  rintro ⟨t,ht,et⟩
  have free := (Erdos142BohrUpper.apFree_three_iff A).mp cap
  cases p <;> simp [Signed] at left right eu et <;>
    have same := free hu hy ht (by omega) <;> omega

private theorem incidence {q d : ℕ} {A S : Finset ℕ} (sa : S⊆A) (cap : APFree 3 A)
    (unit : Excludes q A) (p : Bool)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬link p q A x z) → U.card≤d)
    {y : ℕ} (hy : y∈A) : (endsAt S p q y).card≤2*((d+d).choose d) := by
  classical
  let F := endsAt S p q y
  let mate (x : ℕ) := if h : x∈F then Classical.choose (mem_filter.mp h).2 else 0
  have spec {x : ℕ} (hx : x∈F) : mate x∈S ∧ Signed (!p) q x y (mate x) := by
    simpa only [mate,dite_eq_left hx] using Classical.choose_spec (mem_filter.mp hx).2
  have inj : Set.InjOn mate (↑F) := by
    intro x hx z hz equal
    have e := equal_sum (spec hx).2 (spec hz).2
    rw [equal] at e
    omega
  let B := F.filter (fun x=>x < mate x)
  have paired {x : ℕ} (hx : x∈F) : mate x∈F ∧ mate (mate x)=x := by
    have e := spec hx
    have m : mate x∈F := mem_filter.mpr ⟨e.1,x,(mem_filter.mp hx).1,signed_swap e.2⟩
    exact ⟨m,by have same := equal_sum e.2 (spec m).2;omega⟩
  have distinct {x : ℕ} (hx : x∈F) : x≠mate x := by
    intro e
    have sign := (spec hx).2
    rw [←e] at sign
    exact loop unit (sa (mem_filter.mp hx).1) ⟨y,hy,sign⟩
  have cut : F⊆B∪B.image mate := by
    intro x hx
    rcases lt_or_gt_of_ne (distinct hx) with lt|gt
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,lt⟩)
    · have pair := paired hx
      exact mem_union_right _ (mem_image.mpr ⟨mate x,mem_filter.mpr ⟨pair.1,by rw [pair.2];exact gt⟩,pair.2⟩)
  have bound : B.card<(d+d).choose d := by
    by_contra! large
    rcases binary (fun x z=>link p q A x z) d d B large with ⟨V,sub,size,yes⟩|⟨V,sub,size,no⟩
    · let U := V.image mate
      have here {x : ℕ} (hx : x∈V) := mem_filter.mp (sub hx)
      have hs : U⊆S := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        exact (spec (here hv).1).1
      have avoid {x z : ℕ} (hx : x∈V) (hz : z∈V) (xz : x<z) : ¬link p q A (mate x) (mate z) :=
        triangle cap hy (spec (here hx).1).2 (spec (here hz).1).2 (here hx).2 (here hz).2
          (yes x hx z hz xz)
      have low := small U hs (by
        intro a ha b hb
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
        rcases lt_trichotomy x z with lt|rfl|gt
        · exact avoid hx hz lt
        · exact loop unit (sa (spec (here hx).1).1)
        · exact fun e=>avoid hz hx gt (flip e))
      change (V.image mate).card≤d at low
      rw [card_image_of_injOn (inj.mono (by intro x hx; exact (here hx).1))] at low
      omega
    · have here {x : ℕ} (hx : x∈V) : x∈S := (mem_filter.mp (mem_filter.mp (sub hx)).1).1
      have low := small V (fun x hx=>here hx) (by
        intro x hx z hz
        rcases lt_trichotomy x z with lt|rfl|gt
        · exact no x hx z hz lt
        · exact loop unit (sa (here hx))
        · exact fun e=>no z hz x hx gt (flip e))
      omega
  have count := (card_le_card cut).trans (card_union_le _ _)
  have image := card_image_le (s:=B) (f:=mate)
  change F.card≤_
  omega

private theorem all_incidence {q d : ℕ} {A S : Finset ℕ} (sa : S⊆A) (cap : APFree 3 A)
    (unit : Excludes q A) (p : Bool)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬link p q A x z) → U.card≤d) :
    ∑x∈S,(neighbors A S (!p) q x).card≤2*((d+d).choose d)*A.card := by
  classical
  have one (x : ℕ) (xs : x∈S) :
      (neighbors A S (!p) q x).card≤(A.filter (fun y=>x∈endsAt S p q y)).card := by
    let G := neighbors A S (!p) q x
    let f (z : ℕ) := if h : z∈G then Classical.choose (mem_filter.mp h).2 else 0
    have spec {z : ℕ} (hz : z∈G) : f z∈A ∧ Signed (!p) q x (f z) z := by
      simpa only [f,dite_eq_left hz] using Classical.choose_spec (mem_filter.mp hz).2
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_filter.mpr ⟨(spec hz).1,mem_filter.mpr ⟨xs,z,(mem_filter.mp hz).1,(spec hz).2⟩⟩
    · intro z hz w hw eq
      have one := (spec hz).2
      rw [eq] at one
      have two := equal_sum one (spec hw).2
      omega
  calc
    _ ≤ ∑x∈S,(A.filter (fun y=>x∈endsAt S p q y)).card := sum_le_sum one
    _ = ∑x∈S,∑y∈A,(if x∈endsAt S p q y then 1 else 0 : ℕ) := by simp
    _ = ∑y∈A,∑x∈S,(if x∈endsAt S p q y then 1 else 0 : ℕ) := sum_comm
    _ = ∑y∈A,(endsAt S p q y).card := by
      apply sum_congr rfl
      intro y _
      simp only [sum_boole,Nat.cast_id]
      rw [filter_mem_eq_inter,inter_eq_right.mpr (show endsAt S p q y⊆S from filter_subset _ _)]
    _ ≤ ∑_y∈A,(2*((d+d).choose d)) := sum_le_sum (fun y hy=>incidence sa cap unit p small hy)
    _ = _ := by simp [Nat.mul_comm]

/-- A bound in source cardinality for the missing class, independent of the
ambient length. At each fixed center the opposite endpoint graph is bounded
by the two-color Ramsey number. -/
theorem missing_mass {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d) (p : Bool) (t : ℕ) :
    (t+1)*(missing A p q).card≤(t+1)^2*d+2*((d+d).choose d)*A.card := by
  have bound := all_incidence (filter_subset _ _) cap unit p (independent fit cap unit cost p)
  have deg := degree_bound (by decide) A fit cap unit p t
  have delta : r 3 (N+q)-A.card≤d := by omega
  exact deg.trans (Nat.add_le_add (Nat.mul_le_mul_left _ delta) bound)

theorem optimize {d s U : ℕ} (cost : ∀t : ℕ,(t+1)*s≤(t+1)^2*d+U) :
    (s-4*(d+1))^2≤8*(d+1)*U := by
  let b := 2*(d+1)
  let t := s/b
  have pos : 0<b := by dsimp [b];omega
  have bot : b*t ≤ s := Nat.mul_div_le s b
  have top : s≤b*t+b := by
    have sum := Nat.div_add_mod s b
    have rem := Nat.mod_lt s pos
    change b*t+s%b=s at sum
    omega
  have selected : t*s≤t^2*d+U := by
    cases eq : t with
    | zero => simp
    | succ j => exact cost j
  have minimum : 2*d*t ≤ s := (Nat.mul_le_mul_right t (show 2*d≤b by dsimp [b];omega)).trans bot
  have paid : t*s≤2*U := by
    have m := Nat.mul_le_mul_right t minimum
    nlinarith only [m,selected]
  have curb : s^2≤4*(d+1)*U+2*(d+1)*s := by
    have mult := Nat.mul_le_mul_right s top
    have cap := Nat.mul_le_mul_left b paid
    dsimp only [b] at mult cap
    nlinarith only [mult,cap]
  by_cases sm : s≤4*(d+1)
  · simp [Nat.sub_eq_zero_of_le sm]
  · have m := Nat.mul_le_mul_right s (Nat.le_of_not_ge sm)
    have r : s^2≤8*(d+1)*U := by nlinarith only [m,curb]
    exact (Nat.pow_le_pow_left (Nat.sub_le s _) 2).trans r

/-- The square-root bound is uniform in the source size and in the shift. -/
theorem missing_square {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 (N+q)≤A.card+d) (p : Bool) :
    ((missing A p q).card-4*(d+1))^2≤16*(d+1)*((d+d).choose d)*A.card := by
  exact (optimize (missing_mass fit cap unit cost p)).trans_eq (by ring)

/-- On interior sites the square bound uses the deficit in the source
interval itself. -/
theorem interior_square {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 N≤A.card+d) (p : Bool) :
    ((interiorMissing A p q N).card-4*(d+1))^2≤16*(d+1)*((d+d).choose d)*A.card := by
  let S := interiorMissing A p q N
  let G := neighbors A S (!p) q
  have sa : S⊆A := (filter_subset _ _).trans (filter_subset _ _)
  have quota (U : Finset ℕ) (us : U⊆S) (ind : ∀x∈U,∀z∈U,¬link p q A x z) : U.card≤d := by
    have h := interior_independent fit cap unit p U us ind
    omega
  have edges := all_incidence sa cap unit p quota
  have bound (t : ℕ) : (t+1)*S.card≤(t+1)^2*d+2*((d+d).choose d)*A.card := by
    apply (degree_bound_of_independent S G d t ?_ ?_ ?_).trans (Nat.add_le_add_left edges _)
    · intro x hx e
      exact loop unit (sa hx) (mem_filter.mp e).2
    · intro x z hx e
      exact mem_filter.mpr ⟨hx,flip (mem_filter.mp e).2⟩
    · intro U us ind
      exact quota U us (fun x hx z hz e=>ind x hx z hz (mem_filter.mpr ⟨us hz,e⟩))
  exact (optimize bound).trans_eq (by ring)

/-- The exterior part of either sign lies in one interval of length q. -/
theorem boundary_cost {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A) (p : Bool) :
    ((missing A p q)\(interiorMissing A p q N)).card≤r 3 q := by
  let S := (missing A p q)\(interiorMissing A p q N)
  have sa : S⊆A := sdiff_subset.trans (filter_subset _ _)
  have free := ((Erdos142BohrUpper.apFree_three_iff A).mp cap).mono (show (S:Set ℕ)⊆A from sa)
  let a := if p then N-q else 0
  have within : S⊆Ico a (a+q) := by
    intro x hx
    have h := mem_sdiff.mp hx
    have b := mem_range.mp (fit (sa hx))
    have no : ¬(if p then x+q<N else q≤x) := fun he=>h.2 (mem_filter.mpr ⟨h.1,he⟩)
    apply mem_Ico.mpr
    cases p <;> simp [a] at no ⊢ <;> omega
  have bound := free.le_addRothNumber within
  simpa only [Erdos142BohrUpper.r_three_eq_roth,addRothNumber_Ico,Nat.add_sub_cancel_left,S] using bound

/-- The source deficit also controls the full missing class after allowing
for at most one boundary interval of length q. -/
theorem original_square {N q d : ℕ} {A : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q A) (cost : r 3 N≤A.card+d) (p : Bool) :
    ((missing A p q).card-r 3 q-4*(d+1))^2≤16*(d+1)*((d+d).choose d)*A.card := by
  have boundary := boundary_cost (q:=q) fit cap p
  have partition := card_sdiff_add_card_eq_card
    (show interiorMissing A p q N⊆missing A p q from filter_subset _ _)
  apply (Nat.pow_le_pow_left ?_ 2).trans (interior_square fit cap unit cost p)
  omega

/-- Removing any transversal of the unit defects gives a bound for the
signed missing class of the original source, with no exclusion assumed there. -/
theorem robust_square {N q d : ℕ} {A H : Finset ℕ} (fit : A⊆range N) (cap : APFree 3 A)
    (unit : Excludes q (A\H)) (cost : r 3 N≤A.card+d) (p : Bool) :
    ((missing A p q).card-H.card-r 3 q-4*(d+H.card+1))^2≤
      16*(d+H.card+1)*((d+H.card+(d+H.card)).choose (d+H.card))*A.card := by
  let B := A\H
  have ba : B⊆A := sdiff_subset
  have free : APFree 3 B := fun a diff row=>cap a diff (fun i hi=>ba (row i hi))
  have size := card_le_card_sdiff_add_card (s:=A) (t:=H)
  have more : r 3 N≤B.card+(d+H.card) := by dsimp only [B];omega
  have persist : (missing A p q)\H⊆missing B p q := by
    intro y hy
    obtain ⟨old,out⟩ := mem_sdiff.mp hy
    obtain ⟨ya,no⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ya,out⟩,fun x hx z hz=>no x (ba hx) z (ba hz)⟩
  have mt := card_le_card persist
  have lost := card_le_card_sdiff_add_card (s:=missing A p q) (t:=H)
  have sub := original_square (ba.trans fit) free unit more p
  apply (Nat.pow_le_pow_left ?_ 2).trans (sub.trans (Nat.mul_le_mul_left _ (card_le_card ba)))
  omega

end Erdos142GuardRamsey
