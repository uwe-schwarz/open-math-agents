import Erdos142CantorMatchings
import Erdos142AlmostCubes

/-! Optimal interval caps can replace full cubes simultaneously in every
residue class. This yields ternary matching defects uniformly in the dilation. -/
namespace Erdos142DilatedCubes
open Finset Erdos142General Erdos142UnitGap Erdos142CantorPruning Erdos142CantorMatchings
open scoped Classical

def row (A : Finset ℕ) (q t : ℕ) : Finset ℕ := (A.filter (fun x => x%q=t)).image (·/q)

lemma row_iff {A : Finset ℕ} {q t x : ℕ} (ht : t<q) :
    x∈row A q t ↔ t+q*x∈A := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hv
    rw [←b,Nat.mod_add_div]
    exact a
  · intro h
    refine mem_image.mpr ⟨t+q*x,mem_filter.mpr ⟨h,?_⟩,?_⟩
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ht,zero_add]

private lemma row_cap {A : Finset ℕ} (cap : Cap A) {q t : ℕ} (ht : t<q) : Cap (row A q t) := by
  intro x hx y hy z hz eq
  have := cap _ ((row_iff ht).mp hx) _ ((row_iff ht).mp hy) _ ((row_iff ht).mp hz)
    (by nlinarith only [congrArg (q*·) eq])
  have m : q*x=q*y := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) m

def assemble (q : ℕ) (F : ℕ→Finset ℕ) := (range q).biUnion fun t => (F t).image (t+q*·)

lemma assemble_card {q : ℕ} (qp : 0<q) (F : ℕ→Finset ℕ) :
    (assemble q F).card = ∑t∈range q,(F t).card := by
  unfold assemble
  rw [card_biUnion]
  · apply sum_congr rfl
    intro t ht
    apply card_image_of_injective
    intro x y eq
    exact Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel eq)
  · intro s hs t ht ne
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨u,hu,e⟩ := mem_image.mp a
    obtain ⟨v,hv,e'⟩ := mem_image.mp b
    have con := congrArg (·%q) (e.trans e'.symm)
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hs),
      Nat.mod_eq_of_lt (mem_range.mp ht)] at con
    exact ne con

private lemma sum_rows (A : Finset ℕ) {q : ℕ} (qp : 0<q) :
    ∑t∈range q,(row A q t).card=A.card := by
  rw [←assemble_card qp]
  suffices assemble q (row A q)=A by rw [this]
  ext x
  constructor
  · intro h
    obtain ⟨t,ht,b⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp b
    exact (row_iff (mem_range.mp ht)).mp hz
  · intro h
    have ht := Nat.mod_lt x qp
    have hr : x/q∈row A q (x%q) := (row_iff ht).mpr (by rwa [Nat.mod_add_div])
    exact mem_biUnion.mpr ⟨_,mem_range.mpr ht,mem_image.mpr ⟨_,hr,Nat.mod_add_div _ _⟩⟩

private lemma covered_row {A : Finset ℕ} {t q x d : ℕ} (ht : t<q) :
    x∈covered (row A q t) d ↔ t+q*x∈covered A (q*d) := by
  constructor
  · intro h
    obtain ⟨u,hu,one|two⟩ := covered_iff.mp h
    all_goals
      obtain ⟨mem,last⟩ := mem_filter.mp hu
      have cur := (row_iff ht).mp mem
      have fin := (row_iff ht).mp last
      rw [Nat.mul_add,←Nat.add_assoc] at fin
      apply covered_iff.mpr
      refine ⟨_,mem_filter.mpr ⟨cur,fin⟩,?_⟩
    · exact Or.inl (congrArg (fun i => t+q*i) one)
    · exact Or.inr (by rw [two,Nat.mul_add,←Nat.add_assoc])
  · intro h
    obtain ⟨v,hv,one|two⟩ := covered_iff.mp h
    · obtain ⟨cur,fin⟩ := mem_filter.mp hv
      apply covered_iff.mpr
      refine ⟨x,mem_filter.mpr ⟨(row_iff ht).mpr (one ▸ cur),(row_iff ht).mpr ?_⟩,Or.inl rfl⟩
      rwa [Nat.mul_add,←Nat.add_assoc,one]
    · obtain ⟨cur,fin⟩ := mem_filter.mp hv
      have va : v%q=t := by
        have e := congrArg (·%q) two
        simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht] using e.symm
      have re : t+q*(v/q)=v := va ▸ Nat.mod_add_div _ _
      have back : x=v/q+d := by
        apply Nat.eq_of_mul_eq_mul_left (show 0<q by omega)
        have hh : t+q*x=t+q*(v/q+d) := by rw [Nat.mul_add,←Nat.add_assoc,re,two]
        omega
      apply covered_iff.mpr
      exact ⟨_,mem_filter.mpr ⟨(row_iff ht).mpr (by rw [re]; exact cur),(row_iff ht).mpr (by
        rwa [Nat.mul_add,←Nat.add_assoc,re])⟩,Or.inr back⟩

private lemma sum_unmatched (A : Finset ℕ) {q : ℕ} (qp : 0<q) (d : ℕ) :
    ∑t∈range q,unmatched (row A q t) d = unmatched A (q*d) := by
  rw [unmatched,←sum_rows (A\covered A (q*d)) qp]
  apply sum_congr rfl
  intro t ht
  dsimp only [unmatched]
  congr 1
  ext x
  simp only [mem_sdiff,row_iff (mem_range.mp ht),covered_row (mem_range.mp ht)]

/-- The total number of starting points across all residue classes consumes
only one copy of the global extremal budget. -/
theorem joint_centers {A : Finset ℕ} {N q : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (qp : 0<q) (j : ℕ) :
    (∑t∈range q,(starts (row A q t) (cube j)).card)*r 3 (diameter j+1)≤r 3 N := by
  classical
  let p := diameter j
  let M := cube j
  let C := fun t => starts (row A q t) M
  obtain ⟨zero,top,span⟩ := digit_span j
  have basis := digit_basis j
  obtain ⟨U,subU,freeU,sz⟩ := r_spec (by decide : 0<3) (p+1)
  let Z := fun t => (C t).biUnion (block U)
  let Y := assemble q Z
  have ubd {i : ℕ} (hi : i∈U) : i≤p := by have := mem_range.mp (subU hi); omega
  have hit {t x i : ℕ} (ht : t<q) (hx : x∈C t) (hi : i∈M) : t+q*(x+i)∈A :=
    (row_iff ht).mp ((mem_filter.mp hx).2 (mem_image_of_mem _ hi))
  have info {w : ℕ} (hw : w∈Y) : ∃t<q,∃x∈C t,∃i∈U,w=t+q*(x+i) := by
    obtain ⟨t,ht,part⟩ := mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp part
    obtain ⟨x,hx,h'⟩ := mem_biUnion.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ⟨t,mem_range.mp ht,x,hx,i,hi,rfl⟩
  have sym : Cap Y := by
    intro a ha b hb c hc eq
    obtain ⟨t,ht,x,hx,i,hi,rfl⟩ := info ha
    obtain ⟨u,hu,y,hy,l,hl,rfl⟩ := info hb
    obtain ⟨v,hv,z,hz,k,hk,rfl⟩ := info hc
    have ib := ubd hi
    have lb := ubd hl
    have kb := ubd hk
    have same {a b c : ℕ} (ha : a∈M) (hb : b∈M) (hc : c∈M) (shift : a+c+2*l=2*b+i+k) :
        t=u ∧ v=u := by
      have mid : t+q*(x+a)+(v+q*(z+c))=2*(u+q*(y+b)) := by nlinarith only [eq,congrArg (q*·) shift]
      have one := of_free free _ (hit ht hx ha) _ (hit hu hy hb) _ (hit hv hz hc) mid
      have two : v+q*(z+c)=u+q*(y+b) := by omega
      constructor
      · simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] using congrArg (·%q) one
      · simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hu] using congrArg (·%q) two
    have label : t=u ∧ v=u := by
      by_cases hpos : 2 * l ≤ i + k
      · obtain ⟨a,ha,c,hc,ac⟩ := basis (i+k-2*l) (by change _≤2*p; omega)
        exact same ha zero hc (by omega)
      · obtain ⟨a,ha,c,hc,ac⟩ := basis (2*p+i+k-2*l) (by change _≤2*p; omega)
        exact same ha top hc (by change a+c+2*l=2*p+i+k; omega)
    obtain ⟨rfl,rfl⟩ := label
    have mid : x+i+(z+k)=2*(y+l) := by
      apply Nat.eq_of_mul_eq_mul_left qp
      nlinarith only [eq]
    have localCap := row_cap (of_free free) ht
    obtain ⟨ex,ez⟩ := robust localCap zero top span basis hx hy hz (by change _≤2*y+2*p; omega)
      (by change _≤x+z+2*p; omega)
    have el := of_free freeU _ hi _ hl _ hk (by omega)
    rw [ex,el]
  have upper : Y.card≤r 3 N := le_r (by
    intro w hw
    obtain ⟨t,ht,x,hx,i,hi,rfl⟩ := info hw
    have bd := mem_range.mp (fit (hit ht hx top))
    exact mem_range.mpr ((Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left (ubd hi) x)) t).trans_lt bd))
    (free_of_cap sym)
  have each {t : ℕ} (ht : t<q) : (Z t).card=(C t).card*U.card := by
    dsimp only [Z]
    rw [card_biUnion]
    · simp [block,card_image_of_injective _ (add_right_injective _)]
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro z h₁ h₂
      obtain ⟨a,ha,ae⟩ := mem_image.mp h₁
      obtain ⟨b,hb,be⟩ := mem_image.mp h₂
      have := separated (row_cap (of_free free) ht) top basis hx hy
      have := ubd ha
      have := ubd hb
      change x=y ∨ x+2*p<y ∨ y+2*p<x at ‹x=y ∨ _›
      omega
  change (∑t∈range q,(C t).card)*r 3 (p+1)≤r 3 N
  rw [←sz,sum_mul]
  convert upper using 1
  rw [show Y.card=∑t∈range q,(Z t).card from assemble_card qp _]
  exact sum_congr rfl (fun t ht => (each (mem_range.mp ht)).symm)

def core (A : Finset ℕ) (q j : ℕ) : ℕ := ∑ t∈range q, (population (row A q t) (cube j)).card

def rest (A : Finset ℕ) (q j : ℕ) : ℕ := ∑ t∈range q, outside (row A q t) j

theorem core_bound {A : Finset ℕ} {N q : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (qp : 0<q) (j : ℕ) : core A q j*r 3 (diameter j+1)≤2^j*r 3 N := by
  classical
  have one (t : ℕ) : (population (row A q t) (cube j)).card ≤
      2^j*(starts (row A q t) (cube j)).card := calc
    _ ≤ ∑x∈starts (row A q t) (cube j),(block (cube j) x).card := card_biUnion_le
    _ = _ := by simp [block,card_image_of_injective _ (add_right_injective _),cube_card,Nat.mul_comm]
  have bound := sum_le_sum (s:=range q) fun i _ => one i
  rw [←mul_sum] at bound
  have weighted := Nat.mul_le_mul_right (r 3 (diameter j+1)) bound
  rw [Nat.mul_assoc] at weighted
  exact weighted.trans (Nat.mul_le_mul_left _ (joint_centers fit free qp j))

theorem partition (A : Finset ℕ) {q : ℕ} (qp : 0<q) (j : ℕ) :
    rest A q j+core A q j=A.card := by
  rw [rest,core,←sum_add_distrib,←sum_rows A qp]
  apply sum_congr rfl
  intro t ht
  apply card_sdiff_add_card_eq_card
  intro x hx
  obtain ⟨y,hy,part⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hy).2 part

theorem recurrence {A : Finset ℕ} {q : ℕ} (cap : Cap A) (qp : 0<q) (j : ℕ) :
    rest A q (j+1)≤3*rest A q j+2*unmatched A (q*3^j) := by
  unfold rest
  rw [←sum_unmatched A qp,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro t ht
  exact Erdos142CantorMatchings.recurrence (row_cap cap (mem_range.mp ht)) j

theorem ladder {A : Finset ℕ} {q : ℕ} (cap : Cap A) (qp : 0<q) (j T : ℕ)
    (good : ∀i<j,unmatched A (q*3^i)≤T) : rest A q j+T≤3^j*T := by
  induction j with
  | zero => simp [rest,initial]
  | succ j ih =>
    have prev := ih (fun i hi => good i (by omega))
    have next := recurrence cap qp j
    have here := good j (by omega)
    rw [pow_succ']
    nlinarith only [prev,next,here]

/-- For every common dilation the whole missing core is paid for by a
bounded ternary ladder of pair defects, with the global interval extremum
as budget. -/
theorem finite {A : Finset ℕ} {N q j : ℕ} (fit : A⊆range N) (free : APFree 3 A) (qp : 0<q)
    (jp : 0<j) : ∃i<j,A.card*r 3 (diameter j+1)≤
      2^j*r 3 N+(3^j-1)*unmatched A (q*3^i)*r 3 (diameter j+1) := by
  classical
  let f := fun i => unmatched A (q*3^i)
  obtain ⟨i,hi,big⟩ := exists_max_image (range j) f ⟨0,mem_range.mpr jp⟩
  have bound := ladder (of_free free) qp j (f i) (fun k hk => big _ (mem_range.mpr hk))
  have pos : 1≤3^j := Nat.one_le_pow _ _ (by decide)
  have eq : 3^j*f i=(3^j-1)*f i+f i := by
    have re := Nat.sub_add_cancel pos
    obtain e := congrArg (·*f i) re
    simpa [add_mul] using e.symm
  have restBd : rest A q j≤(3^j-1)*f i := by omega
  have pop := core_bound fit free qp j
  refine ⟨i,mem_range.mp hi,?_⟩
  rw [←partition A qp j,add_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ restBd) pop).trans_eq (Nat.add_comm _ _)

theorem band_of_ratio {K j N q : ℕ} {A : Finset ℕ} (kp : 0<K) (jp : 0<j)
    (ratio : 2*K*2^j≤r 3 (diameter j+1)) (fit : A⊆range N) (free : APFree 3 A)
    (near : r 3 N≤K*A.card) (qp : 0<q) : ∃i<j,A.card≤2*3^j*unmatched A (q*3^i) := by
  let R := r 3 (diameter j+1)
  have Rp : 0<R := lt_of_lt_of_le (by positivity : 0<2*K*2^j) ratio
  obtain ⟨i,hi,bound⟩ := finite fit free qp (show 0<j by omega)
  let m := unmatched A (q*3^i)
  change A.card*R≤2^j*r 3 N+(3^j-1)*m*R at bound
  have nearCost := Nat.mul_le_mul_left (2^j) near
  have budget := Nat.mul_le_mul_right A.card ratio
  have relaxed := Nat.mul_le_mul_right R (Nat.mul_le_mul_right m (Nat.sub_le (3^j) 1))
  refine ⟨i,hi,?_⟩
  change A.card≤2*3^j*m
  apply Nat.le_of_mul_le_mul_left (c:=R) _ Rp
  nlinarith only [bound,nearCost,budget,relaxed]

open Filter in
/-- Every fixed positive extremal density proportion gives a uniform
matching defect in every multiplicative ternary window, for every dilation. -/
theorem near_extremal_band (K : ℕ) (kp : 0<K) : ∃j : ℕ, 0<j ∧ ∀ {N q : ℕ} {A : Finset ℕ},
    A⊆range N → APFree 3 A → r 3 N≤K*A.card → 0<q → ∃i<j,A.card≤2*3^j*unmatched A (q*3^i) := by
  classical
  have small : ∀ᶠ j : ℕ in atTop, ((2^j : ℕ):ℝ)≤(1/(2*(K:ℝ)))*r 3 (diameter j+1) := by
    simpa only [one_mul] using Erdos142AlmostCubes.gap_ratio 1 1 (by decide)
      (δ:=1/(2*(K:ℝ))) (by positivity)
  obtain ⟨j,shrunk,jp⟩ := (small.and (eventually_ge_atTop 1)).exists
  refine ⟨j,by omega,fun fit free near qp => band_of_ratio kp (by omega) ?_ fit free near qp⟩
  have eq : (2*(K:ℝ))*(1/(2*(K:ℝ)))=1 := by field_simp
  have prod := mul_le_mul_of_nonneg_left shrunk (show 0≤2*(K:ℝ) by positivity)
  rw [←mul_assoc,eq,one_mul] at prod
  exact_mod_cast prod

private theorem sphere_half (n d k : ℕ) : (Behrend.sphere n (d+1) k).card≤
    rothNumberNat (((2*d+1)^n-1)/2+1) := by
  apply Behrend.threeAPFree_image_sphere.le_rothNumberNat _ _ (card_image_of_injOn _)
  · simp only [mem_image,and_imp,forall_exists_index,Behrend.sphere,mem_filter]
    rintro _ x hx _ rfl
    have bd := Behrend.map_le_of_mem_box hx
    simpa only [show 2*(d+1)-1=2*d+1 by omega,Nat.add_sub_cancel,Behrend.sum_eq] using Nat.lt_succ_of_le bd
  · apply Behrend.map_injOn.mono
    intro x hx i
    have b := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega

/-- A 12-dimensional sphere of digits 0 through 40 supplies a completely
explicit window length for caps attaining at least half the maximum. -/
theorem half_extremal_48 {N q : ℕ} {A : Finset ℕ} (fit : A⊆range N) (free : APFree 3 A)
    (near : r 3 N≤2*A.card) (qp : 0<q) :
    ∃i<48,A.card≤2*3^48*unmatched A (q*3^i) := by
  apply band_of_ratio (by decide) (by decide) _ fit free near qp
  obtain ⟨k,_,big⟩ := Behrend.exists_large_sphere_aux 12 41
  have same : ((2*40+1)^12-1)/2+1=diameter 48+1 := by
    have z := diameter_eq 48
    norm_num at z ⊢
    omega
  have cap := sphere_half 12 40 k
  rw [same] at cap
  rw [Erdos142BohrUpper.r_three_eq_roth]
  refine le_trans ?_ cap
  have num : ((2*2*2^48:ℕ):ℝ)≤((41^12:ℕ):ℝ)/(((12*(41-1)^2:ℕ):ℝ)+1) := by norm_num
  exact Nat.cast_le.mp (num.trans big)

end Erdos142DilatedCubes
