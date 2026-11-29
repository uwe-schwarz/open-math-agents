import Erdos142PhaseDeformation
import Erdos142GeneralUpper

/-! Compressed coordinates retain each interval between nearby sites, and
charge only the occupied neighborhoods on a long interval. -/
noncomputable section
namespace Erdos142CompressedGaps
open Finset Erdos142General Erdos142Deformation
open scoped Classical

def thick (A : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (A ×ˢ range L).image (fun a => a.1+a.2)

def position (A : Finset ℕ) (L x : ℕ) := ((thick A L) ∩ range x).card

theorem width (A : Finset ℕ) (L x : ℕ) : position A L x ≤ A.card*L := by
  exact (card_le_card inter_subset_left).trans (by
    simpa [thick] using (card_image_le (s:=A ×ˢ range L) (f:=fun p : ℕ×ℕ => p.1+p.2)))

theorem increment (A : Finset ℕ) (L : ℕ) {a b : ℕ} (ab : a≤b) :
    position A L a + ((thick A L) ∩ Ico a b).card = position A L b := by
  have join : range a ∪ Ico a b=range b := by
    ext i
    simp only [mem_union,mem_range,mem_Ico]; omega
  have dis : Disjoint (thick A L ∩ range a) (thick A L ∩ Ico a b) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_range.mp (mem_inter.mp hi).2).not_ge (mem_Ico.mp (mem_inter.mp hj).2).1
  unfold position
  rw [←card_union_of_disjoint dis,←inter_union_distrib_left,join]

theorem nearby {A : Finset ℕ} {L a b : ℕ} (ha : a∈A) (ab : a≤b) (small : b≤a+L) :
    position A L b = position A L a + (b-a) := by
  have sub : Ico a b⊆thick A L := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    apply mem_image.mpr
    exact ⟨(a,x-a),mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩,by dsimp; omega⟩
  simpa [inter_eq_right.mpr sub] using (increment A L ab).symm

theorem window {A : Finset ℕ} {k : ℕ} (cap : APFree k A) (a b : ℕ) :
    (A ∩ Ico a b).card ≤ r k (b-a) := by
  let C := (range (b-a)).filter (fun x => a+x∈A)
  have sub : A ∩ Ico a b ⊆ C.image (a+·) := by
    intro x hx
    obtain ⟨m,i⟩ := mem_inter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp i
    have eq : a+(x-a)=x := by omega
    exact mem_image.mpr ⟨x-a,mem_filter.mpr ⟨mem_range.mpr (by omega),eq.symm ▸ m⟩,eq⟩
  have fr : APFree k C := by
    intro x d seq
    apply cap (a+x) d
    intro j hj
    simpa [Nat.add_assoc] using (mem_filter.mp (seq j hj)).2
  exact (card_le_card sub).trans (card_image_le.trans (le_r (filter_subset ..) fr))

theorem localized {A : Finset ℕ} {k L a b : ℕ} (cap : APFree k A) (ha : a∈A) (ab : a≤b) :
    position A L b ≤ position A L a + min (b-a) (L*r k (b-a)) := by
  have sub : thick A L ∩ Ico a b ⊆ thick (A ∩ Ico a b) L := by
    intro x hx
    obtain ⟨m,i⟩ := mem_inter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp i
    obtain ⟨⟨y,j⟩,s,e⟩ := mem_image.mp m
    obtain ⟨hy,hj⟩ := mem_product.mp s
    change y+j=x at e
    by_cases ay : a≤y
    · exact mem_image.mpr ⟨(y,j),mem_product.mpr ⟨mem_inter.mpr ⟨hy,mem_Ico.mpr ⟨ay,by omega⟩⟩,hj⟩,e⟩
    · have := mem_range.mp hj
      exact mem_image.mpr ⟨(a,x-a),mem_product.mpr ⟨mem_inter.mpr ⟨ha,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩,
        mem_range.mpr (by omega)⟩,by dsimp; omega⟩
  rw [←increment A L ab]
  apply Nat.add_le_add_left
  apply le_min
  · simpa using card_le_card (inter_subset_right (s₁:=thick A L) (s₂:=Ico a b))
  · have z : (thick (A ∩ Ico a b) L).card≤(A ∩ Ico a b).card*L := by
      simpa [thick] using (card_image_le (s:=(A ∩ Ico a b) ×ˢ range L) (f:=fun p : ℕ×ℕ => p.1+p.2))
    exact (card_le_card sub).trans (z.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right L (window cap a b)))


def leftSite {A : Finset ℕ} (t : Triples A) : A := min t.val.1 (min t.val.2.1 t.val.2.2)
def rightSite {A : Finset ℕ} (t : Triples A) : A := max t.val.1 (max t.val.2.1 t.val.2.2)
def span {A : Finset ℕ} (t : Triples A) := (rightSite t).val-(leftSite t).val

def score {A : Finset ℕ} (L : ℕ) (t : Triples A) : ℝ :=
  orientation t * ((position A L t.val.1.val:ℝ) + position A L t.val.2.2.val -
    2*position A L t.val.2.1.val)

private theorem sites {A : Finset ℕ} (t : Triples A) :
    ((leftSite t).val≤t.val.1.val ∧ t.val.1.val≤(rightSite t).val) ∧
    ((leftSite t).val≤t.val.2.1.val ∧ t.val.2.1.val≤(rightSite t).val) ∧
    ((leftSite t).val≤t.val.2.2.val ∧ t.val.2.2.val≤(rightSite t).val) := by
  change (leftSite t≤t.val.1 ∧ t.val.1≤rightSite t) ∧
    (leftSite t≤t.val.2.1 ∧ t.val.2.1≤rightSite t) ∧
    (leftSite t≤t.val.2.2 ∧ t.val.2.2≤rightSite t)
  exact ⟨⟨min_le_left ..,le_max_left ..⟩,
    ⟨(min_le_right ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_right ..)⟩,
    ⟨(min_le_right ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_right ..)⟩⟩

theorem exact_small {A : Finset ℕ} {L : ℕ} (t : Triples A) (small : span t≤L) :
    score L t = orientation t * defect t := by
  obtain ⟨x,y,z⟩ := sites t
  unfold span at small
  have e (a:A) (lo : (leftSite t).val≤a.val) (hi : a.val≤(rightSite t).val) :
      (position A L a.val:ℝ)=position A L (leftSite t).val+a.val-(leftSite t).val := by
    rw [nearby (leftSite t).property lo (by omega)]
    push_cast [lo]
    ring
  simp only [score,defect,e _ x.1 x.2,e _ y.1 y.2,e _ z.1 z.2]
  ring

/-- Short compressed midpoint drifts agree with the actual drift, while
the error on long triples is controlled by their local cap populations. -/
theorem score_lower {A : Finset ℕ} {k L : ℕ} (cap : APFree k A) (t : Triples A) :
    -(2:ℝ)*min (span t) (L*r k (span t)) ≤ score L t := by
  obtain ⟨x,y,z⟩ := sites t
  let a := leftSite t
  let b := rightSite t
  have ab : a.val≤b.val := x.1.trans x.2
  let M := min (span t) (L*r k (span t))
  have bound (v : A) (lo : a.val≤v.val) (hi : v.val≤b.val) :
      (position A L a.val:ℝ)≤position A L v.val ∧
      (position A L v.val:ℝ)≤position A L a.val+M := by
    have x₁ := increment A L lo
    have x₂ := increment A L hi
    have x₃ := localized (L:=L) cap a.property ab
    change position A L b.val ≤ position A L a.val + M at x₃
    exact ⟨by exact_mod_cast (by omega : position A L a.val≤position A L v.val),
      by exact_mod_cast (by omega : position A L v.val≤position A L a.val+M)⟩
  obtain ⟨lx,ux⟩ := bound _ x.1 x.2
  obtain ⟨ly,uy⟩ := bound _ y.1 y.2
  obtain ⟨lz,uz⟩ := bound _ z.1 z.2
  change -2*(M:ℝ)≤_
  unfold score orientation
  split_ifs <;> linarith

/-- One signed observable pays for short triples; its full range depends
only on the number of sites times the chosen truncation length. -/
theorem score_budget {A : Finset ℕ} {w : Triples A→ℝ} {L : ℕ} {δ : ℝ} (_dp : 0≤δ)
    (obs : ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → |drift w g|≤δ) :
    ∑t,w t*score L t ≤ δ*(A.card*L) := by
  let C := (A.card:ℝ)*L
  have normalized (x:A) : (position A L x.val:ℝ)/C∈Set.Icc 0 1 := by
    constructor
    · dsimp [C]; positivity
    · by_cases cp : 0<C
      · exact (div_le_one cp).mpr (by dsimp [C]; exact_mod_cast width A L x.val)
      · have cn : 0≤C := by dsimp [C]; positivity
        rw [le_antisymm (le_of_not_gt cp) cn,div_zero]; norm_num
  have test := (le_abs_self _).trans (obs _ normalized)
  have norm : drift w (fun x => (position A L x.val:ℝ)/C)=(∑t,w t*score L t)/C := by
    unfold drift score
    rw [sum_div]
    apply sum_congr rfl
    intro t _
    ring
  rw [norm] at test
  by_cases cp : 0<C
  · exact (div_le_iff₀ cp).mp test
  · have cn : 0≤C := by dsimp [C]; positivity
    have cz := le_antisymm (le_of_not_gt cp) cn
    have points (x:A) : position A L x.val=0 := by
      have b := width A L x.val
      have z : A.card*L=0 := by dsimp [C] at cz; exact_mod_cast cz
      omega
    simp [score,points,show δ*((A.card:ℝ)*L)=0 by change δ*C=0; rw [cz,mul_zero]]


def meanSpan {A : Finset ℕ} (w : Triples A→ℝ) : ℝ := ∑t,w t*span t
def tail {A : Finset ℕ} (w : Triples A→ℝ) (L : ℕ) : ℝ :=
  ∑t,if L<span t then w t*span t else 0

/-- Each scale window consumes a separate part of the expected physical
span. The right tail is charged at a small rate using interval sparsity. -/
theorem shell {A : Finset ℕ} {k L R : ℕ} (cap : APFree k A) (lp : 0<L) (lr : L≤R)
    {w : Triples A→ℝ} (wp : ∀t,0≤w t) (ws : ∑t,w t=1) {η δ : ℝ} (ep : 0≤η) (dp : 0≤δ)
    (sparse : ∀n, R<n → L*(r k n:ℝ)≤η*n)
    (obs : ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → |drift w g|≤δ) :
    1 ≤ δ*(A.card*L) + (1/(L:ℝ)+2*η)*meanSpan w + 2*(tail w L-tail w R) := by
  have lpos : (0:ℝ)<L := by exact_mod_cast lp
  have point (t : Triples A) :
      1 ≤ score L t + (1/(L:ℝ)+2*η)*span t +
        2*((if L<span t then (span t:ℝ) else 0)-(if R<span t then (span t:ℝ) else 0)) := by
    have z := score_lower (L:=L) cap t
    have ep' : 0≤η*(span t:ℝ) := mul_nonneg ep (Nat.cast_nonneg _)
    by_cases low : span t≤L
    · rw [exact_small t low,signed_defect,ite_eq_right low.not_gt,ite_eq_right (low.trans lr).not_gt]
      have ge : 1≤|defect t| := (integral_gap t).elim (fun h => h.ge) (fun h => by linarith)
      have aux : 0≤(1/(L:ℝ)+2*η)*(span t:ℝ) := by positivity
      linarith
    · have ll : 1≤1/(L:ℝ)*span t := by
        rw [one_div,←div_eq_inv_mul]
        exact (one_le_div lpos).mpr (by exact_mod_cast (lt_of_not_ge low).le)
      rw [ite_eq_left (lt_of_not_ge low)]
      by_cases high : R<span t
      · rw [ite_eq_left high]
        have mid : (min (span t) (L*r k (span t)):ℝ)≤η*span t := by
          exact (show _≤(L:ℝ)*r k (span t) by exact_mod_cast min_le_right (span t) (L*r k (span t))).trans
            (sparse _ high)
        push_cast at z
        nlinarith only [z,mid,ll]
      · rw [ite_eq_right high]
        have mid : (min (span t) (L*r k (span t)):ℝ)≤span t := by
          exact_mod_cast min_le_left (span t) (L*r k (span t))
        push_cast at z mid
        nlinarith only [z,mid,ll,ep']
  have total := sum_le_sum (s:=univ) (fun t _ => mul_le_mul_of_nonneg_left (point t) (wp t))
  simp only [mul_one,ws] at total
  have eq : (∑t,w t * (score L t + (1/(L:ℝ)+2*η)*span t +
      2*((if L<span t then (span t:ℝ) else 0)-(if R<span t then (span t:ℝ) else 0)))) =
      (∑t,w t*score L t) + (1/(L:ℝ)+2*η)*meanSpan w + 2*(tail w L-tail w R) := by
    simp only [meanSpan,tail,mul_sub,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split_ifs <;> ring
  rw [eq] at total
  linarith only [total,score_budget (L:=L) dp obs]


private theorem tail_bounds {A : Finset ℕ} {w : Triples A→ℝ}
    (wp : ∀t,0≤w t) (L : ℕ) : 0≤tail w L ∧ tail w L≤meanSpan w := by
  constructor
  · apply sum_nonneg
    intro t _
    split_ifs
    · exact mul_nonneg (wp t) (Nat.cast_nonneg _)
    · exact le_rfl
  · apply sum_le_sum
    intro t _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (wp t) (Nat.cast_nonneg _)

/-- On any progression-free set, a probability with signed marginal
discrepancy small compared with the reciprocal set size must have arbitrarily
large expected physical span. The threshold depends only on k and C. -/
theorem unbounded_span {k : ℕ} (hk : 3≤k) (C : ℕ) :
    ∃M : ℕ, 0<M ∧ ∀ (A : Finset ℕ) (w : Triples A→ℝ) (δ : ℝ),
      APFree k A → (∀t,0≤w t) → (∑t,w t=1) → 0≤δ → δ*(A.card*M)≤1/4 →
      (∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → |drift w g|≤δ) →
      (C:ℝ)<meanSpan w := by
  let B := 16*(C+1)
  let η := 1/(B:ℝ)
  have bp : 0<B := by dsimp [B]; omega
  have ep : 0<η := by dsimp [η]; positivity
  let next (L : ℕ) := max (L+1) (ack (4*k+1) (k+⌈1/(η/(L+1))⌉₊))
  let S : ℕ→ℕ := Nat.rec (motive:=fun _ => ℕ) B (fun _ old => next old)
  have step (i : ℕ) : S i≤S (i+1) :=
    (Nat.le_succ _).trans (le_max_left ..)
  have mono : Monotone S := monotone_nat_of_le_succ step
  have lower (i : ℕ) : B≤S i := mono (Nat.zero_le i)
  refine ⟨S B,bp.trans_le (lower B),?_⟩
  intro A w δ cap wp ws dp budget obs
  by_contra! short
  have pos : 0≤meanSpan w := (tail_bounds wp 0).1.trans (tail_bounds wp 0).2
  have sparse (i n : ℕ) (hn : S (i+1)<n) : (S i:ℝ)*r k n≤η*n := by
    let L := S i
    have nn : ack (4*k+1) (k+⌈1/(η/(L+1))⌉₊) ≤ n :=
      (le_max_right ..).trans hn.le
    have den : (0:ℝ)<(L:ℝ)+1 := by positivity
    have z := (density_lt_of_ack hk (div_pos ep den) nn).le
    rw [div_mul_eq_mul_div] at z
    have b := (le_div_iff₀ den).mp z
    change (L:ℝ)*r k n≤η*n
    nlinarith only [b,Nat.cast_nonneg (r k n) (α:=ℝ)]
  have decrement (i : ℕ) (hi : i<B) : 1≤4*(tail w (S i)-tail w (S (i+1))) := by
    have pc := shell cap (bp.trans_le (lower i)) (step i) wp ws ep.le dp (sparse i) obs
    have b : δ*((A.card:ℝ)*S i)≤1/4 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mono hi.le)) (Nat.cast_nonneg A.card)) dp).trans budget
    have frac : 1/(S i:ℝ)≤η :=
      one_div_le_one_div_of_le (by exact_mod_cast bp) (by exact_mod_cast lower i)
    have f := mul_le_mul_of_nonneg_right frac pos
    have c := mul_le_mul_of_nonneg_left short ep.le
    have small : η*C≤1/16 := by
      dsimp [η]
      rw [one_div,←div_eq_inv_mul,div_le_iff₀ (by exact_mod_cast bp)]
      dsimp [B]; push_cast; linarith
    nlinarith only [pc,b,f,c,small]
  have decay (i : ℕ) (hi : i≤B) : (i:ℝ) ≤ 4*(tail w (S 0)-tail w (S i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := ih (by omega)
      have dec := decrement i (by omega)
      push_cast
      linarith
  have last := decay B le_rfl
  have rem := (tail_bounds wp (S B)).1
  have start := (tail_bounds wp (S 0)).2
  change ((16*(C+1):ℕ):ℝ)≤_ at last
  push_cast at last
  linarith


/-- Every distribution from the phase-rounding argument must transport mass
over arbitrarily large mean span on any sequence of fixed relative losses. -/
theorem near_max {k j : ℕ} (hk : 3≤k) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1)
    (small : 2≤ε*(2:ℝ)^j) (C : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (A : Finset ℕ), A⊆range N → APFree k A → A.Nonempty →
      (1-ε/4)*(r k N:ℝ)≤A.card → (r k (2*N):ℝ)≤2*(1-ε)*r k N →
      ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ (∑t,w t=1) ∧ ε/10<unitMass w ∧ (C:ℝ)<meanSpan w ∧
        ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
          2*meanGap w+(N/3^j:ℕ)*|drift w g|+(ε^2*r k N/120)*load w a<4-ε/5 := by
  obtain ⟨M,mp,force⟩ := unbounded_span hk C
  let b := 3^j
  have bp : 0<b := by dsimp [b]; positivity
  let α := 1/(32*b*M:ℝ)
  have pos : 0<α := by dsimp [α]; positivity
  filter_upwards [Filter.eventually_ge_atTop b,
    Filter.eventually_ge_atTop (ack (4*k+1) (k+⌈1/α⌉₊))] with N big sz
  intro A fit cap ne large bad
  obtain ⟨w,wp,ws,unit,obs⟩ := Erdos142PhaseDeformation.near_max hk fit cap ne ep e1 small large bad
  let H := N/b
  have hg : 0<H := (Nat.le_div_iff_mul_le bp).mpr (by simpa using big)
  have hr : (0:ℝ)<H := by exact_mod_cast hg
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have nbound : (N:ℝ)≤2*b*H := by
    have eq := Nat.mod_add_div N b
    have l := Nat.mod_lt N bp
    have le := Nat.le_mul_of_pos_right b hg
    change N%b+b*H=N at eq
    exact_mod_cast (show N≤2*b*H by rw [Nat.mul_assoc]; omega)
  have density := density_lt_of_ack hk pos sz
  change (r k N:ℝ)<1/(32*(b:ℝ)*M)*N at density
  rw [one_div,←div_eq_inv_mul,lt_div_iff₀ (by positivity)] at density
  have bigcard : 16*(A.card:ℝ)*M ≤ H := by
    have a := mul_le_mul_of_nonneg_right
      (show (A.card:ℝ)≤r k N by exact_mod_cast le_r fit cap) (by positivity : 0≤32*(b:ℝ)*M)
    apply (mul_le_mul_iff_right₀ br).mp
    nlinarith only [density,a,nbound]
  have budget : 4/(H:ℝ)*(A.card*M)≤1/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [bigcard]
  have dr (g : A→ℝ) (gg : ∀x,g x∈Set.Icc 0 1) : |drift w g|≤4/H := by
    obtain ⟨a,ha⟩ := ne
    have nz : 0≤meanGap w := sum_nonneg (fun t _ => mul_nonneg (wp t) (abs_nonneg _))
    have lv : 0≤load w ⟨a,ha⟩ := by
      apply sum_nonneg
      intro t _
      apply mul_nonneg (wp t)
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    have ob := obs g gg ⟨a,ha⟩
    change 2*meanGap w+(H:ℝ)*|drift w g|+_<4-ε/5 at ob
    apply (le_div_iff₀ hr).mpr
    nlinarith only [ob,nz,mul_nonneg (show 0≤ε^2*r k N/120 by positivity) lv,ep]
  exact ⟨w,wp,ws,unit,force A w _ cap wp ws (by positivity) budget dr,obs⟩

end Erdos142CompressedGaps
