import Erdos142UnitGap
import Erdos142PhaseDeformation

/-! Restrictions on signed midpoint certificates along a sorted chain. -/
noncomputable section
namespace Erdos142RankLocal
open Finset Erdos142General Erdos142UnitGap

/-- An integer progression of first differences of step one forces a genuine
midpoint before the index exceeds four times the square root of its first
difference. The doubled formula allows integer-valued quadratics directly. -/
theorem quadratic_length {A : Finset ℕ} (free : APFree 3 A)
    {a b m : ℕ} (v : ℕ→ℕ) (inside : ∀i≤m,v i∈A)
    (form : ∀i≤m, 2*v i+i=2*a+2*b*i+i^2) :
    m<4*b.sqrt+4 := by
  let t := b.sqrt+1
  have upper : b<t^2 := Nat.lt_succ_sqrt' _
  have lower : b.sqrt^2≤b := Nat.sqrt_le' _
  let j := t^2-b
  have split : j+b=t^2 := Nat.sub_add_cancel upper.le
  have idx : j+2*t+1≤4*b.sqrt+4 := by
    dsimp only [t] at split ⊢
    nlinarith only [split,lower]
  by_contra! long
  have n := form j (by omega)
  have y := form (j+t+1) (by omega)
  have z := form (j+2*t+1) (by omega)
  have e : v j+v (j+2*t+1)=2*v (j+t+1) := by nlinarith only [n,y,z,split]
  have same := of_free free _ (inside j (by omega)) _ (inside (j+t+1) (by omega)) _
    (inside (j+2*t+1) (by omega)) e
  have ht : 0<t := Nat.succ_pos _
  nlinarith

/-- A positive unit-curvature chain in a 3AP-free subset of the interval has
at most a constant times the cube root of the interval length in steps. -/
theorem quadratic_cube {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) (free : APFree 3 A)
    {a b m : ℕ} (v : ℕ→ℕ) (inside : ∀i≤m,v i∈A)
    (form : ∀i≤m,2*v i+i=2*a+2*b*i+i^2) :
    m^3≤64*(N+1) := by
  have width := quadratic_length free v inside form
  have top := mem_range.mp (fit (inside m le_rfl))
  have last := form m le_rfl
  have sq : (b.sqrt)^2≤b := Nat.sqrt_le' _
  have esq : m^2≤32*b+32 := by
    have pair := Nat.pow_le_pow_left width.le 2
    nlinarith only [pair,sq,sq_nonneg ((b.sqrt:ℤ)-1)]
  have md : m≤m^2 := Nat.le_self_pow (by decide) m
  have bn : b*m≤N := by nlinarith only [top,last,md]
  have span : m≤N+1 := by
    by_cases low : m≤2
    · have pos := mem_range.mp (fit (inside 0 (by omega))); omega
    · have many : 3*m≤m^2 := by nlinarith only [Nat.mul_le_mul_right m (show 3≤m by omega)]
      nlinarith only [top,last,many]
  nlinarith only [Nat.mul_le_mul_right m esq,bn,span]

private def primitive (u : ℕ→ℝ) (i : ℕ) := ∑j∈range i,u j

private theorem primitive_step (u : ℕ→ℝ) (i : ℕ) :
    primitive u (i+1)=primitive u i+u i := sum_range_succ ..

/-- A local antiderivative of clipped gaps, recentered by its forward
moving average so that its range is independent of the chain length. -/
def score (u : ℕ→ℝ) (L : ℝ) (t i : ℕ) : ℝ :=
  primitive u i+(t:ℝ)*L-(∑j∈range t,primitive u (i+j))/t

private theorem telescope (p : ℕ→ℝ) (i t : ℕ) :
    (∑j∈range t,p (i+1+j))+p i=(∑j∈range t,p (i+j))+p (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,sum_range_succ]
    have eq : i+1+t=i+(t+1) := by omega
    rw [eq]
    linarith

private theorem score_diff (u : ℕ→ℝ) (L : ℝ) {t : ℕ} (tp : 0<t) (i : ℕ) :
    score u L t (i+1)-score u L t i = u i-(primitive u (i+t)-primitive u i)/t := by
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  unfold score
  rw [primitive_step]
  field_simp
  have z := telescope (primitive u) i t
  linarith

theorem score_second (u : ℕ→ℝ) (L : ℝ) {t : ℕ} (tp : 0<t) (i : ℕ) :
    score u L t i+score u L t (i+2)-2*score u L t (i+1) =
      u (i+1)-u i-(u (i+t)-u i)/t := by
  have z₀ := score_diff u L tp i
  have z₁ := score_diff u L tp (i+1)
  rw [show i+1+t=i+t+1 by omega,primitive_step,primitive_step] at z₁
  simp only [div_eq_mul_inv] at z₀ z₁ ⊢
  linarith

theorem score_bounds {u : ℕ→ℝ} {L : ℝ} (lp : 0≤L)
    (ub : ∀ i,0≤u i ∧ u i≤L) {t : ℕ} (tp : 0<t) (i : ℕ) :
    0≤score u L t i ∧ score u L t i≤(t:ℝ)*L := by
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have localp (j : ℕ) : primitive u i≤primitive u (i+j) ∧
      primitive u (i+j)≤primitive u i+(j:ℝ)*L := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [←Nat.add_assoc,primitive_step,Nat.cast_add_one]
      constructor <;> linarith [ih.1,ih.2,(ub (i+j)).1,(ub (i+j)).2]
  have lower : (∑_j∈range t,primitive u i)≤∑j∈range t,primitive u (i+j) :=
    sum_le_sum (fun j _ => (localp j).1)
  have upper : (∑j∈range t,primitive u (i+j))≤∑_j∈range t,(primitive u i+t*L) := by
    apply sum_le_sum
    intro j hj
    have le : (j:ℝ)≤t := by exact_mod_cast (mem_range.mp hj).le
    exact (localp j).2.trans (add_le_add_right (mul_le_mul_of_nonneg_right le lp) _)
  simp only [sum_const,card_range,nsmul_eq_mul] at lower upper
  unfold score
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ tr).mpr (by linarith only [upper]))
  · have b := (le_div_iff₀ tr).mpr (by linarith only [lower] :
      primitive u i*t≤∑j∈range t,primitive u (i+j))
    linarith

/-- For ordered rank triples the sign of the true midpoint defect is the
sign of the difference of the adjacent physical gaps. -/
def gapSign (gap : ℕ→ℕ) (i : ℕ) : ℝ := if gap (i+1)<gap i then -1 else 1

private theorem clipped_gain (gap : ℕ→ℕ) {L : ℕ} (lp : 0<L) (i : ℕ)
    (diff : gap (i+1)≠gap i) :
    1-(gap i:ℝ)/L ≤ gapSign gap i*((min (gap (i+1)) L:ℕ)-(min (gap i) L:ℕ):ℝ) := by
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have r : 0≤(gap i:ℝ)/L := by positivity
  by_cases h : gap i<L
  · have g : 1≤gapSign gap i*((min (gap (i+1)) L:ℕ)-(min (gap i) L:ℕ):ℝ) := by
      rw [min_eq_left h.le]
      unfold gapSign
      split_ifs with d
      · rw [min_eq_left (by omega)]
        have g : (gap (i+1):ℝ)+1≤gap i := by exact_mod_cast d
        linarith
      · have g : gap i+1≤min (gap (i+1)) L := by omega
        have z : (gap i:ℝ)+1≤min (gap (i+1)) L := by exact_mod_cast g
        linarith
    linarith
  · have l : (1:ℝ)≤(gap i:ℝ)/L := (one_le_div lr).mpr (by exact_mod_cast le_of_not_gt h)
    have g : 0≤gapSign gap i*((min (gap (i+1)) L:ℕ)-(min (gap i) L:ℕ):ℝ) := by
      unfold gapSign
      split_ifs with d
      · have z : (min (gap (i+1)) L:ℝ)≤min (gap i:ℝ) L := min_le_min_right _ (by exact_mod_cast d.le)
        push_cast; linarith
      · have z : (min (gap i) L:ℝ)≤min (gap (i+1):ℝ) L := min_le_min_right _ (by exact_mod_cast le_of_not_gt d)
        push_cast; linarith
    linarith

private theorem local_gain (gap : ℕ→ℕ) {L t : ℕ} (lp : 0<L) (tp : 0<t) (i : ℕ)
    (nonzero : gap (i+1)≠gap i) :
    let u (j : ℕ) : ℝ := min (gap j) L
    let f := score u L t
    1-(L:ℝ)/t-(gap i:ℝ)/L≤gapSign gap i*(f i+f (i+2)-2*f (i+1)) := by
  intro u f
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have bounds (j : ℕ) : 0≤u j ∧ u j≤L := ⟨by dsimp [u]; positivity,min_le_right ..⟩
  have diff := score_second u L tp i
  change f i+f (i+2)-2*f (i+1)=_ at diff
  have core := clipped_gain gap lp i nonzero
  push_cast at core
  change 1-(gap i:ℝ)/L ≤ gapSign gap i*(u (i+1)-u i) at core
  have slack : gapSign gap i*((u (i+t)-u i)/t)≤(L:ℝ)/t := by
    unfold gapSign
    split_ifs <;> field_simp <;> linarith [(bounds i).1,(bounds i).2,(bounds (i+t)).1,(bounds (i+t)).2]
  rw [diff,mul_sub]
  linarith only [core,slack]

/-- For weights on successive triples, small signed imbalance forces a
tradeoff between the maximum point weight and the total physical length.
The same statement bounds the mass of a general law on successive triples
by charging the other triples to the discrepancy parameter. -/
theorem consecutive {n L t : ℕ} (lp : 0<L) (tp : 0<t) (gap : ℕ→ℕ) (w : ℕ→ℝ)
    (nonzero : ∀i<n,gap (i+1)≠gap i) {κ δ : ℝ}
    (mass : ∀i<n,0≤w i ∧ w i≤κ)
    (imb : ∀g:ℕ→ℝ, (∀i, g i∈Set.Icc 0 1) →
      ∑i∈range n,w i*gapSign gap i*(g i+g (i+2)-2*g (i+1))≤δ) :
    (1-(L:ℝ)/t)*(∑i∈range n,w i) ≤
      δ*((t:ℝ)*L)+(κ/(L:ℝ))*(∑i∈range n,(gap i:ℝ)) := by
  let u (i : ℕ) : ℝ := min (gap i) L
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have bounds (i : ℕ) : 0≤u i ∧ u i≤L := ⟨by dsimp [u]; positivity, min_le_right ..⟩
  let f := score u L t
  let K := (t:ℝ)*L
  have kp : 0<K := mul_pos tr lr
  have fb (i : ℕ) : 0≤f i ∧ f i≤K := score_bounds lr.le bounds tp i
  have gtest := imb (fun i => f i/K) (fun i => ⟨div_nonneg (fb i).1 kp.le,(div_le_one kp).mpr (fb i).2⟩)
  have scale : (∑i∈range n,w i*gapSign gap i*(f i/K+f (i+2)/K-2*(f (i+1)/K))) =
      (∑i∈range n,w i*gapSign gap i*(f i+f (i+2)-2*f (i+1)))/K := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [scale] at gtest
  have obs := (div_le_iff₀ kp).mp gtest
  have each (i : ℕ) (hi : i<n) :
      (1-(L:ℝ)/t)*w i ≤ w i*gapSign gap i*(f i+f (i+2)-2*f (i+1))+
        κ/(L:ℝ)*(gap i) := by
    have gain := local_gain gap lp tp i (nonzero i hi)
    change 1-(L:ℝ)/t-(gap i:ℝ)/L≤gapSign gap i*(f i+f (i+2)-2*f (i+1)) at gain
    have pay := mul_le_mul_of_nonneg_right (mass i hi).2 (by positivity : 0≤(gap i:ℝ)/L)
    have z := mul_le_mul_of_nonneg_left gain (mass i hi).1
    simp only [div_eq_mul_inv] at z pay ⊢
    nlinarith only [z,pay]
  have total := sum_le_sum (s:=range n) (fun i hi => each i (mem_range.mp hi))
  rw [←mul_sum,sum_add_distrib,←mul_sum] at total
  linarith only [total,obs]

open Erdos142Deformation
open scoped Classical

def rank {A : Finset ℕ} (a : A) : ℕ := ((A.orderIsoOfFin rfl).symm a).val

def consecutiveTriple {A : Finset ℕ} (v : Triples A) : Prop :=
  let x := rank v.val.1
  let y := rank v.val.2.1
  let z := rank v.val.2.2
  (x+1=y ∧ y+1=z) ∨ (z+1=y ∧ y+1=x)

private def site (A : Finset ℕ) (N i : ℕ) :=
  if h : i<A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else N

private theorem site_rank {A : Finset ℕ} (N : ℕ) (a : A) :
    site A N (rank a)=a.val := by
  unfold site rank
  rw [dite_eq_left (Fin.isLt _)]
  exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply a)

private theorem site_mono {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) : Monotone (site A N) := by
  intro i j ij
  unfold site
  split_ifs with smalli smallj smallj
  · exact (A.orderEmbOfFin rfl).monotone (by exact ij)
  · exact (mem_range.mp (fit (A.orderEmbOfFin_mem rfl _))).le
  · omega
  · rfl

private theorem charge_sum {A : Finset ℕ} {N : ℕ} (fit : A⊆range N) :
    ∑a:A, ((site A N (rank a+1)-site A N (rank a):ℕ):ℝ)≤N := by
  let f := site A N
  let u (j : ℕ) := f (j+1)-f j
  have acc (n : ℕ) : (∑i∈range n,u i)+f 0=f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have := site_mono fit (Nat.le_succ n)
      change f n≤f (n+1) at this
      dsimp only [u] at ih ⊢
      omega
  have eq : ∑a:A, (u (rank a):ℝ)=∑i:Fin A.card,(u i.val:ℝ) :=
    (A.orderIsoOfFin rfl).symm.toEquiv.sum_comp (fun i => (u i.val:ℝ))
  change ∑a:A,(u (rank a):ℝ)≤N
  rw [eq,Fin.sum_univ_eq_sum_range (fun i : ℕ => (u i:ℝ))]
  have endpt : f A.card=N := by simp [f,site]
  exact_mod_cast (by have := acc A.card; omega : ∑i∈range A.card,u i≤N)

private theorem load_charge {A : Finset ℕ} (w : Triples A→ℝ) (c : A→ℝ) :
    (∑t,w t*(c t.val.1+c t.val.2.1+c t.val.2.2))=∑a:A,load w a*c a := by
  classical
  unfold load
  simp only [sum_mul]
  rw [sum_comm (s:=univ (α:=A))]
  apply sum_congr rfl
  intro v _
  simp [Pi.single_apply,mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul]

/-- Mass outside the triples formed by three distinct consecutive ranks. -/
def outsideMass {A : Finset ℕ} (w : Triples A→ℝ) : ℝ :=
  ∑v,if consecutiveTriple v then 0 else w v

/-- The raw signed distribution must use triples beyond the two immediate
neighbors. The estimate simultaneously uses its imbalance and maximum site
load and requires no assumptions on the distances of the remaining triples. -/
theorem outside {A : Finset ℕ} {N L t : ℕ} (fit : A⊆range N) (lp : 0<L) (tp : 0<t)
    {w : Triples A→ℝ} (wp : ∀v,0≤w v) (ws : ∑v,w v=1) {κ δ : ℝ} (kp : 0≤κ)
    (charge : ∀a,load w a≤κ)
    (test : ∀g:A→ℝ, (∀a,g a∈Set.Icc 0 1) → drift w g≤δ) :
    1-(L:ℝ)/t≤δ*((t:ℝ)*L)+(κ/(L:ℝ))*N+(2*((t:ℝ)*L)+1)*outsideMass w := by
  let p := site A N
  let gap (i : ℕ) := p (i+1)-p i
  let u (i : ℕ) : ℝ := min (gap i) L
  let f := score u L t
  let K := (t:ℝ)*L
  let c (a : A) : ℝ := gap (rank a)
  let h (a : A) := f (rank a)
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have kr : 0<K := mul_pos tr lr
  have ub (i : ℕ) : 0≤u i ∧ u i≤L := ⟨by dsimp [u]; positivity,min_le_right ..⟩
  have hb (a : A) : 0≤h a ∧ h a≤K := score_bounds lr.le ub tp _
  have cp (a : A) : 0≤c a := Nat.cast_nonneg _
  have obs := test (fun a => h a/K) (fun a => ⟨div_nonneg (hb a).1 kr.le,(div_le_one kr).mpr (hb a).2⟩)
  have scale : drift w (fun a => h a/K)=drift w h/K := by
    unfold drift
    rw [sum_div]
    apply sum_congr rfl
    intro v _
    ring
  rw [scale] at obs
  have observed := (div_le_iff₀ kr).mp obs
  let cost (v : Triples A) := c v.val.1+c v.val.2.1+c v.val.2.2
  let val (v : Triples A) := orientation v*(h v.val.1+h v.val.2.2-2*h v.val.2.1)
  have start (i : ℕ) : p i+gap i=p (i+1) := by
    have := site_mono fit (Nat.le_succ i)
    change p i≤p (i+1) at this
    dsimp only [gap]; omega
  have localbound (x y z : A) (s : ℝ) (hx : rank x+1=rank y) (hy : rank y+1=rank z)
      (ne : x.val+z.val≠2*y.val) (se : s=if x.val+z.val<2*y.val then -1 else 1) :
      1-(L:ℝ)/t-c x/L ≤ s*(h x+h z-2*h y) := by
    let i := rank x
    have idx : rank y=i+1 := hx.symm
    have idz : rank z=i+2 := by omega
    have px : p i=x.val := site_rank _ _
    have py : p (i+1)=y.val := idx ▸ site_rank _ _
    have pz : p (i+2)=z.val := idz ▸ site_rank _ _
    have e₁ := start i
    have e₂ := start (i+1)
    change p (i+1)+gap (i+1)=p (i+2) at e₂
    rw [px,py] at e₁
    rw [py,pz] at e₂
    have nz : gap (i+1)≠gap i := by omega
    have ss : s=gapSign gap i := by
      rw [se]
      unfold gapSign
      by_cases d : x.val+z.val<2*y.val
      · rw [ite_eq_left d,ite_eq_left (show gap (i+1)<gap i by omega)]
      · rw [ite_eq_right d,ite_eq_right (show ¬gap (i+1)<gap i by omega)]
    dsimp only [h]
    rw [ss,idx,idz]
    exact local_gain gap lp tp i nz
  have each (v : Triples A) :
      1-(L:ℝ)/t ≤ val v+cost v/L+(if consecutiveTriple v then 0 else 2*K+1) := by
    let x := v.val.1
    let y := v.val.2.1
    let z := v.val.2.2
    change 1-(L:ℝ)/t≤orientation v*(h x+h z-2*h y)+(c x+c y+c z)/L+_
    by_cases good : consecutiveTriple v
    · rw [ite_eq_left good,add_zero]
      rcases good with ⟨ox,oy⟩|⟨oz,oy⟩
      · have g := localbound x y z (orientation v) ox oy v.property rfl
        have d := div_nonneg (add_nonneg (cp y) (cp z)) lr.le
        simp only [div_eq_mul_inv] at g d ⊢
        linarith only [g,d]
      · have n : z.val+x.val≠2*y.val := by simpa [Nat.add_comm] using v.property
        have s : orientation v=if z.val+x.val<2*y.val then -1 else 1 := by
          change (if x.val+z.val<2*y.val then _ else _)=_; rw [Nat.add_comm x.val]
        have g := localbound z y x _ oz oy n s
        have d := div_nonneg (add_nonneg (cp x) (cp y)) lr.le
        simp only [div_eq_mul_inv] at g d ⊢
        linarith only [g,d]
    · rw [ite_eq_right good]
      have budget : 0≤(c x+c y+c z)/L := div_nonneg (add_nonneg (add_nonneg (cp x) (cp y)) (cp z)) lr.le
      have sign : orientation v=1 ∨ orientation v= -1 := by unfold orientation; split_ifs <;> simp
      rcases sign with sign|sign <;> rw [sign] <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2,
        (hb z).1,(hb z).2,show 0≤(L:ℝ)/t by positivity]
  have pay : (∑v,w v*cost v)≤κ*N := by
    rw [show (∑v,w v*cost v)=∑a:A,load w a*c a from load_charge w c]
    calc
      _ ≤ ∑a:A,κ*c a := sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (charge a) (cp a))
      _ = _ := mul_sum .. |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (charge_sum fit) kp
  have all := sum_le_sum (s:=univ) (fun v _ => mul_le_mul_of_nonneg_left (each v) (wp v))
  have left : (∑v,w v*(1-(L:ℝ)/t))=1-(L:ℝ)/t := by rw [←sum_mul,ws,one_mul]
  rw [left] at all
  have charges : (∑v,w v*(cost v/L))=(∑v,w v*cost v)/L := by
    rw [sum_div]; apply sum_congr rfl; intro i _; ring
  have ext : (∑v,w v*(if consecutiveTriple v then 0 else 2*K+1)) =
      (2*K+1)*outsideMass w := by
    unfold outsideMass
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    split_ifs <;> ring
  simp only [mul_add,sum_add_distrib] at all
  rw [charges,ext] at all
  change 1-(L:ℝ)/t≤drift w h+(∑v,w v*cost v)/L+(2*K+1)*outsideMass w at all
  have lim := div_le_div_of_nonneg_right pay lr.le
  simp only [div_eq_mul_inv] at all lim ⊢
  change drift w h≤δ*((t:ℝ)*L) at observed
  dsimp only [K] at all
  nlinarith only [all,observed,lim]

/-- The ternary product bound alone suffices for the quadratic scale
comparison needed in the rank estimate. -/
theorem square_growth {k : ℕ} (hk : 3≤k) (D : ℕ) :
    ∀ N≥3^(9*D+1), D*N≤(r k N)^2 := by
  intro N hn
  have np : 0<N := lt_of_lt_of_le (by positivity) hn
  let j := Nat.log 3 N
  have jl : 9*D+1≤j := Nat.le_log_of_pow_le (by decide) hn
  have low : 3^j≤N := Nat.pow_log_le_self _ np.ne'
  have up : N≤3^j*3 := (Nat.lt_pow_succ_log_self (by decide : 1<3) N).le.trans_eq (pow_succ 3 j)
  have bin (i : ℕ) : (i+3)*3^i≤3*4^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_right 4 ih,Nat.zero_le (i*3^i)]
  have d : D*N≤4^j := by
    nlinarith only [Nat.mul_le_mul_right (3^j) jl,bin j,Nat.mul_le_mul_left D up,Nat.zero_le (3^j)]
  have positive : 0<N/3^j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using low)
  have rpos := Erdos142General.Periodic.r_pos (k:=k) (by omega) positive
  have s := Erdos142Summatory.small_scale (N:=N) hk j
  have two : 2^j≤r k N := (Nat.le_mul_of_pos_right _ rpos).trans s
  have poweq : (2^j)^2=4^j := by rw [←pow_mul (2:ℕ),Nat.mul_comm j 2,pow_mul]; rfl
  exact d.trans (poweq ▸ Nat.pow_le_pow_left two 2)

theorem outside_explicit {A : Finset ℕ} {N L : ℕ} (fit : A⊆range N) (lp : 0<L)
    {w : Triples A→ℝ} (wp : ∀v,0≤w v) (ws : ∑v,w v=1) {κ δ : ℝ} (kp : 0≤κ)
    (charge : ∀a,load w a≤κ)
    (test : ∀g:A→ℝ, (∀a,g a∈Set.Icc 0 1) → drift w g≤δ)
    (pay : 4*κ*N≤L) (small : 16*δ*(L:ℝ)^2≤1) :
    1≤36*(L:ℝ)^2*outsideMass w := by
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have g := outside (t:=4*L) fit lp (by positivity) wp ws kp charge test
  push_cast at g
  have ratio : (L:ℝ)/(4*L)=1/4 := by field_simp
  rw [ratio] at g
  have c : κ/(L:ℝ)*N≤1/4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ lr).mpr
    linarith only [pay]
  have m : 0≤outsideMass w := sum_nonneg (fun v _ => by split_ifs <;> simp [wp])
  have l : (1:ℝ)≤L := by exact_mod_cast lp
  have more : 0≤((L:ℝ)^2-1)*outsideMass w := mul_nonneg (by nlinarith [sq_nonneg ((L:ℝ)-1)]) m
  nlinarith only [g,c,small,more]

/-- At every sufficiently large bad scale, each near-maximizer carries a
single signed law with positive unit mass and quantitative nonlocal rank
mass. The latter is at least a constant times the squared extremal density. -/
theorem near_max {k j : ℕ} (hk : 3≤k) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1)
    (small : 2≤ε*(2:ℝ)^j) (B : ℕ) (budget : 1920≤(B:ℝ)*ε^2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀A : Finset ℕ, A⊆range N → APFree k A → A.Nonempty →
      (1-ε/4)*(r k N:ℝ)≤A.card → (r k (2*N):ℝ)≤2*(1-ε)*r k N →
      ∃w : Triples A→ℝ, (∀v,0≤w v) ∧ ∑v,w v=1 ∧ ε/10<unitMass w ∧
        (r k N:ℝ)^2≤36*((B:ℝ)+1)^2*(N:ℝ)^2*outsideMass w ∧
        ∀g:A→ℝ, (∀a,g a∈Set.Icc 0 1) → ∀a:A,
          2*meanGap w+(N/3^j:ℕ)*|drift w g|+(ε^2*r k N/120)*load w a < 4-ε/5 := by
  let b := 3^j
  let D := 128*b*(B+1)^2
  have bp : 0<b := by dsimp [b]; positivity
  have br : (0:ℝ)<b := by exact_mod_cast bp
  filter_upwards [Filter.eventually_ge_atTop (3^(9*D+1)),Filter.eventually_ge_atTop (2*b)] with N big bnd
  intro A fit free ne size loss
  obtain ⟨w,wp,ws,unit,obs⟩ := Erdos142PhaseDeformation.near_max hk fit free ne ep e1 small size loss
  refine ⟨w,wp,ws,unit,?_,obs⟩
  let R : ℝ := r k N
  let H := N/b
  let L := ⌈(B:ℝ)*N/R⌉₊
  have rp : 0<R := by dsimp only [R]; exact_mod_cast ne.card_pos.trans_le (le_r fit free)
  have nr : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have Bp : 0<B := by
    by_contra! zero
    have Bz : B=0 := by omega
    norm_num [Bz] at budget
  have lpositive : 0<(B:ℝ)*N/R := by positivity
  have lp : 0<L := Nat.ceil_pos.mpr lpositive
  have hp : 0<H := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have hr : (0:ℝ)<H := by exact_mod_cast hp
  have re : R≤N := by
    obtain ⟨V,sub,_,e⟩ := r_spec (k:=k) (by omega) N
    dsimp only [R]
    exact_mod_cast (show r k N≤N by simpa [←e] using card_le_card sub)
  have llo : (B:ℝ)*N≤(L:ℝ)*R := (div_le_iff₀ rp).mp (Nat.le_ceil _)
  have lhi : (L:ℝ)*R≤((B:ℝ)+1)*N := by
    have z := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one lpositive.le) rp
    rw [add_mul,div_mul_cancel₀ _ rp.ne',one_mul] at z
    linarith
  have square : ((D:ℕ):ℝ)*N≤R^2 := by dsimp only [R]; exact_mod_cast square_growth hk D N big
  dsimp only [D] at square
  push_cast at square
  have pad : (N:ℝ)≤2*(b:ℝ)*H := by
    have z := Nat.lt_mul_div_succ N bp
    have : N≤2*b*H := by
      change N<b*(H+1) at z
      nlinarith only [z,Nat.mul_le_mul_left b hp]
    exact_mod_cast this
  have lsq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) rp.le) lhi
  have rr : (L:ℝ)^2*(128*b)≤N := by
    have z := mul_le_mul_of_nonneg_left square (sq_nonneg (L:ℝ))
    have y : (0:ℝ)<((B:ℝ)+1)^2*N := by positivity
    apply (mul_le_mul_iff_left₀ y).mp
    nlinarith only [z,lsq]
  have smalltest : 16*(4/(H:ℝ))*(L:ℝ)^2≤1 := by
    have z : 64*(L:ℝ)^2≤H := by
      apply (mul_le_mul_iff_left₀ br).mp
      linarith only [rr,pad]
    field_simp
    linarith
  let K := ε^2*R/120
  have kr : 0<K := by dsimp [K]; positivity
  have mpos : 0≤meanGap w := sum_nonneg (fun (v : Triples A) _ => mul_nonneg (wp v) (abs_nonneg (defect v)))
  have lpw (a : A) : 0≤load w a := by
    apply sum_nonneg
    intro v _
    apply mul_nonneg (wp v)
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have test (g : A→ℝ) (gg : ∀a,g a∈Set.Icc 0 1) : drift w g≤4/(H:ℝ) := by
    obtain ⟨a,ha⟩ := ne
    have z := obs g gg ⟨a,ha⟩
    change 2*meanGap w+(H:ℝ)*|drift w g|+K*load w ⟨a,ha⟩<4-ε/5 at z
    apply (le_div_iff₀ hr).mpr
    nlinarith only [z,mpos,mul_nonneg kr.le (lpw ⟨a,ha⟩),ep,
      mul_le_mul_of_nonneg_left (le_abs_self (drift w g)) hr.le]
  have charge (a : A) : load w a≤4/K := by
    have z := obs 0 (fun _ => ⟨le_rfl,zero_le_one⟩) a
    change 2*meanGap w+(H:ℝ)*|drift w 0|+K*load w a<4-ε/5 at z
    exact (le_div_iff₀ kr).mpr (by nlinarith only [z,mpos,ep,mul_nonneg hr.le (abs_nonneg (drift w 0))])
  have pay : 4*(4/K)*(N:ℝ)≤L := by
    field_simp
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left llo (sq_nonneg ε),
      mul_le_mul_of_nonneg_right budget nr.le]
  have nonlocal := outside_explicit fit lp wp ws (by positivity) charge test pay smalltest
  have mass_nonneg : 0≤outsideMass w := sum_nonneg (fun v _ => by split_ifs <;> simp [wp])
  have z := mul_le_mul_of_nonneg_right nonlocal (sq_nonneg R)
  have y := mul_le_mul_of_nonneg_right lsq (mul_nonneg (by norm_num : (0:ℝ)≤36) mass_nonneg)
  change R^2≤_
  nlinarith only [z,y]

end Erdos142RankLocal
