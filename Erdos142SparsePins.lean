import Erdos142AffinePairs
import Erdos142UnitGap

/-! Uniform extension of arbitrary scattered prescribed sites, including
sites outside the interval from which the variable cap is chosen. -/
namespace Erdos142SparsePins
open Finset Filter Erdos142General Erdos142AffinePairs
open scoped Classical

def midpointRule (p : ℕ) : Rule := ⟨1,1,2*(p:ℤ),by decide,by decide⟩

def rules (P : Finset ℕ) := P.image anchor ∪ P.image midpointRule

def holes (P : Finset ℕ) :=
  (P×ˢP).image (fun z => 2*z.1-z.2) ∪ (P×ˢP).image (fun z => (z.1+z.2)/2)

private theorem midpoint_mem {P : Finset ℕ} {x y z : ℕ} (hx : x∈P) (hz : z∈P)
    (eq : x+z=2*y) : y∈holes P := by
  apply mem_union_right
  exact mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,by dsimp; omega⟩

private theorem endpoint_mem {P : Finset ℕ} {x y z : ℕ} (hy : y∈P) (hz : z∈P)
    (eq : x+z=2*y) : x∈holes P := by
  apply mem_union_left
  exact mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,by dsimp; omega⟩

/-- Avoiding two equations per pin and two images of pin pairs forbids
every mixed triple while allowing internal shorter progressions. -/
theorem adjoin {k : ℕ} (hk : 3≤k) {P D : Finset ℕ} (fp : APFree k P)
    (fd : APFree k D) (avoids : Avoids (rules P) D) (noHoles : ∀x∈D,x∉holes P) :
    APFree k (P∪D) := by
  have fromPin {p x y : ℕ} (hp : p∈P) (hx : x∈D) (hy : y∈D) (eq : p+y=2*x) : False := by
    apply avoids _ (mem_union_left _ (mem_image_of_mem anchor hp)) _ hx _ hy
    simp only [Rule.hits,anchor]
    omega
  have toPin {x p y : ℕ} (hp : p∈P) (hx : x∈D) (hy : y∈D) (eq : x+y=2*p) : False := by
    apply avoids _ (mem_union_right _ (mem_image_of_mem midpointRule hp)) _ hx _ hy
    simp only [Rule.hits,midpointRule]
    omega
  have edge {x y z : ℕ} (hx : x∈P∪D) (hy : y∈P∪D) (hz : z∈P∪D) (eq : x+z=2*y) : x∈P ↔ y∈P := by
    constructor
    · intro xp
      by_contra yn
      have yd := (mem_union.mp hy).resolve_left yn
      rcases mem_union.mp hz with zp|zd
      · exact noHoles y yd (midpoint_mem xp zp eq)
      · exact fromPin xp yd zd eq
    · intro yp
      by_contra xn
      have xd := (mem_union.mp hx).resolve_left xn
      rcases mem_union.mp hz with zp|zd
      · exact noHoles x xd (endpoint_mem yp zp eq)
      · exact toPin yp xd zd eq
  intro a d hit
  let f := fun i => a+i*d
  have triple (i : ℕ) (hi : i+2<k) : (f i∈P ↔ f (i+1)∈P) ∧ (f (i+1)∈P ↔ f (i+2)∈P) := by
    have eq : f i+f (i+2)=2*f (i+1) := by dsimp [f]; ring
    refine ⟨edge (hit i (by omega)) (hit (i+1) (by omega)) (hit (i+2) hi) eq,?_⟩
    exact (edge (hit (i+2) hi) (hit (i+1) (by omega)) (hit i (by omega)) (by rw [add_comm]; exact eq)).symm
  have successive {i : ℕ} (hi : i+1<k) : f i∈P ↔ f (i+1)∈P := by
    cases i with
    | zero => exact (triple 0 (by omega)).1
    | succ i => exact (triple i hi).2
  have same (i : ℕ) (hi : i<k) : f i∈P ↔ f 0∈P := by
    induction i with
    | zero => rfl
    | succ i ih => exact (successive hi).symm.trans (ih (by omega))
  by_cases base : f 0∈P
  · exact fp a d (fun i hi => (same i hi).mpr base)
  · exact fd a d (fun i hi => (mem_union.mp (hit i hi)).resolve_left (fun p => base ((same i hi).mp p)))

theorem holes_card (P : Finset ℕ) : (holes P).card≤2*P.card^2 := by
  have bound := (card_union_le ((P×ˢP).image (fun z => 2*z.1-z.2))
    ((P×ˢP).image (fun z => (z.1+z.2)/2))).trans (Nat.add_le_add card_image_le card_image_le)
  simpa only [holes,card_product,pow_two,two_mul] using bound

theorem rules_card (P : Finset ℕ) : (rules P).card≤2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

/-- Extend any prescribed k-free trace to a compatible cap from the
interval while also avoiding arbitrary forbidden sites. -/
theorem finite {k : ℕ} (hk : 3≤k) (N : ℕ) (P X : Finset ℕ) (fp : APFree k P) :
    ∃D⊆range N\X, Disjoint P D ∧ APFree k (P∪D) ∧
      r k N≤D.card+2*r k (2*P.card*r k N+2*P.card^2+X.card) := by
  classical
  obtain ⟨D,sub,free,avoid,cost⟩ := avoid_erasing hk N (rules P) (holes P∪X)
  have noholes {i} (h : i∈D) : i∉holes P := fun e => (Finset.mem_sdiff.mp (sub h)).2 (mem_union_left _ e)
  refine ⟨D,?_,?_,adjoin hk fp free avoid (fun _ h => noholes h),?_⟩
  · intro i hi
    obtain ⟨fit,nx⟩ := Finset.mem_sdiff.mp (sub hi)
    exact Finset.mem_sdiff.mpr ⟨fit,fun h => nx (mem_union_right _ h)⟩
  · apply disjoint_left.mpr
    intro i ip id
    exact noholes id (midpoint_mem ip ip (by omega))
  · have bd := Nat.mul_le_mul_right (r k N) (rules_card P)
    have sd := (card_union_le (holes P) X).trans (Nat.add_le_add_right (holes_card P) _)
    exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (r_mono k (by omega))) _)

/-- An explicit relative modulus, uniform in the location and diameter
of the prescribed positive and negative sites. -/
theorem scaled {k : ℕ} (hk : 3≤k) (N j : ℕ) (P X : Finset ℕ) (fp : APFree k P)
    (small : 3^j*(2*P.card*r k N+2*P.card^2+X.card)≤N) :
    ∃D⊆range N\X, Disjoint P D ∧ APFree k (P∪D) ∧ 2^j*(r k N-D.card)≤2*r k N := by
  obtain ⟨D,sub,sep,free,cost⟩ := finite hk N P X fp
  have grows (j m : ℕ) : 2^j*r k m≤r k (3^j*m) := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk _)
  refine ⟨D,sub,sep,free,?_⟩
  calc _ ≤ 2^j*(2*r k (2*P.card*r k N+2*P.card^2+X.card)) := Nat.mul_le_mul_left _ (by omega)
       _ = 2*(2^j*r k _) := by ring
       _ ≤ _ := Nat.mul_le_mul_left 2 ((grows _ _).trans (r_mono k small))

private def band (t : ℕ) (C : Finset ℕ) := C.image (t+·)

private theorem pin_pattern {C S : Finset ℕ} {d w : ℕ} (width : 2*w<d) (fit : C⊆range w)
    (good : APFree 3 C) (sub : S⊆C) : APFree 3 ((C\S)∪band d (C\S)∪band (2*d) S) := by
  let P := (C\S)∪band d (C\S)∪band (2*d) S
  have info {x : ℕ} (hx : x∈P) : ∃g≤2,∃a∈C,x=d*g+a ∧ (g=2 ↔ a∈S) := by
    rcases mem_union.mp hx with left|right
    · rcases mem_union.mp left with lo|mid
      · obtain ⟨xc,xs⟩ := Finset.mem_sdiff.mp lo
        exact ⟨0,by decide,x,xc,by simp,by simp [xs]⟩
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp mid
        obtain ⟨ac,as'⟩ := Finset.mem_sdiff.mp ha
        exact ⟨1,by decide,a,ac,by simp,by simp [as']⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp right
      exact ⟨2,by decide,a,sub ha,by ring,by simp [ha]⟩
  apply Erdos142UnitGap.free_of_cap
  intro x hx y hy z hz eq
  obtain ⟨g,gb,a,ha,rfl,ta⟩ := info hx
  obtain ⟨h,hb,b,hb',rfl,tb⟩ := info hy
  obtain ⟨l,lb,c,hc,rfl,tc⟩ := info hz
  have ab := mem_range.mp (fit ha)
  have bb := mem_range.mp (fit hb')
  have cb := mem_range.mp (fit hc)
  have mid : d*(g+l)+(a+c)=d*(2*h)+2*b := by nlinarith only [eq]
  have div := congrArg (·/d) mid
  have dp : 0<d := by omega
  simp only [Nat.mul_add_div dp,Nat.div_eq_of_lt (show a+c<d by omega),
    Nat.div_eq_of_lt (show 2*b<d by omega),Nat.add_zero] at div
  have ac : a+c=2*b := Nat.add_left_cancel (show d*(g+l)+(a+c)=d*(g+l)+2*b by rw [div]; rwa [div] at mid)
  obtain rfl := Erdos142UnitGap.of_free good _ ha _ hb' _ hc ac
  have ec : c=a := by omega
  obtain rfl := ec
  have tag₁ := ta.trans tb.symm
  have tag₂ := tc.trans tb.symm
  have eh : g=h := by omega
  rw [eh]

/-- The exterior compatibility pattern of a near-maximizer can be
prescribed on a sparse, progression-free probe set. Accepted probes work
jointly, and rejected probes each have two witnesses inside the cap. -/
theorem translated_trace {C S : Finset ℕ} {a N d w j : ℕ} (width : 2*w<d) (inside : a+d+w≤N) (fit : C⊆range w)
    (good : APFree 3 C) (sub : S⊆C)
    (budget : 3^j*(4*C.card*r 3 N+8*C.card^2)≤N) :
    ∃A⊆range N, APFree 3 (A∪S.image (a+2*d+·)) ∧ 2^j*(r 3 N-A.card)≤2*r 3 N ∧
      (∀c∈C\S,a+c∈A ∧ a+d+c∈A) ∧ (∀c∈C,APFree 3 (insert (a+2*d+c) A) ↔ c∈S) := by
  classical
  let U := band a (C\S)∪band (a+d) (C\S)
  let V := band (a+2*d) S
  let P := U∪V
  have fp : APFree 3 P := by
    have orig := pin_pattern width fit good sub
    convert Erdos142Erasure.shift_free (by decide : 0<3) orig a using 1
    simp only [P,U,V,band,Erdos142Erasure.shift,image_union,image_image,Function.comp_def]
    congr 2 <;> ext x <;> simp [Nat.add_comm,Nat.add_left_comm]
  have sz : P.card≤2*C.card := by
    have first := card_union_le (band a (C\S)) (band (a+d) (C\S))
    have next := card_union_le U V
    have tag₀ : (band a (C\S)).card≤(C\S).card := card_image_le
    have tag : (band (a+d) (C\S)).card≤(C\S).card := card_image_le
    have ee : V.card≤S.card := card_image_le
    have part := card_sdiff_add_card_eq_card sub
    change U.card≤_ at first
    change P.card≤_ at next
    omega
  have small : 3^j*(2*P.card*r 3 N+2*P.card^2+(∅ : Finset ℕ).card)≤N := by
    apply le_trans (Nat.mul_le_mul_left _ _) budget
    simp only [card_empty,add_zero]
    nlinarith only [Nat.mul_le_mul_right (r 3 N) sz,Nat.pow_le_pow_left sz 2]
  obtain ⟨D,subD,_,unionCap,cost⟩ := scaled (by decide : 3≤3) N j P ∅ fp small
  let A := D∪U
  have contain : D⊆A := subset_union_left
  have internal : A⊆range N := by
    intro x hx
    rcases mem_union.mp hx with hd|hu
    · exact (Finset.mem_sdiff.mp (subD hd)).1
    · rcases mem_union.mp hu with base|mid
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp base
        have := mem_range.mp (fit (Finset.mem_sdiff.mp hz).1)
        exact mem_range.mpr (by omega)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp mid
        have := mem_range.mp (fit (Finset.mem_sdiff.mp ha).1)
        exact mem_range.mpr (by omega)
  have all : APFree 3 (A∪V) := by
    convert unionCap using 1
    dsimp [A,P]
    ac_rfl
  have witnesses (c : ℕ) (hc : c∈C\S) : a+c∈A ∧ a+d+c∈A :=
    ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hc)),mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hc))⟩
  refine ⟨A,internal,all,(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card contain) _)).trans cost,
    witnesses,?_⟩
  intro c hc
  constructor
  · intro yes
    by_contra bad
    obtain ⟨lo,mid⟩ := witnesses c (Finset.mem_sdiff.mpr ⟨hc,bad⟩)
    have zero := yes (a+c) d (by
      intro t ht
      interval_cases t
      · simpa using (mem_insert_of_mem lo : a+c∈insert (a+2*d+c) A)
      · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using (mem_insert_of_mem mid : a+d+c∈insert (a+2*d+c) A)
      · simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc])
    omega
  · intro chosen z t hit
    apply all z t
    intro i hi
    rcases mem_insert.mp (hit i hi) with e|inA
    · exact mem_union_right _ (e ▸ mem_image_of_mem _ chosen)
    · exact mem_union_left _ inA

theorem trace {C S : Finset ℕ} {d w j : ℕ} (width : 2*w<d) (fit : C⊆range w)
    (good : APFree 3 C) (sub : S⊆C)
    (budget : 3^j*(4*C.card*r 3 (2*d)+8*C.card^2)≤2*d) :
    ∃A⊆range (2*d), APFree 3 (A∪S.image (2*d+·)) ∧ 2^j*(r 3 (2*d)-A.card)≤2*r 3 (2*d) ∧
      (∀c∈C\S,c∈A ∧ d+c∈A) ∧ (∀c∈C,APFree 3 (insert (2*d+c) A) ↔ c∈S) := by
  simpa only [zero_add] using translated_trace (a:=0) (N:=2*d) width (by omega) fit good sub budget

open scoped Topology in
/-- The relative loss tends to zero for every sequence of arbitrary pin
patterns and erasures whose combined finite budget is sublinear. -/
theorem asymptotic {k : ℕ} (hk : 3≤k) (P X : ℕ→Finset ℕ) (free : ∀N,APFree k (P N))
    (small : Tendsto (fun N : ℕ => ((2*(P N).card*r k N+2*(P N).card^2+(X N).card:ℕ):ℝ)/N) atTop (𝓝 0))
    (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop, ∃D⊆range N\X N,
      Disjoint (P N) D ∧ APFree k (P N∪D) ∧ (r k N:ℝ)≤D.card+ε*r k N := by
  obtain ⟨j,large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).eventually_ge_atTop (2/ε)).exists
  have threshold : (0:ℝ)<1/3^j := by positivity
  filter_upwards [small.eventually_lt_const threshold,eventually_gt_atTop 0] with N ratio np
  let M := 2*(P N).card*r k N+2*(P N).card^2+(X N).card
  change (M:ℝ)/N<1/3^j at ratio
  have bound : (3:ℝ)^j*M≤N := by
    have u := (div_lt_iff₀ (by exact_mod_cast np : (0:ℝ)<N)).mp ratio
    have v := mul_lt_mul_of_pos_left u (by positivity : 0<(3:ℝ)^j)
    convert v.le using 1
    field_simp
  have budget : 3^j*M≤N := by exact_mod_cast bound
  obtain ⟨D,sub,dis,fp,loss⟩ := scaled hk N j (P N) (X N) (free N) budget
  refine ⟨D,sub,dis,fp,?_⟩
  by_cases hi : D.card≤r k N
  · have cast : (2:ℝ)^j*((r k N:ℝ)-D.card)≤2*r k N := by
      rw [←Nat.cast_sub hi]
      exact_mod_cast loss
    have l := (div_le_iff₀ ep).mp large
    have z := mul_le_mul_of_nonneg_right l (show 0≤(r k N:ℝ)-D.card from sub_nonneg.mpr (Nat.cast_le.mpr hi))
    nlinarith only [z,mul_le_mul_of_nonneg_left cast ep.le]
  · exact (Nat.cast_le.mpr (le_of_not_ge hi)).trans (le_add_of_nonneg_right (mul_nonneg ep.le (Nat.cast_nonneg _)))

/-- One fixed near-maximizer in the right interval contains the whole
probe set. The near-maximizer on its left can then realize every desired
pattern of compatibility on those right-hand sites. -/
theorem paired_trace {C : Finset ℕ} {d w j : ℕ} (width : 2*w<d) (fit : C⊆range w)
    (good : APFree 3 C) (budget : 3^j*(4*C.card*r 3 (2*d)+8*C.card^2)≤2*d) :
    ∃ B⊆range (2*d), C⊆B ∧ APFree 3 B ∧ 2^j*(r 3 (2*d)-B.card)≤2*r 3 (2*d) ∧
      ∀S⊆C, ∃A⊆range (2*d), APFree 3 (A∪S.image (2*d+·)) ∧
      2^j*(r 3 (2*d)-A.card)≤2*r 3 (2*d) ∧ (∀c∈C,APFree 3 (insert (2*d+c) A) ↔ c∈S) := by
  have small : 3^j*(2*C.card*r 3 (2*d)+2*C.card^2+(∅ : Finset ℕ).card)≤2*d := by
    apply le_trans (Nat.mul_le_mul_left _ _) budget
    simp only [card_empty,add_zero]
    nlinarith
  obtain ⟨D,subD,_,fd,sz⟩ := scaled (by decide : 3≤3) (2*d) j C ∅ good small
  let B := C∪D
  have hd : D.card≤B.card := card_le_card subset_union_right
  refine ⟨B,union_subset (fit.trans (range_mono (by omega))) (subD.trans Finset.sdiff_subset),
    subset_union_left,fd,(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hd _)).trans sz,?_⟩
  intro S sub
  obtain ⟨A,subA,fa,count,_,precise⟩ := trace width fit good sub budget
  exact ⟨A,subA,fa,count,precise⟩

/-- Any right cap attaining half the maximum on [0,N) contains a
prescribed-size probe set in one of its first eight bands. Every Boolean
compatibility pattern on these sites occurs for a near-maximal left cap. -/
theorem every_right_cap {B : Finset ℕ} {N t m j : ℕ} (tp : 0<t) (lo : 9*t≤N) (fit : B⊆range N)
    (good : APFree 3 B) (near : r 3 N≤2*B.card) (many : 32*m+4*(N-9*t)≤r 3 N)
    (budget : 3^j*(4*m*r 3 N+8*m^2)≤N) :
    ∃ b<8, ∃ C⊆range t, C.card=m ∧ (∀c∈C,b*t+c∈B) ∧ ∀S⊆C,
      ∃A⊆range N, APFree 3 (A∪S.image (N+b*t+·)) ∧
      2^j*(r 3 N-A.card)≤2*r 3 N ∧ (∀c∈C,APFree 3 (insert (N+b*t+c) A) ↔ c∈S) := by
  classical
  let R := fun b => (range t).filter fun c => b*t+c∈B
  have rowCap (b : ℕ) : APFree 3 (R b) := by
    intro x d hit
    apply good (b*t+x) d
    intro i hi
    simpa only [Nat.add_assoc] using (mem_filter.mp (hit i hi)).2
  let rows := (range 9).biUnion (fun b => band (b*t) (R b))
  let tail := range N\range (9*t)
  have all : B⊆rows∪tail := by
    intro x hx
    by_cases short : x<9*t
    swap
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨fit hx,fun ex => short (mem_range.mp ex)⟩)
    apply mem_union_left
    have div := Nat.mod_add_div x t
    have eq : (x/t)*t+x%t=x := by rw [Nat.mul_comm,add_comm]; exact div
    have small : x/t<9 := (Nat.div_lt_iff_lt_mul tp).mpr (by simpa only [Nat.mul_comm] using short)
    exact mem_biUnion.mpr ⟨x/t,mem_range.mpr small,mem_image.mpr
      ⟨x%t,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ tp),by rw [eq]; exact hx⟩,eq⟩⟩
  have tailSize : tail.card=N-9*t := by
    have eq := card_sdiff_add_card_eq_card (range_mono lo)
    simpa only [card_range] using Nat.eq_sub_of_add_eq eq
  have rowsBound : rows.card≤∑b∈range 9,(R b).card := calc
    _ ≤ ∑b∈range 9,(band (b*t) (R b)).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun _ _ => card_image_le)
  have counts := (card_le_card all).trans (card_union_le rows tail)
  rw [tailSize] at counts
  have edge := le_r (filter_subset (fun c => 8*t+c∈B) (range t)) (rowCap 8)
  change (R 8).card≤r 3 t at edge
  have grow₁ := r_ternary 3 (by decide) t
  have grow₂ := r_ternary 3 (by decide) (3*t)
  rw [←Nat.mul_assoc] at grow₂
  change 2*r 3 (3*t)≤r 3 (9*t) at grow₂
  have monotone := r_mono 3 lo
  obtain ⟨b,bin,big⟩ := exists_max_image (range 8) (fun h => (R h).card) ⟨0,by decide⟩
  have left : (∑h∈range 8,(R h).card)≤8*(R b).card := by
    convert sum_le_sum (s:=range 8) big using 1
    simp
  rw [sum_range_succ] at rowsBound
  obtain ⟨C,subC,cardC⟩ := exists_subset_card_eq (s:=R b) (n:=m) (by omega)
  have cfit : C⊆range t := subC.trans (filter_subset ..)
  have bc := mem_range.mp bin
  refine ⟨b,bc,C,cfit,cardC,fun c hc => (mem_filter.mp (subC hc)).2,?_⟩
  intro S sub
  let h := max 3 (b+1)
  let d := h*t
  let a := N+b*t-2*d
  have hb₁ : 3≤h := le_max_left _ _
  have hb₂ : b+1≤h := le_max_right _ _
  have hb₃ : 2*h≤9+b := by dsimp [h]; rw [max_def]; split <;> omega
  have width : 2*t<d := by
    exact Nat.mul_lt_mul_of_pos_right (by omega : 2<h) tp
  have before : 2*d≤N+b*t := by
    have b := Nat.mul_le_mul_right t hb₃
    dsimp [d]
    nlinarith only [b,lo]
  have start : a+2*d=N+b*t := Nat.sub_add_cancel before
  have inside : a+d+t≤N := by
    have next := Nat.mul_le_mul_right t hb₂
    change a+h*t+t≤N
    change a+2*(h*t)=N+b*t at start
    nlinarith only [next,start]
  have cfree : APFree 3 C := fun x d hit => rowCap b x d (fun i hi => subC (hit i hi))
  obtain ⟨A,hA,full,sz,_,all⟩ := translated_trace (j:=j) width inside cfit cfree sub (cardC ▸ budget)
  exact ⟨A,hA,start ▸ full,sz,start ▸ all⟩

private theorem square_bound (N : ℕ) : N≤2*(r 3 N)^2 := by
  induction N using Nat.strong_induction_on with
  | ind N prev =>
    by_cases zero : N=0
    · simp [zero]
    have rp := Periodic.r_pos (k:=3) (by decide) (show 0<N by omega)
    by_cases small : N≤2
    · nlinarith only [small,Nat.pow_le_pow_left rp 2]
    let m := N/3
    have rem : N%3+3*m=N := Nat.mod_add_div _ _
    have pred : m<N := Nat.div_lt_self (by omega) (by decide)
    have tr := (r_ternary 3 (by decide) m).trans (r_mono 3 (show 3*m≤N by omega))
    by_cases one : m≤1
    · have mp := Periodic.r_pos (k:=3) (by decide) (show 0<m by omega)
      have rn : 2≤r 3 N := by omega
      have n6 : N≤5 := by omega
      nlinarith only [Nat.pow_le_pow_left rn 2,n6]
    · have u := prev m pred
      have n4 : N≤4*m := by omega
      nlinarith only [u,n4,Nat.pow_le_pow_left tr 2]

/-- Number of exterior probes available uniformly at relative loss
2/2^j, for all sufficiently large interval sizes. -/
noncomputable def probeCount (N j : ℕ) : ℕ := N/(128*3^j*r 3 N)

theorem probe_budget (j : ℕ) : ∀ᶠ N : ℕ in atTop, 0<N/9 ∧ 9*(N/9)≤N ∧
    32*probeCount N j+4*(N-9*(N/9))≤r 3 N ∧
    3^j*(4*probeCount N j*r 3 N+8*(probeCount N j)^2)≤N := by
  filter_upwards [(r_tendsto 3 (by decide)).eventually_ge_atTop 64,eventually_ge_atTop 9] with N large n9
  let R := r 3 N
  let m := probeCount N j
  have paid : m*(128*3^j*R)≤N := Nat.div_mul_le_self _ _
  have powPos : 1≤3^j := Nat.one_le_pow _ _ (by decide)
  have base : 128*R≤128*3^j*R := Nat.mul_le_mul_right _ (by omega)
  have rough := (Nat.mul_le_mul_left m base).trans paid
  have sq : N≤2*R^2 := square_bound _
  have many : 64*m≤R := by
    apply Nat.le_of_mul_le_mul_left (c:=2*R) _ (by dsimp [R]; omega)
    nlinarith only [rough,sq]
  have tail := Nat.mod_add_div N 9
  have rest := Nat.mod_lt N (by decide : 0<9)
  refine ⟨by omega,by omega,?_,?_⟩
  · change 32*m+4*(N-9*(N/9))≤R
    change 64≤R at large
    omega
  · change 3^j*(4*m*R+8*m^2)≤N
    have cr : m≤R := by omega
    calc _ ≤ 3^j*(12*m*R) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul_left m cr])
         _ ≤ m*(128*3^j*R) := by nlinarith only [Nat.zero_le (3^j*m*R)]
         _ ≤ N := paid

/-- At every sufficiently large length, every half-extremal right cap
contains floor(N/(128·3^j·r₃(N))) sites on which actual near-maximal left
caps realize all joint extension patterns, with relative loss ≤2/2^j. -/
theorem all_scale_profiles (j : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {B : Finset ℕ},
    B⊆range N → APFree 3 B → r 3 N≤2*B.card → ∃E⊆B,E.card=probeCount N j ∧
    ∀U⊆E, ∃A⊆range N, APFree 3 (A∪U.image (N+·)) ∧ 2^j*(r 3 N-A.card)≤2*r 3 N ∧
      (∀u∈E,APFree 3 (insert (N+u) A) ↔ u∈U) := by
  classical
  filter_upwards [probe_budget j] with N bounds
  intro B fit good near
  obtain ⟨tp,lo,enough,cost⟩ := bounds
  obtain ⟨b,_,C,_,sz,inside,tr⟩ := every_right_cap tp lo fit good near enough cost
  let o := b*(N/9)
  let E := C.image (o+·)
  have efit : E⊆B := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact inside z hz
  refine ⟨E,efit,(card_image_of_injective _ (add_right_injective o)).trans sz,?_⟩
  intro U hu
  let S := C.filter fun c => o+c∈U
  obtain ⟨A,af,unionCap,large,ok⟩ := tr S (filter_subset ..)
  have eq : S.image (N+o+·)=U.image (N+·) := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_,(mem_filter.mp hz).2,by omega⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨v,hv,ve⟩ := mem_image.mp (hu hz)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,ve ▸ hz⟩,by omega⟩
  refine ⟨A,af,eq ▸ unionCap,large,?_⟩
  intro u he
  obtain ⟨c,hc,rfl⟩ := mem_image.mp he
  simpa only [Nat.add_assoc,S,mem_filter,hc,true_and] using ok c hc

end Erdos142SparsePins
