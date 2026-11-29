import Erdos142InsertedDigit
import Erdos142GeneralUpper

/-! Duplicating one window incurs a single possible nonzero midpoint defect
at each crossing. A missing defect also permits inserting an arbitrary
progression-free digit set into all fibers. -/
noncomputable section
namespace Erdos142WindowCopies
open Finset Erdos142General Erdos142DefectPatterns
open scoped Classical

def Excludes (q : ℕ) (A : Finset ℕ) :=
  ∀x∈A,∀y∈A,∀z∈A, x+z≠2*y+q ∧ x+z+q≠2*y

private def before (A : Finset ℕ) (c q : ℕ) := A.filter (·<c+q)
private def after (A : Finset ℕ) (c : ℕ) := A.filter (c≤·)
private def source (c q y : ℕ) := if y<c+q then y else y-q

/-- A spatially ordered triple of defect ±q straddles the cut in the
duplicated interval. The thresholds on each color are in source coordinates. -/
def CrossAt (q c x y z : ℕ) : Prop :=
    (x<c+q ∧ y<c+q ∧ c≤z ∧ x≤y ∧ y≤z+q ∧ x+z+q=2*y) ∨
    (x<c+q ∧ c≤y ∧ c≤z ∧ x≤y+q ∧ y≤z ∧ x+z=2*y+q)

def Crossing (q c : ℕ) (A : Finset ℕ) := ∃x∈A,∃y∈A,∃z∈A,CrossAt q c x y z

def crossingSupports (q c : ℕ) (A : Finset ℕ) :=
  A.powerset.filter (fun T=>∃ x y z,T={x,y,z} ∧ CrossAt q c x y z)

/-- If no triple crosses one prescribed cut, its window can be duplicated
at the cost of exactly q additional sites in the ambient interval. -/
theorem splice_at {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (q c : ℕ) (avoids : ¬ Crossing q c A) :
    A.card+(A ∩ Ico c (c+q)).card ≤ r k (N+q) := by
  let L := before A c q
  let R := after A c
  let Y := L ∪ R.image (·+q)
  have left {y : ℕ} (hy : y∈L) : y∈A ∧ y<c+q := mem_filter.mp hy
  have right {y : ℕ} (hy : y∈R) : y∈A ∧ c≤y := mem_filter.mp hy
  have dis : Disjoint L (R.image (·+q)) := by
    apply disjoint_left.mpr
    intro y hy other
    obtain ⟨x,hx,rfl⟩ := mem_image.mp other
    have := (left hy).2
    have := (right hx).2
    omega
  have both : L∩R=A∩Ico c (c+q) := by
    ext x
    simp only [L,R,before,after,mem_inter,mem_filter,mem_Ico]
    tauto
  have all : L∪R=A := by
    ext x
    simp only [L,R,before,after,mem_union,mem_filter]
    constructor
    · tauto
    · intro hx
      by_cases lo : c≤x
      · exact Or.inr ⟨hx,lo⟩
      · exact Or.inl ⟨hx,by omega⟩
  have count : Y.card=A.card+(A∩Ico c (c+q)).card := by
    have sum := card_union_add_card_inter L R
    rw [all,both] at sum
    dsimp only [Y]
    rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ eq=>Nat.add_right_cancel eq)]
    exact sum.symm
  have fits : Y⊆range (N+q) := by
    intro y hy
    rcases mem_union.mp hy with l|r
    · have := mem_range.mp (fit (left l).1)
      exact mem_range.mpr (by omega)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp r
      exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp (fit (right hx).1)) q)
  have pre (y) (hy : y∈Y) : source c q y∈A := by
    rcases mem_union.mp hy with l|r
    · simpa only [source,ite_eq_left (left l).2] using (left l).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp r
      have high : ¬x+q<c+q := by have := (right hx).2; omega
      simpa only [source,ite_eq_right high,Nat.add_sub_cancel] using (right hx).1
  have free : APFree k Y := by
    intro a d terms
    let x (i : ℕ) := source c q (a+i*d)
    have hits (i) (hi : i<k) : x i∈A := pre _ (terms i hi)
    have eqn (i) (hi : i+2<k) : x i+x (i+2)=2*x (i+1) := by
      have ne : ¬ ((x i<c+q ∧ x (i+1)<c+q ∧ c≤x (i+2) ∧ x i≤x (i+1) ∧
          x (i+1)≤x (i+2)+q ∧ x i+x (i+2)+q=2*x (i+1)) ∨
          (x i<c+q ∧ c≤x (i+1) ∧ c≤x (i+2) ∧ x i≤x (i+1)+q ∧
          x (i+1)≤x (i+2) ∧ x i+x (i+2)=2*x (i+1)+q)) :=
        fun h=>avoids ⟨_,hits i (by omega),_,hits (i+1) (by omega),_,hits (i+2) hi,h⟩
      dsimp only [x,source] at ne ⊢
      simp only [Nat.add_mul,Nat.one_mul] at ne ⊢
      split_ifs at ne ⊢ <;> omega
    have e1 := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap x hits eqn
    have e2 := eqn 0 (by omega)
    change x 0+x 2=2*x 1 at e2
    dsimp only [x,source] at e1 e2
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e1 e2
    split_ifs at e1 e2 <;> omega
  exact count ▸ le_r fits free

/-- A maximal disjoint family of crossings accounts for the loss in a
single duplicated window. Each deleted source removes at most two copies. -/
theorem splice_packing {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (q c : ℕ) :
    ∃M⊆crossingSupports q c A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      A.card+(A∩Ico c (c+q)).card≤r k (N+q)+6*M.card := by
  let F := crossingSupports q c A
  have size (T) (h:T∈F) : T.Nonempty ∧ T.card≤3 := by
    obtain ⟨x,y,z,rfl,_⟩ := (mem_filter.mp h).2
    have f := card_insert_le x ({y,z}:Finset ℕ)
    have g := card_insert_le y ({z}:Finset ℕ)
    rw [card_singleton] at g
    exact ⟨⟨x,mem_insert_self ..⟩,by omega⟩
  obtain ⟨M,sub,dis,meet,cost⟩ := maximal F 3 size
  let D := M.biUnion id
  let B := A\D
  have miss : ¬Crossing q c B := by
    rintro ⟨x,hx,y,hy,z,hz,e⟩
    have hits : ({x,y,z}:Finset ℕ) ⊆ B := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have member : ({x,y,z}:Finset ℕ)∈F :=
      mem_filter.mpr ⟨mem_powerset.mpr (hits.trans sdiff_subset),x,y,z,rfl,e⟩
    obtain ⟨t,ht,hd⟩ := meet _ member
    exact (mem_sdiff.mp (hits ht)).2 hd
  have bound := splice_at hk B (sdiff_subset.trans fit) (fun a d h=>cap a d (fun i hi=>sdiff_subset (h i hi))) q c miss
  let W := Ico c (c+q)
  have loss (X : Finset ℕ) : X.card≤(X\D).card+D.card := by
    have e := card_sdiff_add_card_inter X D
    have u := card_le_card (inter_subset_right (s₁:=X) (s₂:=D))
    omega
  have split : (A∩W)\D=B∩Ico c (c+q) := by ext t; simp [B,W]; tauto
  have lo := loss A
  have hi := loss (A∩W)
  rw [split] at hi
  change A.card≤B.card+D.card at lo
  change D.card≤3*M.card at cost
  refine ⟨M,sub,dis,?_⟩
  change (A∩Ico c (c+q)).card≤(B∩Ico c (c+q)).card+D.card at hi
  omega

/-- Absence of the two signed defects allows every cut at this radix. -/
theorem splice {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) (q c : ℕ) (avoids : Excludes q A) :
    A.card+(A ∩ Ico c (c+q)).card ≤ r k (N+q) := by
  apply splice_at hk A fit cap q c
  rintro ⟨x,hx,y,hy,z,hz,h⟩
  obtain ⟨pos,neg⟩ := avoids x hx y hy z hz
  rcases h with first|second
  · exact neg first.2.2.2.2.2
  · exact pos second.2.2.2.2.2

/-- Insert a digit of width t+1 while keeping midpoint carry errors within
one radix, uniformly in t. -/
def place (t q x b : ℕ) := x+q*(t*x/q+b)

private theorem form (t q x b : ℕ) :
    (place t q x b:ℤ)=(t+1:ℤ)*x+q*b-(t*x%q:ℕ) := by
  have e : (q:ℤ)*(t*x/q:ℕ)+(t*x%q:ℕ)=(t:ℤ)*x := by exact_mod_cast Nat.div_add_mod (t*x) q
  simp only [place,Nat.cast_add,Nat.cast_mul]
  linarith only [e]

private theorem reflects {t q : ℕ} (hq : 0<q) {x y z b c d : ℕ} (bb : b≤t) (bc : c≤t) (bd : d≤t)
    (e : place t q x b+place t q z d=2*place t q y c)
    (none : x+z≠2*y+q ∧ x+z+q≠2*y) : x+z=2*y := by
  have modF (x b : ℕ) : Nat.ModEq q (place t q x b) x := by dsimp [place,Nat.ModEq]; simp
  have res := (modF x b).add (modF z d)
  rw [e] at res
  obtain ⟨j,mult⟩ := (res.symm.trans ((modF y c).mul_left 2)).symm.dvd
  push_cast at mult
  let adj (x b : ℕ) : ℤ := (q:ℤ)*b-(t*x%q:ℕ)
  have bounds (x b : ℕ) (hb : b≤t) : -(q:ℤ)<adj x b ∧ adj x b≤q*t := by
    dsimp only [adj]
    have rest : ((t*x%q:ℕ):ℤ)<q := by exact_mod_cast Nat.mod_lt _ hq
    have prod : (q:ℤ)*b≤q*t := by exact_mod_cast Nat.mul_le_mul_left q hb
    have pn : (0:ℤ)≤q*b := by positivity
    have rn : (0:ℤ)≤((t*x%q:ℕ):ℤ) := by positivity
    omega
  have f (n b : ℕ) : (place t q n b:ℤ)=(t+1:ℤ)*n+adj n b := by rw [form]; dsimp only [adj]; ring
  have eq : (place t q x b:ℤ)+place t q z d=2*place t q y c := by exact_mod_cast e
  rw [f,f,f] at eq
  have bound : -2*((t+1:ℤ)*q)<(t+1:ℤ)*((x:ℤ)+z-2*y) ∧
      (t+1:ℤ)*((x:ℤ)+z-2*y)<2*((t+1:ℤ)*q) := by
    have l := bounds x b bb; have h := bounds y c bc; have r := bounds z d bd
    constructor <;> linarith only [l.1,l.2,h.1,h.2,r.1,r.2,eq]
  have qp : (0:ℤ)<q := by exact_mod_cast hq
  have tp : (0:ℤ)<(t+1:ℤ)*q := by positivity
  have ident : (t+1:ℤ)*((x:ℤ)+z-2*y) = ((t+1:ℤ)*q)*j := by rw [mult]; ring
  rw [ident] at bound
  have low : -2<j := (mul_lt_mul_iff_left₀ tp).mp (by simpa only [mul_comm ((t+1:ℤ)*q)] using bound.1)
  have high : j<2 := (mul_lt_mul_iff_left₀ tp).mp (by simpa only [mul_comm ((t+1:ℤ)*q)] using bound.2)
  rcases (show j= -1 ∨ j=0 ∨ j=1 by omega) with hi|hi|hi <;> rw [hi] at mult <;> omega

/-- A cap missing the two signed defects at q can carry a true k-free pilot
of any width. Increasing the pilot width does not enlarge the forbidden
defect list at the source. -/
theorem product {k N t q : ℕ} (hk : 3≤k) (hq : 0<q) (A B : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) (avoid : Excludes q A)
    (digits : B⊆range (t+1)) (free : APFree k B) :
    A.card*B.card≤r k ((t+1)*N+t*q) := by
  let F (p : ℕ×ℕ) := place t q p.1 p.2
  let Y := (A ×ˢ B).image F
  have high (b) (hb : b∈B) : b≤t := by have := mem_range.mp (digits hb); omega
  have inj : Set.InjOn F (↑(A ×ˢ B)) := by
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy e
    obtain ⟨xa,bb⟩ := mem_product.mp hx
    obtain ⟨ya,bc⟩ := mem_product.mp hy
    change place t q x b=place t q y c at e
    have first := reflects hq (high _ bb) (high _ bc) (high _ bc)
      (show place t q x b+place t q y c=2*place t q y c by rw [e]; omega) (avoid x xa y ya y ya)
    obtain rfl : x=y := by omega
    dsimp only [place] at e
    exact Prod.ext rfl (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)))
  have fits : Y⊆range ((t+1)*N+t*q) := by
    intro u hu
    obtain ⟨⟨x,b⟩,mem,rfl⟩ := mem_image.mp hu
    have hits := mem_product.mp mem
    have lim := Nat.mul_lt_mul_of_pos_left (mem_range.mp (fit hits.1)) (Nat.succ_pos t)
    have floor := Nat.mul_div_le (t*x) q
    have digit := Nat.mul_le_mul_left q (high _ hits.2)
    apply mem_range.mpr
    dsimp only [F,place]
    nlinarith only [lim,floor,digit]
  have fr : APFree k Y := by
    intro a d terms
    have pick (i : ℕ) : ∃p : ℕ×ℕ,i<k → p.1∈A ∧ p.2∈B ∧ F p=a+i*d := by
      by_cases hi : i<k
      · obtain ⟨p,hp,e⟩ := mem_image.mp (terms i hi)
        exact ⟨p,fun _=>⟨(mem_product.mp hp).1,(mem_product.mp hp).2,e⟩⟩
      · exact ⟨(0,0),fun h=>False.elim (hi h)⟩
    choose p hp using pick
    let x (i : ℕ) := (p i).1
    let b (i : ℕ) := (p i).2
    have hits (i) (hi : i<k) : x i∈A := (hp i hi).1
    have bs (i) (hi : i<k) : b i∈B := (hp i hi).2.1
    have line (i) (hi : i<k) : place t q (x i) (b i)=a+i*d := (hp i hi).2.2
    have mid (i) (hi : i+2<k) : place t q (x i) (b i)+place t q (x (i+2)) (b (i+2))=
        2*place t q (x (i+1)) (b (i+1)) := by
      rw [line _ (by omega),line _ hi,line _ (by omega)]
      ring
    have seq (i) (hi : i+2<k) : x i+x (i+2)=2*x (i+1) :=
      reflects hq (high _ (bs i (by omega))) (high _ (bs (i+1) (by omega))) (high _ (bs (i+2) hi))
        (mid i hi) (avoid _ (hits i (by omega)) _ (hits (i+1) (by omega)) _ (hits (i+2) hi))
    have first := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap x hits seq
    have cons (i : ℕ) (hi : i<k) : x i=x 0 := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        rcases i with _|i
        · rfl
        rcases i with _|i
        · exact first.symm
        change x (i+2)=x 0
        have e := seq i hi
        rw [ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)] at e
        omega
    have digitMid (i) (hi : i+2<k) : b i+b (i+2)=2*b (i+1) := by
      have e := mid i hi
      rw [cons i (by omega),cons (i+2) hi,cons (i+1) (by omega)] at e
      dsimp only [place] at e
      apply Nat.eq_of_mul_eq_mul_left hq
      nlinarith only [e]
    have same := Erdos142SumsetModel.first_equal (by omega : 2≤k) free b bs digitMid
    have l := line 0 (by omega)
    have r := line 1 (by omega)
    rw [first,same] at l
    omega
  simpa only [Y,card_image_of_injOn inj,card_product] using le_r fits fr

theorem pilot {k N t q : ℕ} (hk : 3≤k) (hq : 0<q) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) (avoid : Excludes q A) :
    A.card*r k (t+1)≤r k ((t+1)*N+t*q) := by
  obtain ⟨B,dig,free,card⟩ := r_spec (by omega : 0<k) (t+1)
  simpa only [card] using product hk hq A B fit cap avoid dig free

/-- In a plateau every occupied cut of every exact maximizer is crossed by
a genuine triple with the prescribed signed defect. -/
theorem plateau {k n q : ℕ} (hk : 3≤k) (flat : r k (n+q)=r k n)
    (A : Finset ℕ) (fit : A⊆range n) (cap : APFree k A) (maximal : A.card=r k n)
    (c : ℕ) (occupied : (A∩Ico c (c+q)).Nonempty) : Crossing q c A := by
  by_contra missing
  have bound := splice_at hk A fit cap q c missing
  rw [flat,←maximal] at bound
  have pos := occupied.card_pos
  omega

/-- In [0,N), at most Q r_k(N+Q) lengths have a strict increase over the
next Q sites. This handles all q≤Q outside a single exceptional set. -/
theorem plateau_count (k N Q : ℕ) :
    ((range N).filter (fun n=>r k n<r k (n+Q))).card≤Q*r k (N+Q) := by
  classical
  let f := r k
  have site (n : ℕ) : (if f n<f (n+Q) then 1 else 0)+f n≤f (n+Q) := by
    have mono : f n≤f (n+Q) := r_mono k (by omega)
    split_ifs <;> omega
  have count := sum_le_sum (s:=range N) (fun n _=>site n)
  rw [sum_add_distrib] at count
  have indicator : (∑n∈range N,if f n<f (n+Q) then 1 else 0)=
      ((range N).filter (fun n=>f n<f (n+Q))).card := by simp
  rw [indicator] at count
  have eq : (∑i∈range Q,f i)+(∑n∈range N,f (n+Q))=
      (∑n∈range N,f n)+(∑i∈range Q,f (N+i)) := by
    calc
      _ = ∑i∈range (Q+N),f i := by rw [sum_range_add]; simp only [Nat.add_comm Q]
      _ = _ := by rw [Nat.add_comm Q N,sum_range_add]
  have upper := sum_le_sum (s:=range Q) (fun i hi=>show f (N+i)≤f (N+Q) from
    r_mono k (by have := mem_range.mp hi; omega))
  rw [sum_const,card_range,nsmul_eq_mul] at upper
  change ((range N).filter (fun n=>f n<f (n+Q))).card ≤ Q*f (N+Q)
  change (∑i∈range Q,f (N+i))≤Q*f (N+Q) at upper
  have combined := Nat.add_le_add_left count (∑i∈range Q,f i)
  omega

/-- The same estimate is uniform over translated intervals of lengths.
The bound depends on the interval width alone. -/
theorem interval_count {k : ℕ} (hk : 0<k) (D L Q : ℕ) :
    ((range L).filter (fun i=>r k (D+i)<r k (D+i+Q))).card≤Q*r k L := by
  let f (i : ℕ) := r k (D+i)
  have site (i : ℕ) : (if f i<f (i+Q) then 1 else 0)+f i≤f (i+Q) := by
    have mono : f i≤f (i+Q) := r_mono k (by omega)
    split_ifs <;> omega
  have count := sum_le_sum (s:=range L) (fun i _=>site i)
  rw [sum_add_distrib] at count
  have indicator : (∑i∈range L,if f i<f (i+Q) then 1 else 0)=
      ((range L).filter (fun i=>f i<f (i+Q))).card := by simp
  rw [indicator] at count
  have ends : (∑i∈range Q,f i)+(∑i∈range L,f (i+Q))=
      (∑i∈range L,f i)+(∑i∈range Q,f (L+i)) := by
    calc
      _ = ∑i∈range (Q+L),f i := by rw [sum_range_add]; simp only [Nat.add_comm Q]
      _ = _ := by rw [Nat.add_comm Q L,sum_range_add]
  have upper := sum_le_sum (s:=range Q) (fun i (_:i∈range Q) =>
    show f (L+i)≤f i+r k L by
      simpa only [f,show D+(L+i)=D+i+L by omega] using r_add_le k (D+i) L hk)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at upper
  change (∑i∈range Q,f (L+i))≤(∑i∈range Q,f i)+Q*r k L at upper
  simp only [Nat.add_assoc] at ⊢
  change ((range L).filter (fun i=>f i<f (i+Q))).card≤Q*r k L
  omega

/-- An exact maximum from a nearby shorter interval is a cap at the target
length with bounded additive deficit and every prescribed window crossed. -/
theorem nearby {k L : ℕ} (hk : 3≤k) (Q : ℕ) (enough : Q*r k L<L) (D : ℕ) :
    ∃A⊆range (D+L), APFree k A ∧ r k (D+L)≤A.card+r k L ∧
      ∀q≤Q,∀c,(A∩Ico c (c+q)).Nonempty→Crossing q c A := by
  have bound := interval_count (k:=k) (by omega) D L Q
  obtain ⟨i,hi,flat⟩ : ∃i<L,r k (D+i+Q)=r k (D+i) := by
    by_contra! fail
    have full : (range L).filter (fun i=>r k (D+i)<r k (D+i+Q))=range L := by
      apply filter_eq_self.mpr
      intro i hi
      exact lt_of_le_of_ne (r_mono k (by omega)) (Ne.symm (fail i (mem_range.mp hi)))
    rw [full,card_range] at bound
    omega
  obtain ⟨A,fit,cap,card⟩ := r_spec (show 0<k by omega) (D+i)
  refine ⟨A,fit.trans (range_mono (by omega)),cap,?_,?_⟩
  · have mono := r_mono k (show D≤D+i by omega)
    have add := r_add_le k D L (by omega)
    omega
  · intro q hq c occ
    have top := r_mono k (show D+i+q≤D+i+Q by omega)
    have bot := r_mono k (show D+i≤D+i+q by omega)
    exact plateau hk (by omega : r k (D+i+q)=r k (D+i)) A fit cap card c occ

/-- At every sufficiently large target length a bounded additive deficit
suffices to cross every occupied window of every width up to Q. -/
theorem bounded_deficit {k : ℕ} (hk : 3≤k) (Q : ℕ) :
    ∃L,∀N≥L, ∃A⊆range N, APFree k A ∧ r k N≤A.card+r k L ∧
      ∀q≤Q,∀c,(A∩Ico c (c+q)).Nonempty→Crossing q c A := by
  obtain ⟨L,large,high⟩ := ((Filter.eventually_ge_atTop (ack (4*k+1) (k+1))).and
    ((Filter.tendsto_atTop.1 (inverseDensityLevel_tendsto k)) Q)).exists
  have lt := inverseDensityLevel_mul_lt hk large
  have small := (Nat.mul_le_mul_right (r k L) high).trans_lt lt
  refine ⟨L,fun N hN=>?_⟩
  simpa only [Nat.sub_add_cancel hN] using nearby hk Q small (N-L)

/-- For fixed Q the exceptional lengths have natural density zero. -/
theorem plateau_density {k : ℕ} (hk : 3≤k) (Q : ℕ) :
    Filter.Tendsto (fun N : ℕ=>(((range N).filter (fun n=>r k n<r k (n+Q))).card:ℝ)/N)
      Filter.atTop (nhds 0) := by
  have lim : Filter.Tendsto (fun n : ℕ => (2*(Q:ℝ))*Periodic.density k n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (density_tendsto_zero hk).const_mul (2*(Q:ℝ))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>by positivity)) _ lim
  filter_upwards [Filter.eventually_ge_atTop Q] with n hn
  have bound := plateau_count k n Q
  have top := (r_mono k (Nat.add_le_add_left hn n)).trans (r_add_le k n n (by omega))
  have upper : ((range n).filter (fun x=>r k x<r k (x+Q))).card≤2*Q*r k n := by
    nlinarith only [bound,Nat.mul_le_mul_left Q top]
  have realUpper : (((range n).filter (fun x=>r k x<r k (x+Q))).card:ℝ)≤2*Q*r k n := by exact_mod_cast upper
  have div := div_le_div_of_nonneg_right realUpper (Nat.cast_nonneg n : (0:ℝ)≤n)
  simpa only [Periodic.density,mul_div_assoc] using div

end Erdos142WindowCopies
