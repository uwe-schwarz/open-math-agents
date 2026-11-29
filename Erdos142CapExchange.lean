import Erdos142SparseGreedy
import Erdos142Deformation

/-! Integer threshold dual for a fractional packing of mixed progressions
between two disjoint interval caps, with control on the remaining witnesses. -/
namespace Erdos142CapExchange
open Finset Erdos142General Erdos142SparseGreedy
open scoped Classical
set_option linter.deprecated false

/-- Any positive progression on the two colors must contain a pair priced
above the common threshold. Summing complementary threshold cuts gives
the dual lower bound. -/
theorem blocking_nat {k N m : ℕ} (X Y : Finset ℕ)
    (XY : Disjoint X Y) (fitX : X⊆range N) (fitY : Y⊆range N) (P Q : ℕ→ℕ)
    (blocker : ∀a d : ℕ, 0<d → terms k a d⊆X∪Y →
      ∃x∈terms k a d∩X, ∃y∈terms k a d∩Y, m≤P x+Q y) :
    m*(X.card+Y.card)≤m*r k N+(∑x∈X,P x)+(∑y∈Y,Q y) := by
  classical
  let L (i : ℕ) := X.filter (fun x => P x ≤ i)
  let R (i : ℕ) := Y.filter (fun y => i+Q y < m)
  let B (i : ℕ) := L i∪R i
  have sub (i) : B i⊆X∪Y := union_subset_union (filter_subset ..) (filter_subset ..)
  have atX (i x) (member : x∈B i) (xX : x∈X) : P x ≤ i := by
    rcases mem_union.mp member with inL|inR
    · exact (mem_filter.mp inL).2
    · exact False.elim ((disjoint_left.mp XY xX) (mem_filter.mp inR).1)
  have atY (i y) (member : y∈B i) (yY : y∈Y) : i+Q y < m := by
    rcases mem_union.mp member with inL|inR
    · exact False.elim ((disjoint_left.mp XY (mem_filter.mp inL).1) yY)
    · exact (mem_filter.mp inR).2
  have free (i : ℕ) : APFree k (B i) := by
    intro a d h
    by_contra! positive
    let E := terms k a d
    have Esub : E⊆B i := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact h j (mem_range.mp hj)
    obtain ⟨x,hx,y,hy,high⟩ := blocker a d (by omega) (Esub.trans (sub i))
    have px := atX i x (Esub (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have py := atY i y (Esub (mem_inter.mp hy).1) (mem_inter.mp hy).2
    omega
  have upper (i : ℕ) : (L i).card+(R i).card≤r k N := by
    have dis := XY.mono (filter_subset (fun x => P x ≤ i) X) (filter_subset (fun y => i+Q y < m) Y)
    rw [←card_union_of_disjoint dis]
    exact le_r ((sub i).trans (union_subset fitX fitY)) (free i)
  have countL (x) : ((range m).filter (fun i => P x ≤ i)).card=m-P x := by
    have eqn : (range m).filter (fun i => P x ≤ i)=Ico (P x) m := by ext i; simp; tauto
    rw [eqn]; exact Nat.card_Ico ..
  have countR (y) : ((range m).filter (fun i => i+Q y < m)).card=m-Q y := by
    have eqn : (range m).filter (fun i => i+Q y < m)=range (m-Q y) := by ext i; simp; omega
    rw [eqn,card_range]
  have sumL : (∑i∈range m,(L i).card)=∑x∈X,(m-P x) := by
    simp only [L,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => by simpa only [card_filter] using countL x)
  have sumR : (∑i∈range m,(R i).card)=∑y∈Y,(m-Q y) := by
    simp only [R,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => by simpa only [card_filter] using countR y)
  have all := sum_le_sum (s:=range m) (fun i _ => upper i)
  rw [sum_add_distrib,sumL,sumR] at all
  simp only [sum_const,card_range,nsmul_eq_mul] at all
  simp only [Nat.cast_id] at all
  have lower (V : Finset ℕ) (f : ℕ→ℕ) :
      m*V.card≤(∑x∈V,(m-f x))+∑x∈V,f x := by
    have w := sum_le_sum (s:=V) (fun x _ => (by omega : m≤m-f x+f x))
    simpa [sum_add_distrib,mul_comm] using w
  have loX := lower X P
  have loY := lower Y Q
  change m*(X.card+Y.card)≤m*r k N+(∑x∈X,P x)+(∑y∈Y,Q y)
  rw [Nat.mul_add]
  omega

/-- For every mixed progression, each choice of one distinguished site in
each cap gives an arc. The dual price on other sites is charged only k−2
times. Threshold rounding preserves all ordinary progression constraints. -/
theorem integer_dual {k N : ℕ} (hk : 2≤k) (m : ℕ) (X Y : Finset ℕ)
    (XY : Disjoint X Y) (fitX : X⊆range N) (fitY : Y⊆range N)
    (capX : APFree k X) (capY : APFree k Y) (p q g : ℕ→ℕ)
    (dual : ∀a d : ℕ, 0<d → terms k a d⊆X∪Y →
      ∀x∈terms k a d∩X, ∀y∈terms k a d∩Y,
      m≤p x+q y+∑z∈((terms k a d).erase x).erase y,g z) :
    m*(X.card+Y.card)≤m*r k N+
      (∑x∈X,(p x+(k-2)*g x))+(∑y∈Y,(q y+(k-2)*g y)) := by
  classical
  apply blocking_nat X Y XY fitX fitY
  intro a d positive Esub
  let E := terms k a d
  have hitsX : (E∩X).Nonempty := by
    by_contra none
    have zero := capY a d (fun j hj => by
      have ej : a+j*d∈E := mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩
      rcases mem_union.mp (Esub ej) with yes|yes
      · exact False.elim (none ⟨_,mem_inter.mpr ⟨ej,yes⟩⟩)
      · exact yes)
    omega
  have hitsY : (E∩Y).Nonempty := by
    by_contra none
    have zero := capX a d (fun j hj => by
      have ej : a+j*d∈E := mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩
      rcases mem_union.mp (Esub ej) with yes|yes
      · exact yes
      · exact False.elim (none ⟨_,mem_inter.mpr ⟨ej,yes⟩⟩))
    omega
  obtain ⟨x,hx,maxX⟩ := (E∩X).exists_max_image g hitsX
  obtain ⟨y,hy,maxY⟩ := (E∩Y).exists_max_image g hitsY
  have ex := (mem_inter.mp hx).1
  have ey := (mem_inter.mp hy).1
  have ne : y≠x := fun eqn => (disjoint_left.mp XY (mem_inter.mp hx).2) (eqn ▸ (mem_inter.mp hy).2)
  have kcap : E.card≤k := card_image_le.trans (card_range k).le
  have one := card_erase_add_one ex
  have two := card_erase_add_one (mem_erase.mpr ⟨ne,ey⟩)
  let F := (E.erase x).erase y
  have Fcap : F.card≤k-2 := by dsimp [F]; omega
  have price : (∑z∈F,g z)≤(k-2)*(g x+g y) := calc
    _ ≤ ∑_z∈F,(g x+g y) := sum_le_sum (by
      intro z hz
      have ez := (mem_erase.mp (mem_erase.mp hz).2).2
      rcases mem_union.mp (Esub ez) with zX|zY
      · have := maxX z (mem_inter.mpr ⟨ez,zX⟩); omega
      · have := maxY z (mem_inter.mpr ⟨ez,zY⟩); omega)
    _ = F.card*(g x+g y) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ Fcap
  have pay := dual a d (by omega) Esub x hx y hy
  change m≤p x+q y+∑z∈F,g z at pay
  refine ⟨x,hx,y,hy,?_⟩
  rw [Nat.mul_add] at price
  omega

/-- A real-valued pair blocking inequality obtained by rational rounding.
No integrality assumptions on the prices or the threshold are needed. -/
theorem blocking_real {k N : ℕ} (X Y : Finset ℕ)
    (XY : Disjoint X Y) (fitX : X⊆range N) (fitY : Y⊆range N)
    (z : ℝ) (hz : 0≤z) (P Q : ℕ→ℝ) (p0 : ∀x∈X,0≤P x) (q0 : ∀y∈Y,0≤Q y)
    (blocker : ∀a d : ℕ, 0<d → terms k a d⊆X∪Y →
      ∃x∈terms k a d∩X, ∃y∈terms k a d∩Y, z≤P x+Q y) :
    z*((X.card:ℝ)+Y.card)≤z*r k N+(∑x∈X,P x)+(∑y∈Y,Q y) := by
  classical
  by_contra! no
  let V : ℝ := X.card+Y.card
  let loss : ℝ := z*V-z*r k N-(∑x∈X,P x)-(∑y∈Y,Q y)
  have pos : 0<loss := by dsimp [loss,V]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*V+1)/loss)
  have large := (div_lt_iff₀ pos).mp hn
  let m := ⌊(n:ℝ)*z⌋₊
  let up (f : ℕ→ℝ) (x : ℕ) := ⌈(n:ℝ)*f x⌉₊
  have low : (m:ℝ)≤(n:ℝ)*z := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hz)
  have high : (n:ℝ)*z < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have integer := blocking_nat (m:=m) X Y XY fitX fitY (up P) (up Q) (by
    intro a d hd sub
    obtain ⟨x,hx,y,hy,pair⟩ := blocker a d hd sub
    refine ⟨x,hx,y,hy,?_⟩
    have order := mul_le_mul_of_nonneg_left pair (Nat.cast_nonneg n : (0:ℝ)≤n)
    rw [mul_add] at order
    have u := Nat.le_ceil ((n:ℝ)*P x)
    have v := Nat.le_ceil ((n:ℝ)*Q y)
    change m≤⌈(n:ℝ)*P x⌉₊+⌈(n:ℝ)*Q y⌉₊
    exact_mod_cast (show (m:ℝ)≤(⌈(n:ℝ)*P x⌉₊:ℝ)+(⌈(n:ℝ)*Q y⌉₊:ℝ) by linarith))
  have upper (S : Finset ℕ) (f : ℕ→ℝ) (nn : ∀x∈S,0≤f x) :
      (∑x∈S,(up f x:ℝ))≤(n:ℝ)*(∑x∈S,f x)+S.card := by
    have e := sum_le_sum (s:=S) (fun x hx =>
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (nn x hx))).le)
    simpa [up,sum_add_distrib,mul_sum] using e
  have realBound : (m:ℝ)*V ≤ (m:ℝ)*r k N+(∑x∈X,(up P x:ℝ))+(∑y∈Y,(up Q y:ℝ)) := by
    dsimp [V]; exact_mod_cast integer
  have lower := mul_le_mul_of_nonneg_right high.le (by dsimp [V]; positivity : 0≤V)
  have roof := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (r k N) : (0:ℝ)≤r k N)
  have u := upper X P p0
  have v := upper Y Q q0
  dsimp only [loss] at large
  have vsize : (X.card:ℝ)+Y.card=V := rfl
  nlinarith only [realBound,lower,roof,u,v,large,vsize]

/-- Finite packing duality in the unit-capacity normalization. -/
theorem packing {E V : Type*} [Fintype E] [Fintype V] [Nonempty E]
    (M : E→V→ℝ) (T : ℝ)
    (test : ∀p : V→ℝ, (∀v,0≤p v) → (∑v,p v)=1 → ∃e,T*(∑v,p v*M e v)≤1) :
    ∃w : E→ℝ, w∈stdSimplex ℝ E ∧ ∀v,T*(∑e,w e*M e v)≤1 := by
  classical
  let f (w : E→ℝ) (v : V) := 1-T*(∑e,w e*M e v)
  have cv := convex_stdSimplex ℝ E
  have continuous : Continuous f := by
    apply continuous_pi
    intro v
    dsimp only [f]
    fun_prop
  have convex : Convex ℝ (f '' stdSimplex ℝ E) := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩ a b ha hb hab
    refine ⟨a•w+b•u,cv hw hu ha hb hab,?_⟩
    funext v
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,←mul_sum]
    linear_combination -hab
  by_contra! miss
  have fail (y : V→ℝ) (hy : y∈f '' stdSimplex ℝ E) : ∃v,y v<0 := by
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨v,hv⟩ := miss w hw
    exact ⟨v,sub_neg.mpr hv⟩
  have ne : (stdSimplex ℝ E).Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary E)⟩
  obtain ⟨p,nn,total,neg⟩ := Erdos142Deformation.separate _
    (ne.image f) ((isCompact_stdSimplex ℝ E).image continuous) convex fail
  obtain ⟨e,cost⟩ := test p nn total
  have bad := neg _ ⟨Pi.single e 1,single_mem_stdSimplex ℝ e,rfl⟩
  have single (v : V) : f (Pi.single e 1) v=1-T*M e v := by simp [f,Pi.single_apply,ite_mul]
  simp_rw [single,mul_sub,mul_one] at bad
  rw [sum_sub_distrib,total] at bad
  have eqn : (∑v,p v*(T*M e v))=T*(∑v,p v*M e v) := by
    rw [mul_sum]; exact sum_congr rfl (fun v _=>by ring)
  linarith

/-- All ordinary, nonconstant progressions of the union, including every
possible placement of the two colors. -/
def edges (k N : ℕ) (X Y : Finset ℕ) : Finset (ℕ×ℕ) :=
  (range N ×ˢ range N).filter fun e => 0<e.2 ∧ terms k e.1 e.2⊆X∪Y

private theorem weighted_site {V : Type*} [Fintype V] (μ f : V→ℝ)
    (nn : ∀v,0≤μ v) (prob : (∑v,μ v)=1) :
    ∃v, 0<μ v ∧ (∑u,μ u*f u)≤f v := by
  classical
  let S := univ.filter (fun v=>0<μ v)
  have nonempty : S.Nonempty := by
    by_contra no
    have zero (v : V) : μ v=0 := le_antisymm
      (le_of_not_gt (fun h=>no ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (nn v)
    simp [zero] at prob
  obtain ⟨v,hv,best⟩ := S.exists_max_image f nonempty
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  calc
    _ ≤ ∑u,μ u*f v := sum_le_sum (fun u _=> by
      by_cases h : 0<μ u
      · exact mul_le_mul_of_nonneg_left (best _ (mem_filter.mpr ⟨mem_univ _,h⟩)) (nn u)
      · simp [le_antisymm (le_of_not_gt h) (nn u)])
    _ = _ := by rw [←sum_mul,prob,one_mul]

/-- Prescribed pair of marginal probability vectors on each actual
progression. The edge weights attain the full cardinality surplus and
the load at each site is bounded by one. -/
theorem prescribed {k N : ℕ} (hk : 2≤k) (X Y : Finset ℕ)
    (XY : Disjoint X Y) (fitX : X⊆range N) (fitY : Y⊆range N)
    (l rgt : edges k N X Y → Fin N → ℝ)
    (lnn : ∀e v,0≤l e v) (rnn : ∀e v,0≤rgt e v)
    (left : ∀e,(∑v,l e v)=1) (right : ∀e,(∑v,rgt e v)=1)
    (lsupp : ∀e v,0<l e v → v.val∈terms k e.val.1 e.val.2∩X)
    (rsupp : ∀e v,0<rgt e v → v.val∈terms k e.val.1 e.val.2∩Y) :
    ∃w : edges k N X Y→ℝ, (∀e,0≤w e) ∧
      (X.card:ℝ)+Y.card-r k N≤∑e,w e ∧ ∀v, (∑e,w e*(l e v+rgt e v))≤1 := by
  classical
  let T : ℝ := X.card+Y.card-r k N
  by_cases pos : 0<T
  swap
  · refine ⟨fun _=>0,by simp,?_,by simp⟩
    simpa [T] using le_of_not_gt pos
  have member (a d : ℕ) (hd : 0<d) (sub : terms k a d⊆X∪Y) : (a,d)∈edges k N X Y := by
    have site (j : ℕ) (hj : j<k) : a+j*d<N := mem_range.mp
      ((union_subset fitX fitY) (sub (mem_image.mpr ⟨_,mem_range.mpr hj,rfl⟩)))
    have first := site 0 (by omega)
    have next := site 1 (by omega)
    simp only [zero_mul,one_mul,add_zero] at first next
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr first,mem_range.mpr (by omega)⟩,hd,sub⟩
  have ne : (edges k N X Y).Nonempty := by
    by_contra no
    have bound := blocking_real X Y XY fitX fitY 1 (by norm_num) (fun _=>0) (fun _=>0)
      (by simp) (by simp) (fun a d hd sub=>(no ⟨_,member a d hd sub⟩).elim)
    simp only [one_mul,sum_const_zero,add_zero] at bound
    dsimp [T] at pos
    linarith
  have : Nonempty (edges k N X Y) := ne.to_subtype
  let M (e : edges k N X Y) (v : Fin N) := l e v+rgt e v
  obtain ⟨w,prob,budget⟩ := packing M T (by
    intro p nn total
    let P (x : ℕ) := if h : x<N then p ⟨x,h⟩ else 0
    have agree (v : Fin N) : P v.val=p v := by simp [P,v.isLt]
    have pn (x : ℕ) : 0≤P x := by dsimp [P]; split <;> first | exact nn _ | rfl
    let cost (e : edges k N X Y) := ∑v,p v*M e v
    obtain ⟨e,_,best⟩ := (univ : Finset (edges k N X Y)).exists_min_image cost univ_nonempty
    have ncost : 0≤cost e := sum_nonneg (fun v _=>mul_nonneg (nn _) (add_nonneg (lnn ..) (rnn ..)))
    have b := blocking_real X Y XY fitX fitY (cost e) ncost P P (fun x _=>pn x) (fun x _=>pn x) (by
      intro a d hd sub
      let u : edges k N X Y := ⟨(a,d),member a d hd sub⟩
      obtain ⟨x,hx,px⟩ := weighted_site (l u) p (lnn u) (left u)
      obtain ⟨y,hy,py⟩ := weighted_site (rgt u) p (rnn u) (right u)
      refine ⟨x.val,lsupp u x hx,y.val,rsupp u y hy,?_⟩
      rw [agree,agree]
      apply (best u (mem_univ _)).trans
      calc
        cost u = (∑v,l u v*p v)+(∑v,rgt u v*p v) := by
          simp only [cost,M,mul_add,sum_add_distrib,mul_comm]
        _ ≤ _ := add_le_add px py)
    have tot : (∑x∈X,P x)+(∑x∈Y,P x)≤1 := calc
      _ = ∑x∈X∪Y,P x := (sum_union XY).symm
      _ ≤ ∑x∈range N,P x := sum_le_sum_of_subset_of_nonneg (union_subset fitX fitY) (fun x _ _=>pn x)
      _ = 1 := by
        rw [←Fin.sum_univ_eq_sum_range P N]
        simpa only [agree] using total
    refine ⟨e,?_⟩
    change T*cost e≤1
    dsimp [T]
    nlinarith only [b,tot])
  refine ⟨fun e=>T*w e,fun e=>mul_nonneg pos.le (prob.1 e),?_,?_⟩
  · rw [←mul_sum,prob.2,mul_one]
  · intro v
    simpa [M,mul_sum,mul_assoc] using budget v

end Erdos142CapExchange
