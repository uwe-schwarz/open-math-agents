import Erdos142RadixDeformation

/-! Slice a real interval of variable fiber cardinality by one common phase.
A fiber of width l/m contributes l/m on average, and its midpoint error
is strictly less than 2l/m. -/
noncomputable section
namespace Erdos142FractionalFibers
open Finset Erdos142General
open scoped Classical

private def phase (u : ℕ→ℕ) (m : ℕ) (p : ℕ×ℕ) := (u p.1+p.2)%m
private def high (u : ℕ→ℕ) (m : ℕ) (p : ℕ×ℕ) := (u p.1+p.2)/m
private def site (u : ℕ→ℕ) (m q : ℕ) (p : ℕ×ℕ) := p.1%q+q*high u m p
private def entries (A : Finset ℕ) (l : ℕ→ℕ) :=
  A.biUnion (fun x=>(range (l x)).image (Prod.mk x))

private theorem entry {A : Finset ℕ} {l : ℕ→ℕ} {p : ℕ×ℕ} :
    p∈entries A l ↔ p.1∈A ∧ p.2<l p.1 := by
  rcases p with ⟨x,i⟩
  simp [entries]

private theorem entries_card (A : Finset ℕ) (l : ℕ→ℕ) : (entries A l).card=∑x∈A,l x := by
  unfold entries
  rw [card_biUnion]
  · apply sum_congr rfl
    intro x _
    rw [card_image_of_injective _ (Prod.mk_right_injective x),card_range]
  · intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hit hit'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hit
    obtain ⟨_,_,e⟩ := mem_image.mp hit'
    exact ne (congrArg Prod.fst e).symm

private def slice (A : Finset ℕ) (u : ℕ→ℕ) (m : ℕ) (l : ℕ→ℕ) (j : ℕ) :=
  (entries A l).filter (fun p=>phase u m p=j)

private theorem split (u : ℕ→ℕ) (m : ℕ) (p : ℕ×ℕ) :
    phase u m p+m*high u m p=u p.1+p.2 := Nat.mod_add_div _ _

private theorem grid {A : Finset ℕ} {k q m T : ℕ} {l : ℕ→ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (width : ∀x∈A,l x≤(k-1)*m) (cap : APFree k A) (u : ℕ→ℕ)
    (fit : ∀p∈entries A l,site u m q p<T)
    (mid : ∀j,∀p∈slice A u m l j,∀v∈slice A u m l j,∀w∈slice A u m l j,
      site u m q p+site u m q w=2*site u m q v → p.1+w.1=2*v.1) :
    (∑x∈A,l x)≤m*r k T := by
  classical
  have bound (j : ℕ) : (slice A u m l j).card≤r k T := by
    let S := slice A u m l j
    let F := site u m q
    have src {p : ℕ×ℕ} (hp : p∈S) := entry.mp (mem_filter.mp hp).1
    have tag {p : ℕ×ℕ} (hp : p∈S) : phase u m p=j := (mem_filter.mp hp).2
    have inj : Set.InjOn F S := by
      intro p hp v hv e
      have fst := mid j p hp v hv v hv (show F p+F v=2*F v by rw [e]; omega)
      have ex : p.1=v.1 := by omega
      have highEq : high u m p=high u m v := by
        change p.1%q+q*high u m p=v.1%q+q*high u m v at e
        rw [ex] at e
        exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)
      have sp := split u m p
      have sv := split u m v
      rw [tag hp,ex,highEq] at sp
      rw [tag hv] at sv
      exact Prod.ext ex (Nat.add_left_cancel (sp.symm.trans sv))
    have fits : S.image F⊆range T := by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (fit p (mem_filter.mp hp).1)
    have free : APFree k (S.image F) := by
      intro a d line
      by_contra nz
      have pick (i : ℕ) : ∃p : ℕ×ℕ,i<k → p∈S ∧ F p=a+i*d := by
        by_cases hi : i<k
        · obtain ⟨p,hp,e⟩ := mem_image.mp (line i hi)
          exact ⟨p,fun _=>⟨hp,e⟩⟩
        · exact ⟨(0,0),fun h=>False.elim (hi h)⟩
      choose p hp using pick
      let x (i : ℕ) := (p i).1
      let t (i : ℕ) := high u m (p i)
      have hit (i) (hi : i<k) : x i∈A := (src (hp i hi).1).1
      have eqn (i) (hi : i+2<k) : x i+x (i+2)=2*x (i+1) := by
        apply mid j _ (hp i (by omega)).1 _ (hp (i+1) (by omega)).1 _ (hp (i+2) hi).1
        change F _+F _=2*F _
        rw [(hp i (by omega)).2,(hp (i+2) hi).2,(hp (i+1) (by omega)).2]
        ring
      have first := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap x hit eqn
      have const (i : ℕ) (hi : i<k) : x i=x 0 := by
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          rcases i with _|i
          · rfl
          rcases i with _|i
          · exact first.symm
          change x (i+2)=x 0
          have e := eqn i hi
          rw [ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)] at e
          omega
      have form (i) (hi : i<k) : x 0%q+q*t i=a+i*d := by
        have e := (hp i hi).2
        change x i%q+q*t i=a+i*d at e
        rwa [const i hi] at e
      have grow (i) (hi : i+1<k) : t i<t (i+1) := by
        by_contra! bad
        have le := Nat.mul_le_mul_left q bad
        have e := form (i+1) hi
        rw [Nat.add_mul,Nat.one_mul] at e
        have f := form i (by omega)
        omega
      have far (i : ℕ) (hi : i<k) : t 0+i≤t i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have one := grow i hi
          have prev := ih (by omega)
          omega
      have endLt : k-1<k := by omega
      have jump := Nat.mul_le_mul_left m (far (k-1) endLt)
      rw [Nat.mul_add,Nat.mul_comm m (k-1)] at jump
      have tagEq (i) (hi : i<k) : j+m*t i=u (x 0)+(p i).2 := by
        have e := split u m (p i)
        rw [tag (hp i hi).1] at e
        change j+m*t i=u (x i)+(p i).2 at e
        rwa [const i hi] at e
      have small := (src (hp _ endLt).1).2
      have allowed := width _ (src (hp _ endLt).1).1
      have start := tagEq 0 (by omega)
      have finish := tagEq (k-1) endLt
      omega
    simpa only [card_image_of_injOn inj] using le_r fits free
  have total := card_eq_sum_card_fiberwise (s:=entries A l) (t:=range m) (f:=phase u m)
    (fun p _=>mem_range.mpr (Nat.mod_lt _ hm))
  have count := sum_le_sum (s:=range m) (fun j _=>bound j)
  simp only [sum_const,card_range,nsmul_eq_mul] at count
  rw [entries_card] at total
  exact total.trans_le count

/-- Real centers with signed midpoint separation 2l/m allow l sites per m
phases at each source, with an arbitrary rational width up to k−1. -/
private theorem variable_grid {A : Finset ℕ} {k q m T : ℕ} {l : ℕ→ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (width : ∀x∈A,l x≤(k-1)*m) (cap : APFree k A) (f : ℕ→ℝ)
    (box : ∀x∈A,1≤f x ∧ f x+(l x:ℝ)/m≤(T:ℝ)/q)
    (sep : ∀x∈A,∀y∈A,∀z∈A,Nat.ModEq q (x+z) (2*y) →
      (x+z<2*y → ((l x:ℝ)+l z)/m≤2*f y-f x-f z) ∧
      (2*y<x+z → 2*(l y:ℝ)/m≤f x+f z-2*f y)) :
    (∑x∈A,l x)≤m*r k T := by
  have mr : (0:ℝ)<m := by exact_mod_cast hm
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  let frac (x : ℕ) : ℝ := (x%q:ℕ)/(q:ℝ)
  let u (x : ℕ) := ⌊(m:ℝ)*(f x-frac x)⌋₊
  have loc (p : ℕ×ℕ) (hp : p∈entries A l) :
      f p.1 < (site u m q p:ℝ)/q+((phase u m p:ℝ)+1)/m ∧
      (site u m q p:ℝ)/q+((phase u m p:ℝ)+1)/m ≤ f p.1+(l p.1:ℝ)/m := by
    have hx := (entry.mp hp).1
    have fine := (entry.mp hp).2
    have room : frac p.1<1 := (div_lt_one qr).mpr (by exact_mod_cast Nat.mod_lt p.1 hq)
    have vn : 0≤f p.1-frac p.1 := by linarith only [room,(box p.1 hx).1]
    have lo : (u p.1:ℝ)≤(m:ℝ)*(f p.1-frac p.1) := Nat.floor_le (mul_nonneg mr.le vn)
    have hi : (m:ℝ)*(f p.1-frac p.1)<u p.1+1 := Nat.lt_floor_add_one _
    have digit : (phase u m p:ℝ)+m*high u m p=u p.1+p.2 := by exact_mod_cast split u m p
    have fract : (site u m q p:ℝ)/q=frac p.1+high u m p := by
      dsimp only [site,frac]; push_cast
      field_simp [qr.ne']
    rw [fract]
    have ir : (p.2:ℝ)+1≤l p.1 := by exact_mod_cast fine
    constructor
    · apply (lt_of_mul_lt_mul_right (a:= (m:ℝ)) (by
        field_simp [mr.ne']
        nlinarith only [hi,digit,(Nat.cast_nonneg p.2 : (0:ℝ)≤p.2)])) mr.le
    · apply (le_of_mul_le_mul_right (a:= (m:ℝ)) (by
        field_simp [mr.ne']
        nlinarith only [lo,digit,ir])) mr
  have modSite (p : ℕ×ℕ) : Nat.ModEq q (site u m q p) p.1 := by
    change (p.1%q+q*high u m p)%q=p.1%q
    simp
  apply grid hk hq hm width cap u
  · intro p hp
    have upper := (loc p hp).2.trans (box _ (entry.mp hp).1).2
    have pos : 0<((phase u m p:ℝ)+1)/m := by positivity
    have lt : (site u m q p:ℝ)/q<(T:ℝ)/q := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right qr).mp lt
  · intro j p hp v hv w hw mid
    have rc := (modSite p).add (modSite w)
    rw [mid] at rc
    have congr := rc.symm.trans ((modSite v).mul_left 2)
    have atSite (z : ℕ×ℕ) (hz : z∈slice A u m l j) :
        f z.1 < (site u m q z:ℝ)/q+((j:ℝ)+1)/m ∧
        (site u m q z:ℝ)/q+((j:ℝ)+1)/m ≤ f z.1+(l z.1:ℝ)/m := by
      simpa only [(mem_filter.mp hz).2] using loc z (mem_filter.mp hz).1
    have isSource (z : ℕ×ℕ) (hz : z∈slice A u m l j) : z.1∈A :=
      (entry.mp (mem_filter.mp hz).1).1
    have separated := sep _ (isSource p hp) _ (isSource v hv) _ (isSource w hw) congr
    have er : (site u m q p:ℝ)/q+site u m q w/q=2*(site u m q v/q) := by
      have cast : (site u m q p:ℝ)+site u m q w=2*site u m q v := by exact_mod_cast mid
      rw [←add_div,cast]; ring
    have xp := atSite p hp; have yv := atSite v hv; have zw := atSite w hw
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := separated.1 lt
      simp only [div_eq_mul_inv] at h xp yv zw er
      linarith only [h,xp.2,zw.2,yv.1,er]
    · have h := separated.2 gt
      simp only [div_eq_mul_inv] at h xp yv zw er
      linarith only [h,xp.1,zw.1,yv.2,er]

/-- Real centers with signed midpoint separation 2l/m allow l sites per m
phases at each source, with an arbitrary rational width up to k−1. -/
theorem pack {A : Finset ℕ} {k q m l T : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (width : l≤(k-1)*m) (cap : APFree k A) (f : ℕ→ℝ)
    (box : ∀x∈A,1≤f x ∧ f x+(l:ℝ)/m≤(T:ℝ)/q)
    (sep : ∀x∈A,∀y∈A,∀z∈A,Nat.ModEq q (x+z) (2*y) →
      (x+z<2*y → 2*(l:ℝ)/m≤2*f y-f x-f z) ∧
      (2*y<x+z → 2*(l:ℝ)/m≤f x+f z-2*f y)) :
    l*A.card≤m*r k T := by
  have sep' (x) (hx : x∈A) (y) (hy : y∈A) (z) (hz : z∈A) (c : Nat.ModEq q (x+z) (2*y)) :=
    sep x hx y hy z hz c
  have count := variable_grid (l:=fun _=>l) hk hq hm (fun _ _=>width) cap f box
    (fun x hx y hy z hz c=>by simpa only [←two_mul] using sep' x hx y hy z hz c)
  simpa [Nat.mul_comm] using count

/-- Each source can be assigned a different real fiber width. The distance
required at a triple is half of each endpoint width plus the midpoint width. -/
theorem variable_widths {A : Finset ℕ} {k q T : ℕ} (hk : 3≤k) (hq : 0<q) (cap : APFree k A)
    (C b : ℕ→ℝ) (width : ∀x∈A,0≤b x ∧ b x≤(k-1:ℕ))
    (box : ∀x∈A,1+b x/2≤C x ∧ C x+b x/2≤(T:ℝ)/q)
    (sep : ∀x∈A,∀y∈A,∀z∈A,Nat.ModEq q (x+z) (2*y) →
      (x+z<2*y → (b x+b z)/2+b y≤2*C y-C x-C z) ∧
      (2*y<x+z → (b x+b z)/2+b y≤C x+C z-2*C y)) :
    ∑x∈A,b x≤r k T := by
  by_contra! exceeds
  have gap : 0<(∑x∈A,b x)-(r k T:ℝ) := sub_pos.mpr exceeds
  obtain ⟨m,mr⟩ := exists_nat_gt ((A.card:ℝ)/((∑x∈A,b x)-r k T))
  have mr0 : (0:ℝ)<m := (div_nonneg (Nat.cast_nonneg _) gap.le).trans_lt mr
  have mn : 0<m := by exact_mod_cast mr0
  let l (x : ℕ) := ⌊(m:ℝ)*b x⌋₊
  let f (x : ℕ) := C x-b x/2
  have floorLo (x) (hx : x∈A) : (l x:ℝ)≤m*b x :=
    Nat.floor_le (mul_nonneg mr0.le (width x hx).1)
  have floors (x) (hx : x∈A) : (l x:ℝ)/m≤b x :=
    (div_le_iff₀ mr0).mpr (by simpa only [mul_comm (b x)] using floorLo x hx)
  have limit (x) (hx : x∈A) : l x≤(k-1)*m := by
    have bd := mul_le_mul_of_nonneg_left (width x hx).2 mr0.le
    have res := (floorLo x hx).trans bd
    exact_mod_cast (res.trans_eq (mul_comm ..))
  have fb (x) (hx : x∈A) : 1≤f x ∧ f x+(l x:ℝ)/m≤(T:ℝ)/q := by
    obtain ⟨lo,hi⟩ := box x hx
    dsimp only [f]
    constructor <;> linarith only [lo,hi,floors x hx]
  have count := variable_grid hk hq mn limit cap f fb (fun x hx y hy z hz c=>by
    obtain ⟨low,high⟩ := sep x hx y hy z hz c
    dsimp only [f]
    constructor
    · intro e
      rw [add_div]
      linarith only [low e,floors x hx,floors z hz]
    · intro e
      rw [mul_div_assoc]
      linarith only [high e,floors y hy])
  have realCount : (∑x∈A,(l x:ℝ))≤m*r k T := by exact_mod_cast count
  have lower := sum_le_sum (s:=A) (fun x _=>(Nat.lt_floor_add_one ((m:ℝ)*b x)).le)
  change (∑x∈A,(m:ℝ)*b x)≤∑x∈A,((l x:ℝ)+1) at lower
  rw [←mul_sum,sum_add_distrib] at lower
  simp only [sum_const,nsmul_eq_mul,mul_one] at lower
  have big := (div_lt_iff₀ gap).mp mr
  nlinarith only [realCount,lower,big]

open Erdos142Deformation Erdos142RadixDeformation

/-- A probability certificate at any horizontal dilation λ and any rational
expected fiber size l/m. Its discrepancy threshold is exactly 2l/m plus
the chosen trimming slack. -/
theorem witness {A : Finset ℕ} {k N q m l H T : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (width : l≤(k-1)*m) (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty)
    {scale K σ : ℝ} (ln : 0≤scale) (kn : 0≤K) (sp : 0<σ)
    (space : scale*N/q+H+1+(l:ℝ)/m≤(T:ℝ)/q)
    (scarce : (r k T:ℝ)+((l:ℝ)/m)*(3*K/σ)<((l:ℝ)/m)*A.card) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        scale*Erdos142RadixDeformation.meanGap w + H*|Erdos142RadixDeformation.drift w g| +
          K*Erdos142RadixDeformation.load w a < 2*(l:ℝ)/m+σ := by
  classical
  let offset (v : RadixTriples q A) := scale*|defect v.val|/q
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have mr : (0:ℝ)<m := by exact_mod_cast hm
  have failure (h u : A→ℝ) (hh : h∈Set.Icc 0 (fun _=>(H:ℝ))) (hu : u∈stdSimplex ℝ A) :
      ¬∀v,0≤affineCharge offset K (2*(l:ℝ)/m+σ) h u v := by
    intro good
    obtain ⟨B,sub,cost,keep⟩ := budget_trim kn sp u hu
    let lift (x : ℕ) := if hx : x∈A then h ⟨x,hx⟩ else 0
    let f (x : ℕ) := scale*x/q+lift x+1
    have val (x) (hx : x∈B) : lift x=h ⟨x,sub hx⟩ := dite_eq_left (sub hx)
    have box (x) (hx : x∈B) : 1≤f x ∧ f x+(l:ℝ)/m≤(T:ℝ)/q := by
      have xr : (x:ℝ)≤N := by exact_mod_cast (mem_range.mp (fit (sub hx))).le
      have upper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xr ln) qr.le
      have low : 0≤scale*x/q := by positivity
      dsimp only [f]
      rw [val _ hx]
      have hl : 0≤h ⟨x,sub hx⟩ := hh.1 _
      have hupp : h ⟨x,sub hx⟩≤H := hh.2 _
      constructor
      · linarith only [low,hl]
      · linarith only [upper,hupp,space]
    have free : APFree k B := fun a d terms=>cap a d (fun j hj=>sub (terms j hj))
    have count := pack hk hq hm width free f box (fun x hx y hy z hz congr=>by
      have bound (nz : x+z≠2*y) :=
        good ⟨⟨(⟨x,sub hx⟩,⟨y,sub hy⟩,⟨z,sub hz⟩),nz⟩,congr⟩
      have ix := keep x hx; have iy := keep y hy; have iz := keep z hz
      dsimp only [f]
      rw [val _ hx,val _ hy,val _ hz]
      constructor
      · intro lt
        have e := bound lt.ne
        have lr : (x:ℝ)+z<2*y := by exact_mod_cast lt
        simp only [affineCharge,offset,defect,orientation,ite_eq_left lt,abs_of_neg (sub_neg.mpr lr),
          div_eq_mul_inv] at e ⊢
        linarith only [e,ix,iy,iz]
      · intro gt
        have e := bound gt.ne'
        have lr : 2*(y:ℝ)<x+z := by exact_mod_cast gt
        simp only [affineCharge,offset,defect,orientation,ite_eq_right gt.not_gt,abs_of_pos (sub_pos.mpr lr),
          div_eq_mul_inv] at e ⊢
        linarith only [e,ix,iy,iz])
    have realCount : (l:ℝ)*B.card≤m*r k T := by exact_mod_cast count
    have factor : ((l:ℝ)/m)*B.card≤r k T := by
      rw [div_mul_eq_mul_div,div_le_iff₀ mr]
      linarith only [realCount]
    have spent := mul_le_mul_of_nonneg_left cost (show 0≤(l:ℝ)/m by positivity)
    rw [mul_add] at spent
    linarith only [scarce,factor,spent]
  obtain ⟨w,wp,ws,test⟩ := dual ne offset K (2*(l:ℝ)/m+σ) failure
  have gap : (∑t,w t*offset t)=scale*Erdos142RadixDeformation.meanGap w := by
    rw [Erdos142RadixDeformation.meanGap,mul_sum]
    apply sum_congr rfl
    intro t _
    dsimp only [offset]
    ring
  exact ⟨w,wp,ws,fun g gg a=>by simpa only [gap] using test g gg a⟩

/-- Every sufficiently near-maximal set has an almost balanced law of
normalized mean defect below 2+3/m, at every small radix, without any
assumption about the value of the maximum at doubled length. -/
theorem critical {A : Finset ℕ} {k N q H m j : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (small : 4*m≤2^j) (room : q*(H+3)≤N/3^j) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty)
    (large : 4*(m+1)*r k N≤4*(m+1)*A.card+r k N) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        Erdos142RadixDeformation.meanGap w + H*|Erdos142RadixDeformation.drift w g| +
          ((r k N:ℝ)/(24*m*(m+1)))*Erdos142RadixDeformation.load w a < 2+3/(m:ℝ) := by
  have mr : (0:ℝ)<m := by exact_mod_cast hm
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have rp : 0<(r k N:ℝ) := by exact_mod_cast ne.card_pos.trans_le (le_r fit cap)
  have width : m+1≤(k-1)*m := by
    have h := Nat.mul_le_mul_right m (show 2≤k-1 by omega)
    omega
  let T := N+q*(H+3)
  let K := (r k N:ℝ)/(24*m*(m+1))
  have kn : 0≤K := by dsimp [K]; positivity
  have space : 1*(N:ℝ)/q+H+1+((m+1:ℕ):ℝ)/m≤(T:ℝ)/q := by
    dsimp only [T]
    push_cast
    field_simp [qr.ne',mr.ne']
    have mr1 : (1:ℝ)≤m := by exact_mod_cast hm
    nlinarith only [mul_le_mul_of_nonneg_right mr1 qr.le]
  have pad := (Nat.mul_le_mul_right (r k (q*(H+3))) small).trans
    ((Nat.mul_le_mul_left (2^j) (r_mono k room)).trans (Erdos142Summatory.small_scale hk j))
  have padR : 4*(m:ℝ)*r k (q*(H+3))≤r k N := by exact_mod_cast pad
  have near : 4*((m:ℝ)+1)*r k N≤4*(m+1)*A.card+r k N := by exact_mod_cast large
  have top : (r k T:ℝ)≤r k N+r k (q*(H+3)) := by exact_mod_cast r_add_le k N (q*(H+3)) (by omega)
  have fee : (((m+1:ℕ):ℝ)/m)*(3*K/(1/(m:ℝ)))=(r k N:ℝ)/(8*m) := by
    dsimp only [K]
    push_cast
    field_simp [mr.ne',(by positivity : (m:ℝ)+1≠0)]
    ring
  have scarce : (r k T:ℝ)+(((m+1:ℕ):ℝ)/m)*(3*K/(1/(m:ℝ))) <
      (((m+1:ℕ):ℝ)/m)*A.card := by
    rw [fee]
    push_cast
    field_simp [mr.ne']
    nlinarith only [mul_le_mul_of_nonneg_left top mr.le,padR,near,rp]
  obtain ⟨w,wp,ws,test⟩ := witness hk hq hm width fit cap ne zero_le_one kn
    (show 0<1/(m:ℝ) by positivity) space scarce
  have value : 2*((m+1:ℕ):ℝ)/m+1/m=2+3/(m:ℝ) := by push_cast; field_simp; ring
  exact ⟨w,wp,ws,fun g gg a=>by simpa only [one_mul,value,K] using test g gg a⟩

end Erdos142FractionalFibers
