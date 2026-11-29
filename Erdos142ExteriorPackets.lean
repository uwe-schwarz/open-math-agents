import Erdos142ExteriorSquare
import Erdos142PrimeOrbits

/-! Simultaneous placement of profitable exterior packets after unrelated
old-site deletions. The frequency selection costs depend on packet cardinality. -/
namespace Erdos142ExteriorPackets
open Finset Erdos142General Erdos142ExteriorSquare
open scoped Classical
noncomputable section

/-- A joint integer midpoint equation forces a midpoint equation on starts. -/
def Separated (T Q : Finset ℕ) := ∀x∈T,∀y∈T,∀z∈T,∀a∈Q,∀b∈Q,∀c∈Q,
  (x+a)+(z+c)=2*(y+b) → x+z=2*y

/-- One prime-field frequency and one interval of phases suffice for all
the packet defects, independently of the diameter. -/
theorem separate (S Q : Finset ℕ) (ne : Q.Nonempty) : ∃T⊆S,
    S.card≤(16*Q.card^3)*T.card ∧ Separated T Q := by
  classical
  let M := 16*Q.card^3
  let L := Q.sup id+1
  have mp : 0 < M := by dsimp [M];have := ne.card_pos;positivity
  obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (max (2*L) M)
  have : Fact p.Prime := ⟨prime⟩
  have top : 2*L≤p := (le_max_left ..).trans big
  have bnd : M≤p := (le_max_right ..).trans big
  have low {a : ℕ} (ha : a∈Q) : a<L := Nat.lt_succ_of_le (Q.le_sup (f:=id) ha)
  let W := p/M+1
  have wp : 0<W := Nat.succ_pos _
  have wbig : p≤M*W := by
    have h := Nat.mod_add_div p M
    have rem := Nat.mod_lt p mp
    change _≤M*(p/M+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have room : Q.card^3*(4*W+1)<p := by
    have quo := Nat.div_mul_le_self p M
    change p/M*(16*Q.card^3)≤p at quo
    change 16*Q.card^3≤p at bnd
    dsimp [W]
    nlinarith only [quo,bnd,pow_pos ne.card_pos 3]
  let D (t : Q×Q×Q) : ZMod p := t.1.val+t.2.2.val-(t.2.1.val:ZMod p)-t.2.1.val
  obtain ⟨v,avoid⟩ := Erdos142PrimeOrbits.center D (fun _=>0) (W:=W) (by simpa using room)
  let label (x : ℕ) : Fin M := ⟨(v*(x:ZMod p)).val/W,(Nat.div_lt_iff_lt_mul wp).mpr ((ZMod.val_lt _).trans_le wbig)⟩
  have : Nonempty (Fin M) := ⟨⟨0,mp⟩⟩
  obtain ⟨label0,_,best⟩ := (univ : Finset (Fin M)).exists_max_image (fun j=>(S.filter (fun x=>label x=j)).card) univ_nonempty
  let T := S.filter (fun x=>label x=label0)
  have total : S.card≤M*T.card := by
    calc
      _ = ∑j : Fin M,(S.filter (fun x=>label x=j)).card := card_eq_sum_card_fiberwise (fun _ _=>mem_univ _)
      _ ≤ ∑_j : Fin M,T.card := sum_le_sum best
      _ = _ := by simp
  let base := W*label0.val
  have loc {x : ℕ} (hx : x∈T) : ∃j<W,v*(x:ZMod p)=(base:ZMod p)+j := by
    have e := congrArg Fin.val (mem_filter.mp hx).2
    change (v*(x:ZMod p)).val/W=label0.val at e
    refine ⟨(v*(x:ZMod p)).val%W,Nat.mod_lt _ wp,?_⟩
    have calc' := Nat.div_add_mod (v*(x:ZMod p)).val W
    rw [e] at calc'
    have cast := congrArg (fun n : ℕ=>(n:ZMod p)) calc'
    simpa only [base,Nat.cast_add,ZMod.natCast_zmod_val] using cast.symm
  refine ⟨T,filter_subset _ _,total,?_⟩
  intro x hx y hy z hz a ha b hb c hc eq
  by_contra bad
  have defect : D (⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩)≠0 := by
    intro zero
    have zz : ((a+c:ℕ):ZMod p)=((b+b:ℕ):ZMod p) := by
      push_cast
      dsimp [D] at zero
      linear_combination zero
    have ev := congrArg ZMod.val zz
    rw [ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a+c<p by have := low ha;have := low hc;omega),
      Nat.mod_eq_of_lt (show b+b<p by have := low hb;omega)] at ev
    omega
  obtain ⟨a',ha',ax⟩ := loc hx
  obtain ⟨b',hb',bx⟩ := loc hy
  obtain ⟨c',hc',cx⟩ := loc hz
  let n := 2*W+2*b'-a'-c'
  have nn : n+a'+c'=2*W+2*b' := by dsimp [n];omega
  have small : n<4*W+1 := by omega
  apply avoid (⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩) defect n small
  have cast := congrArg (fun n : ℕ=>(n:ZMod p)) nn
  have ec := congrArg (fun n : ℕ=>(n:ZMod p)) eq
  push_cast at cast ec
  dsimp [D]
  linear_combination v*ec-ax-cx+2*bx-cast

/-- A profitable packet may choose its own new sites and old deletions. -/
def Profitable (k N : ℕ) (A Q : Finset ℕ) (t : ℕ) : Prop :=
  ∃ Y H : Finset ℕ,Y⊆Q.image (t+·) ∧ Y⊆range N ∧ H.card<Y.card ∧ APFree k ((A\H)∪Y)

private theorem family_free {k : ℕ} (hk : 3≤k) {T Q : Finset ℕ} (free : APFree k T)
    (sep : Separated T Q) (Y : ℕ→Finset ℕ) (inside : ∀t∈T,Y t⊆Q.image (t+·))
    (single : ∀t∈T,APFree k (Y t)) : APFree k (T.biUnion Y) := by
  classical
  intro a diff row
  have pick (i : ℕ) : ∃t b : ℕ,i<k→t∈T ∧ b∈Q ∧ a+i*diff=t+b ∧ a+i*diff∈Y t := by
    by_cases hi : i<k
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (row i hi)
      obtain ⟨b,hb,eq⟩ := mem_image.mp (inside t ht yt)
      exact ⟨t,b,fun _=>⟨ht,hb,eq.symm,yt⟩⟩
    · exact ⟨0,0,fun h=>(hi h).elim⟩
  choose t b entry using pick
  have mid (i : ℕ) (hi : i+2<k) : t i+t (i+2)=2*t (i+1) := by
    obtain ⟨tx,bx,xe,_⟩ := entry i (by omega)
    obtain ⟨ty,by',ye,_⟩ := entry (i+1) (by omega)
    obtain ⟨tz,bz,ze,_⟩ := entry (i+2) hi
    apply sep _ tx _ ty _ tz _ bx _ by' _ bz
    rw [←xe,←ye,←ze]
    ring
  have first := Erdos142SumsetModel.first_equal (by omega) free t (fun j hj=>(entry j hj).1) mid
  have fixed (i : ℕ) (hi : i<k) : t i=t 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases i with _|i
      · rfl
      rcases i with _|i
      · exact first.symm
      change t (i+2)=t 0
      have m := mid i hi
      rw [ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)] at m
      omega
  apply single (t 0) (entry 0 (by omega)).1 a diff
  intro i hi
  rw [←fixed i hi]
  exact (entry i hi).2.2.2

/-- The chosen new sites are fresh for the source, even at interior starts. -/
def FreshProfit (k N : ℕ) (A Q : Finset ℕ) (t : ℕ) : Prop :=
  ∃ Y H : Finset ℕ,Y⊆Q.image (t+·) ∧ Y⊆range N ∧ H.card<Y.card ∧
    APFree k ((A\H)∪Y) ∧ Disjoint A Y

/-- Net packet gains under an arbitrary common clearance of old sites. -/
theorem exchange {k N d : ℕ} (hk : 3≤k) {A Q X T : Finset ℕ} (R : Finset ℕ)
    (fit : A⊆range N) (cap : APFree k A) (budget : r k N≤A.card+d)
    (ti : T⊆X) (tf : APFree k T) (sep : Separated T Q)
    (profit : ∀t∈X,FreshProfit k N A Q t)
    (glue : ∀U⊆A\R, APFree k U → ∀S : Finset ℕ,
      (∀y∈S,∃t∈X,y∈Q.image (t+·) ∧ y<N) →
      APFree k S → (∀y∈S,APFree k (insert y U)) → APFree k (U∪S)) :
    T.card≤d+R.card := by
  classical
  have choice (t : ℕ) : ∃Y H : Finset ℕ,t∈T →
      Y⊆Q.image (t+·) ∧ Y⊆range N ∧ H.card<Y.card ∧ APFree k ((A\H)∪Y) ∧ Disjoint A Y := by
    by_cases ht : t∈T
    · obtain ⟨Y,H,attrs⟩ := profit t (ti ht)
      exact ⟨Y,H,fun _=>attrs⟩
    · exact ⟨∅,∅,fun e=>(ht e).elim⟩
  choose Y H setup using choice
  let allY := T.biUnion Y
  let allH := T.biUnion H
  let rest := (A\R)\allH
  have left {t : ℕ} (ht : t∈T) : rest⊆A\H t := by
    intro x hx
    obtain ⟨xa,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp xa).1,fun h=>no (mem_biUnion.mpr ⟨t,ht,h⟩)⟩
  have oldfit : rest⊆range N := sdiff_subset.trans (sdiff_subset.trans fit)
  have yfree {t : ℕ} (ht : t∈T) : APFree k (Y t) := fun a v row=>
    (setup t ht).2.2.2.1 a v (fun i hi=>mem_union_right _ (row i hi))
  have allf := family_free hk tf sep Y (fun t ht=>(setup t ht).1) (fun _ ht=>yfree ht)
  have oldfree : APFree k rest := fun a v row=>cap a v (fun i hi=>(mem_sdiff.mp (mem_sdiff.mp (row i hi)).1).1)
  have joint := glue rest sdiff_subset oldfree allY (by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact ⟨t,ti ht,(setup t ht).1 yt,mem_range.mp ((setup t ht).2.1 yt)⟩) allf (by
      intro y hy
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
      intro a v row
      apply (setup t ht).2.2.2.1 a v
      intro i hi
      rcases mem_insert.mp (row i hi) with eq|old
      · exact mem_union_right _ (eq ▸ yt)
      · exact mem_union_left _ (left ht old))
  have space : rest∪allY⊆range N := by
    intro x hx
    rcases mem_union.mp hx with old|add
    · exact oldfit old
    · obtain ⟨t,ht,xt⟩ := mem_biUnion.mp add
      exact (setup t ht).2.1 xt
  have dis : Disjoint rest allY := disjoint_left.mpr (fun x hx hy=>by
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (setup t ht).2.2.2.2 ((mem_sdiff.mp (mem_sdiff.mp hx).1).1) yt)
  have actual := le_r space joint
  rw [card_union_of_disjoint dis] at actual
  have separateY : (T:Set ℕ).PairwiseDisjoint Y := by
    intro t ht u hu neq
    apply disjoint_left.mpr
    intro y ty uy
    obtain ⟨a,ha,ea⟩ := mem_image.mp ((setup t ht).1 ty)
    obtain ⟨b,hb,eb⟩ := mem_image.mp ((setup u hu).1 uy)
    have eq := sep t ht u hu u hu a ha b hb b hb (by omega)
    omega
  have countY : allY.card=∑t∈T,(Y t).card := card_biUnion separateY
  have countH : allH.card≤∑t∈T,(H t).card := card_biUnion_le
  have gains := sum_le_sum (s:=T) (fun t ht=>show (H t).card+1≤(Y t).card from (setup t ht).2.2.1)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at gains
  have lost := card_le_card_sdiff_add_card (s:=A\R) (t:=allH)
  change (A\R).card≤rest.card+allH.card at lost
  have removed := card_le_card_sdiff_add_card (s:=A) (t:=R)
  omega

theorem band_cost {k N h d b u w : ℕ} (hk : 3≤k) (hw : 0<w) {A Q X : Finset ℕ}
    (fit : A⊆range N) (cap : APFree k A) (budget : r k (N+h)≤A.card+d)
    (ne : Q.Nonempty) (band : X⊆Ico b (b+w))
    (clear : ∀t∈X,∀y∈Q.image (t+·),y<N+h → y∈Ico (N+u) (N+u+u))
    (profit : ∀t∈X,Profitable k (N+h) A Q t) :
    X.card*r k w≤2*w*((16*Q.card^3)*d) := by
  classical
  obtain ⟨V,vs,vf,size⟩ := sample (by omega : 0<k) band hw
  obtain ⟨T,ts,sz,sep⟩ := separate V Q ne
  have ti : T⊆X := ts.trans vs
  have oldfit : A⊆range (N+h) := fun x hx=>mem_range.mpr (by have := mem_range.mp (fit hx);omega)
  have tf : APFree k T := fun a v row=>vf a v (fun i hi=>ts (row i hi))
  have fresh (t : ℕ) (ht : t∈X) : FreshProfit k (N+h) A Q t := by
    obtain ⟨Y,H,yq,yfit,gain,ok⟩ := profit t ht
    refine ⟨Y,H,yq,yfit,gain,ok,disjoint_left.mpr ?_⟩
    intro z za zy
    have left := mem_range.mp (fit za)
    have right := (mem_Ico.mp (clear t ht z (yq zy) (mem_range.mp (yfit zy)))).1
    omega
  have bound := exchange hk ∅ oldfit cap budget ti tf sep fresh (by
    intro U us uf S place sf safe
    apply band_union (u:=u) (by omega : 0<k) (us.trans (sdiff_subset.trans fit)) uf _ sf safe
    intro y hy
    obtain ⟨t,ht,yt,yn⟩ := place y hy
    exact clear t ht y yt yn)
  simp only [card_empty,Nat.add_zero] at bound
  exact size.trans (Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_left _ bound)))

private theorem shell_cost {k N h d L w : ℕ} (hk : 3≤k) (hw : 0<w) {A Q X : Finset ℕ}
    (fit : A⊆range N) (cap : APFree k A) (budget : r k (N+h)≤A.card+d)
    (pack : Q⊆range L) (ne : Q.Nonempty)
    (band : X⊆Ico ((N+L)+w) ((N+L)+w+w))
    (profit : ∀t∈X,Profitable k (N+h) A Q t) :
    X.card*r k w≤2*w*((16*Q.card^3)*d) := by
  apply band_cost hk hw fit cap budget ne band (u:=L+w) _ profit
  intro t ht y member _
  obtain ⟨q,hq,rfl⟩ := mem_image.mp member
  have loc := mem_Ico.mp (band ht); have off := mem_range.mp (pack hq)
  exact mem_Ico.mpr ⟨by omega,by omega⟩

/-- In the outer half the target horizon clears all new sites regardless
of the packet diameter. -/
theorem outer_half {k N w d : ℕ} (hk : 3≤k) (hw : 0<w) {A Q X : Finset ℕ}
    (fit : A⊆range N) (cap : APFree k A) (budget : r k (N+2*w)≤A.card+d)
    (ne : Q.Nonempty) (band : X⊆Ico (N+w) (N+w+w))
    (profit : ∀t∈X,Profitable k (N+2*w) A Q t) :
    X.card*r k w≤2*w*((16*Q.card^3)*d) := by
  apply band_cost hk hw fit cap budget ne band (u:=w) _ profit
  intro t ht y hy high
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy
  have lower := (mem_Ico.mp (band ht)).1
  exact mem_Ico.mpr ⟨by omega,by omega⟩

/-- A positive measured fraction of profitable starts gives a strict
multiplicative gain at the larger length for a near-maximal source. -/
theorem growth_test {k N w : ℕ} (hk : 3≤k) (hw : 0<w) {A Q X : Finset ℕ}
    (fit : A⊆range N) (cap : APFree k A) (ne : Q.Nonempty) (band : X⊆Ico (N+w) (N+w+w))
    (profit : ∀t∈X,Profitable k (N+2*w) A Q t) (B C : ℕ)
    (many : w≤(B+1)*X.card) (width_bound : N≤(C+1)*w) :
    r k N≤((C+1)*(B+1)*(32*Q.card^3))*(r k (N+2*w)-A.card) := by
  let d := r k (N+2*w)-A.card
  have slack : r k (N+2*w)≤A.card+d := by dsimp [d];omega
  have earned := outer_half hk hw fit cap slack ne band profit
  have cost : w*r k w≤w*((B+1)*(32*Q.card^3)*d) := calc
    _ ≤ ((B+1)*X.card)*r k w := Nat.mul_le_mul_right _ many
    _ = (B+1)*(X.card*r k w) := by ring
    _ ≤ (B+1)*(2*w*(16*Q.card^3*d)) := Nat.mul_le_mul_left _ earned
    _ = _ := by ring
  have blocks (m : ℕ) : r k ((m+1)*w)≤(m+1)*r k w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul (m+1),Nat.succ_mul (m+1)]
      exact (r_add_le k _ _ (by omega)).trans (Nat.add_le_add_right ih _)
  exact ((r_mono k width_bound).trans (blocks C)).trans ((Nat.mul_le_mul_left (C+1)
    (Nat.le_of_mul_le_mul_left cost hw)).trans_eq (by dsimp [d];ring))

/-- Every listed start can profit from its own choice of insertions and
deletions. The cost depends cubically on the number of allowed offsets. -/
theorem profitable_starts {k N h d L : ℕ} (hk : 3≤k) {A Q X : Finset ℕ}
    (fit : A⊆range N) (cap : APFree k A) (budget : r k (N+h)≤A.card+d)
    (pack : Q⊆range L) (ne : Q.Nonempty) (starts : X⊆Ico N (N+h))
    (profit : ∀t∈X,Profitable k (N+h) A Q t) (u J : ℕ) (hu : 0<u) (cover : h≤2^J*u) :
    (X.card-L-u)*r k h≤2*(2^J*u)*J*((16*Q.card^3)*d) := by
  let E := X∩Ico (N+L) (N+L+h)
  have loc : E⊆Ico (N+L) (N+L+h) := inter_subset_right
  have bound := dyadic_count (by omega : 0<k) loc (D:=(16*Q.card^3)*d) (by
    intro w hw
    apply shell_cost hk hw fit cap budget pack ne inter_subset_right
    intro t ht
    exact profit _ (mem_inter.mp (mem_inter.mp ht).1).1) u J hu cover
  have small : X\E⊆Ico N (N+L) := by
    intro t ht
    obtain ⟨tx,miss⟩ := mem_sdiff.mp ht
    have limits := mem_Ico.mp (starts tx)
    apply mem_Ico.mpr
    exact ⟨limits.1,by
      by_contra! high
      exact miss (mem_inter.mpr ⟨tx,mem_Ico.mpr ⟨high,by omega⟩⟩)⟩
  have tail : (X\E).card≤L := by simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card small
  have count := card_sdiff_add_card_eq_card (show E⊆X from inter_subset_left)
  exact (Nat.mul_le_mul_right _ (show X.card-L-u≤E.card-u by omega)).trans bound

end
end Erdos142ExteriorPackets
