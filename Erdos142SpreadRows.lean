import Erdos142DefectPatterns
import Erdos142SparseExtraction
import Erdos142Summatory
import Erdos142AffinePairs

/-! Match positive-step progressions in a compressed interval while putting
an upper bound on the number selected at each common difference. -/
noncomputable section
namespace Erdos142SpreadRows
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical

def sites (k : ℕ) (e : ℕ×ℕ) : Finset ℕ := (range k).image (fun j=>e.1+j*e.2)

def countStep (M : Finset (ℕ×ℕ)) (d : ℕ) := (M.filter (fun e=>e.2=d)).card

/-- A set too large to have a sparse progression hypergraph has a matching
covering a fixed fraction, with a quota on each difference. -/
theorem matching {k H D q : ℕ} (hk : 2≤k) (dp : 0<D) (qp : 0<q)
    (B : Finset ℕ) (fit : B⊆range H) (quota : B.card≤D*q)
    (large : 256*D*r k H < 7*B.card*r k D) :
    ∃ M⊆progressions k H B, (M:Set (ℕ×ℕ)).Pairwise (fun e f=>Disjoint (sites k e) (sites k f)) ∧
      (∀d,countStep M d≤q) ∧ B.card≤2*k*M.card := by
  classical
  let E := progressions k H B
  let allowed (M : Finset (ℕ×ℕ)) :=
    (M:Set (ℕ×ℕ)).Pairwise (fun e f=>Disjoint (sites k e) (sites k f)) ∧ ∀ d,countStep M d≤q
  let pool := E.powerset.filter allowed
  have ne : pool.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,by simp [allowed,countStep]⟩⟩
  obtain ⟨M,hm,best⟩ := pool.exists_max_image Finset.card ne
  obtain ⟨sub,dis,counts⟩ := mem_filter.mp hm
  have part := mem_powerset.mp sub
  refine ⟨M,part,dis,counts,?_⟩
  by_contra! small
  let used := M.biUnion (sites k)
  let R := B \ used
  have usedSize : used.card≤k*M.card := card_biUnion_le.trans (by
    calc
      _ ≤ ∑ _e∈M,k := sum_le_sum (fun e _=>
        (card_image_le (f:=fun j=>e.1+j*e.2) (s:=range k)).trans_eq (card_range k))
      _ = _ := by simp [mul_comm])
  have half : B.card ≤ 2*R.card := by
    have h := card_le_card_sdiff_add_card (s:=B) (t:=used)
    change B.card ≤ R.card+used.card at h
    nlinarith only [h,small,usedSize]
  let S := (M.image Prod.snd).filter (fun d=>q≤countStep M d)
  have active (e : ℕ×ℕ) (he : e∈progressions k H R) : e.2∈S := by
    obtain ⟨box,ed,walk⟩ := mem_filter.mp he
    have sits : sites k e⊆R := by
      intro a ha; obtain ⟨j,hj,rfl⟩ := mem_image.mp ha; exact walk j hj
    have heE : e∈E := mem_filter.mpr ⟨box,ed,fun j hj=>(mem_sdiff.mp (walk j hj)).1⟩
    have apart (f) (hf : f∈M) : Disjoint (sites k e) (sites k f) :=
      disjoint_left.mpr (fun {x} hx hy=>(mem_sdiff.mp (sits hx)).2 (mem_biUnion.mpr ⟨f,hf,hy⟩))
    have occupied : e.1∈sites k e := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    have fresh : e∉M := fun h=>disjoint_left.mp (apart e h) occupied occupied
    have full : q≤countStep M e.2 := by
      by_contra! room
      have more : insert e M∈pool := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (insert_subset heE part),?_,?_⟩
        · rw [coe_insert,Set.pairwise_insert]
          exact ⟨dis,fun f hf _=>⟨apart f hf,(apart f hf).symm⟩⟩
        · intro d
          by_cases eq : e.2=d
          · subst d
            simpa [countStep,filter_insert,fresh] using Nat.succ_le_of_lt room
          · simpa [countStep,filter_insert,eq] using counts d
      have h := best _ more
      rw [card_insert_of_notMem fresh] at h; omega
    have non : (M.filter (fun f=>f.2=e.2)).Nonempty := card_pos.mp (qp.trans_le full)
    obtain ⟨f,hf⟩ := non
    exact mem_filter.mpr ⟨mem_image.mpr ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩,full⟩
  have budget : S.card≤D := by
    have sum : S.card*q ≤ M.card := calc
      _ = ∑ _d∈S,q := by simp
      _ ≤ ∑d∈S,countStep M d := sum_le_sum (fun d hd=>(mem_filter.mp hd).2)
      _ ≤ ∑d∈M.image Prod.snd,countStep M d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
      _ = M.card := by
        dsimp only [countStep]
        rw [sum_card_fiberwise_eq_card_filter]
        exact congrArg card (filter_true_of_mem (fun e he=>mem_image_of_mem Prod.snd he))
    have mb : M.card≤B.card := by nlinarith only [small, Nat.le_mul_of_pos_left M.card (by omega : 0<2*k)]
    exact Nat.le_of_mul_le_mul_right (sum.trans (mb.trans quota)) qp
  have fitR : R⊆range H := sdiff_subset.trans fit
  have embed : progressions k H R⊆R ×ˢ S := by
    intro e he
    have start := (mem_filter.mp he).2.2 0 (mem_range.mpr (by omega))
    exact mem_product.mpr ⟨by simpa using start,active e he⟩
  have sparse : (progressions k H R).card ≤ D*R.card := by
    exact (card_le_card embed).trans (by rw [card_product,Nat.mul_comm]; exact Nat.mul_le_mul_right _ budget)
  obtain ⟨V,subV,cap,sz⟩ := Erdos142SparseExtraction.extract hk dp R fitR sparse
  have upper := le_r (subV.trans fitR) cap
  nlinarith only [Nat.mul_le_mul_right (7*r k D) half,sz,Nat.mul_le_mul_left (256*D) upper,large]


open Erdos142DefectPatterns

def row (lift : ℕ→ℕ) (e : ℕ×ℕ) (j : ℕ) := lift (e.1+j*e.2)

variable {p : ℕ} [Fact p.Prime]

def slope (u : ZMod p) (lift : ℕ→ℕ) (e : ℕ×ℕ) : ZMod p :=
  u*((row lift e 1:ZMod p)-(row lift e 0:ZMod p))

private theorem two_steps {t : ℕ} (ht : 0<t) (u : ZMod p) {x y a d : ℕ} (pos : 0<d)
    (zero : bucket t u x=a) (one : bucket t u y=a+d) :
    let n := (u*((y:ZMod p)-x)).val/t
    n=d ∨ n+1=d := by
  let v := (u*(x:ZMod p)).val
  let w := (u*(y:ZMod p)).val
  change v/t=a at zero
  change w/t=a+d at one
  have order : v≤w := by
    by_contra! bad
    have h : w/t≤v/t := Nat.div_le_div_right bad.le
    omega
  have id : (u*((y:ZMod p)-x)).val=w-v := by rw [mul_sub,ZMod.val_sub order]
  dsimp only
  rw [id]
  have hv := Nat.div_add_mod v t
  have hw := Nat.div_add_mod w t
  have hdiff := Nat.div_add_mod (w-v) t
  have sv := Nat.mod_lt v ht
  have sw := Nat.mod_lt w ht
  have sd := Nat.mod_lt (w-v) ht
  rw [zero] at hv
  rw [one,Nat.mul_add] at hw
  have lo : (w-v)/t≤d := by
    by_contra! bigger
    have step := Nat.mul_le_mul_left t (show d+1≤(w-v)/t by omega)
    rw [Nat.mul_add_one] at step
    omega
  have hi : d≤(w-v)/t+1 := by
    by_contra! smaller
    have step := Nat.mul_le_mul_left t (show (w-v)/t+2≤d by omega)
    rw [Nat.mul_add] at step
    omega
  omega

/-- The lifted rows share one short nonzero defect vector. Distinct rows
use disjoint chart sites, and at most twice the chart-step quota share any
fixed original first displacement. -/
theorem spread {k N t H D q : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t) (len : p≤H*t)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (u : ZMod p) (hu : u≠0)
    (dp : 0<D) (qp : 0<q)
    (quota : (A.image (bucket t u)).card≤D*q)
    (large : 256*D*r k H < 7*(A.image (bucket t u)).card*r k D) :
    let B := A.image (bucket t u)
    ∃ lift : ℕ→ℕ, (∀v∈B,lift v∈A ∧ bucket t u (lift v)=v) ∧
      ∃ b∈menu k p t, ∃ M⊆progressions k H B,
        (M:Set (ℕ×ℕ)).Pairwise (fun e f=>Disjoint (sites k e) (sites k f)) ∧
        (∀e∈M,code k u (row lift e)=b) ∧ B.card≤2*k*(4*t+2)^(k-2)*M.card ∧
        ∀ s : ZMod p,(M.filter (fun e=>slope u lift e=s)).card≤2*q := by
  classical
  let B := A.image (bucket t u)
  have inside : B⊆range H := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr ((u*x).val_lt.trans_le len))
  have chooseSite (y : ℕ) : ∃ x : ℕ, y∈B → x∈A ∧ bucket t u x=y := by
    by_cases h : y∈B
    · obtain ⟨x,hx,eq⟩ := mem_image.mp h; exact ⟨x,fun _=>⟨hx,eq⟩⟩
    · exact ⟨0,fun h'=>False.elim (h h')⟩
  choose lift sectionOk using chooseSite
  obtain ⟨F,sub,dis,quotaF,size⟩ := matching (by omega : 2≤k) dp qp B inside quota large
  let label (e : ℕ×ℕ) := code k u (row lift e)
  have starts (e) (he : e∈F) (j : ℕ) (hj : j<k) := sectionOk _
    ((mem_filter.mp (sub he)).2.2 j (mem_range.mpr hj))
  have labelIn (e) (he : e∈F) : label e∈menu k p t :=
    code_of_positive hk hp ht A fit cap u hu _ (fun j hj=>(starts e he j hj).1)
      (mem_filter.mp (sub he)).2.1 (fun j hj=>(starts e he j hj).2)
  have bp : 0<B.card := by
    by_contra! z
    have eq : B.card=0 := by omega
    change 256*D*r k H < 7*B.card*r k D at large
    simp [eq] at large
  have fn : F.Nonempty := by
    by_contra z
    have eq := not_nonempty_iff_eq_empty.mp z
    rw [eq,card_empty,Nat.mul_zero] at size
    omega
  let slice (b : Fin (k-2)→ZMod p) := F.filter (fun e=>label e=b)
  obtain ⟨b,hb,best⟩ := (menu k p t).exists_max_image (fun b=>(slice b).card) (by obtain ⟨e,he⟩ := fn; exact ⟨label e,labelIn e he⟩) 
  have total : F.card≤(4*t+2)^(k-2)*(slice b).card := calc
    _ ≤ (slice b).card*(menu k p t).card := card_le_mul_card_image_of_maps_to (f:=label)
      (fun e he=>labelIn e he) _ (fun z hz=>best z hz)
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (menu_card k p t)
  have part : slice b⊆F := filter_subset .. 
  refine ⟨lift,sectionOk,b,hb,slice b,part.trans sub,?_,?_,?_,?_⟩
  · exact dis.mono (by exact_mod_cast part)
  · exact fun e he=>(mem_filter.mp he).2
  · calc _ ≤ 2*k*F.card := size
         _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*k) total
  · intro s
    let d := s.val/t
    have pair : (slice b).filter (fun e=>slope u lift e=s) ⊆
        F.filter (fun e=>e.2=d) ∪ F.filter (fun e=>e.2=d+1) := by
      intro e he
      obtain ⟨mem,hs⟩ := mem_filter.mp he
      have hf := part mem
      have eq0 := (starts e hf 0 (by omega)).2
      have eq1 := (starts e hf 1 (by omega)).2
      have step := two_steps ht u ((mem_filter.mp (sub hf)).2.1)
        (by simpa [row] using eq0 : bucket t u (row lift e 0)=e.1)
        (by simpa [row] using eq1 : bucket t u (row lift e 1)=e.1+e.2)
      change (slope u lift e).val/t=e.2 ∨ (slope u lift e).val/t+1=e.2 at step
      rw [hs] at step
      rcases step with a|a
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,a.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hf,a.symm⟩)
    exact (card_le_card pair).trans (card_union_le .. |>.trans (by
      have h0 := quotaF d; have h1 := quotaF (d+1); dsimp only [countStep] at h0 h1; omega))


/-- Behrend's loss at a square logarithmic scale is exponential in its
square root. -/
theorem square_scale {k : ℕ} (hk : 3≤k) (m : ℕ) :
    2^(m*m) ≤ 2^(8*m)*r k (2^(m*m)) := by
  have low := Erdos142AffinePairs.behrend_le hk (2^(m*m))
  push_cast at low
  have l1 : Real.log 2≤1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := (by norm_num : (1:ℝ)/2≤0.6931471803) |>.trans Real.log_two_gt_d9.le
  have sq : Real.sqrt (Real.log ((2:ℝ)^(m*m))) ≤ (m:ℝ) := by
    rw [Real.log_pow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left l1 (by positivity : (0:ℝ) ≤ m*m)]
  have fac : (1:ℝ) ≤ (2:ℝ)^(8*m)*Real.exp (-4*Real.sqrt (Real.log ((2:ℝ)^(m*m)))) := by
    rw [←Real.exp_log (by positivity : (0:ℝ)<2^(8*m)),←Real.exp_add,Real.log_pow]
    apply Real.one_le_exp_iff.mpr
    push_cast
    nlinarith only [sq,mul_le_mul_of_nonneg_right l2 (Nat.cast_nonneg (α:=ℝ) m)]
  have scale := mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ)≤2^(8*m))
  have scaled := mul_le_mul_of_nonneg_right fac (by positivity : (0:ℝ)≤2^(m*m))
  exact_mod_cast (by nlinarith only [scale,scaled] :
    (2:ℝ)^(m*m)≤(2:ℝ)^(8*m)*r k (2^(m*m)))

/-- The number of doubled sites in a chart controls the loss on passing to
one representative of each occupied site. -/
theorem image_loss (A : Finset ℕ) {t : ℕ} (ht : 0<t) (u : ZMod p) :
    A.card≤(A.image (bucket t u)).card+(clashes A t u).card := by
  let removed := (clashes A t u).image Prod.fst
  let B := A \ removed
  have part : B⊆A := sdiff_subset
  have inj : Set.InjOn (bucket t u) ↑B := by
    intro x hx y hy eq
    by_contra ne
    have e : (x,y)∈clashes A t u := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨part hx,part hy⟩,ne⟩,Erdos142SumsetModel.rounded ht u (by
        change bucket t u x+bucket t u y=2*bucket t u y; rw [eq]; omega)⟩
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),e,rfl⟩)
  have bound : B.card≤(A.image (bucket t u)).card := by
    rw [←card_image_of_injOn inj]
    exact card_le_card (image_subset_image part)
  exact (card_le_card_sdiff_add_card (s:=A) (t:=removed)).trans (Nat.add_le_add bound card_image_le)

/-- At fixed source fraction, a linear change of the chart scale in m
allows a quadratic exponent in the cap on repetitions of a first step. -/
theorem near_max {k N z m : ℕ} (hk : 3≤k) (hp : 2*N≤p) (room : p≤4*N)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty)
    (size : r k N ≤ 2^z*A.card) (u : ZMod p) (hu : u≠0) :
    let j := 8*m+z+9
    let t := 8*3^j
    let H := N/3^j
    let B := A.image (bucket t u)
    3^j≤N → 2*(clashes A t u).card≤A.card →
      ∃ lift : ℕ→ℕ, (∀v∈B,lift v∈A ∧ bucket t u (lift v)=v) ∧
        ∃ b∈menu k p t, ∃ M⊆progressions k H B,
          (M:Set (ℕ×ℕ)).Pairwise (fun e f=>Disjoint (sites k e) (sites k f)) ∧
          (∀e∈M,code k u (row lift e)=b) ∧ A.card≤4*k*(4*t+2)^(k-2)*M.card ∧
          ∀ s : ZMod p,(M.filter (fun e=>slope u lift e=s)).card≤2*(A.card/2^(m*m)+1) := by
  let j := 8*m+z+9
  let J := 3^j
  let t := 8*J
  let H := N/J
  let B := A.image (bucket t u)
  let D := 2^(m*m)
  dsimp only
  intro long few
  have tp : 0<t := by dsimp [t,J]; positivity
  have jp : 0<J := pow_pos (by decide) _
  have dp : 0<D := pow_pos (by decide) _
  have hpos : 0<H := Nat.div_pos long jp
  have len : p≤H*t := by
    have eq := Nat.div_add_mod N J
    have md := Nat.mod_lt N jp
    change J*H+N%J=N at eq
    have plus := Nat.mul_le_mul_left J hpos
    dsimp only [t]
    nlinarith
  have loss := image_loss A tp u
  change A.card≤B.card+(clashes A t u).card at loss
  change 2*(clashes A t u).card≤A.card at few
  have good : A.card≤2*B.card := by omega
  have chart := Erdos142Summatory.small_scale (N:=N) hk j
  change 2^j*r k H≤r k N at chart
  have pay := square_scale hk m
  change D≤2^(8*m)*r k D at pay
  have factor : 2^j=2^(8*m)*2^z*512 := by simp [j,pow_add]
  have large : 256*D*r k H<7*B.card*r k D := by
    have a := ne.card_pos
    have bp : 0<B.card := by omega
    have rp : 0<r k D := by
      by_contra! zero
      have h : r k D=0 := by omega
      rw [h,Nat.mul_zero] at pay; omega
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    have reach := chart.trans (size.trans (Nat.mul_le_mul_left (2^z) good))
    have a1 := Nat.mul_le_mul_left (256*D) reach
    have a2 := Nat.mul_le_mul_right (512*2^z*B.card) pay
    have extra : 0 < 2^j*(B.card*r k D) := by positivity
    rw [factor] at a1 extra ⊢
    nlinarith only [a1,a2,extra]
  have quota : B.card≤D*(A.card/D+1) :=
    (card_image_le (s:=A) (f:=bucket t u)).trans (Nat.lt_mul_div_succ A.card dp).le
  obtain ⟨f,hf,b,hb,M,sub,dis,labels,mass,slopes⟩ := spread hk hp tp len A fit cap u hu
    dp (Nat.succ_pos (A.card/D)) quota large
  refine ⟨f,hf,b,hb,M,sub,dis,labels,?_,slopes⟩
  change B.card≤2*k*(4*t+2)^(k-2)*M.card at mass
  change A.card≤4*k*(4*t+2)^(k-2)*M.card
  nlinarith only [good,mass]


/-- Subtracting any two rows of a fixed defect gives an exact progression.
Its common difference records their two original first displacements. -/
theorem differences {k : ℕ} (u : ZMod p) (lift : ℕ→ℕ) (e f : ℕ×ℕ)
    (same : code k u (row lift e)=code k u (row lift f)) (j : ℕ) (hj : j<k) :
    u*((row lift e j:ZMod p)-row lift f j) =
      u*((row lift e 0:ZMod p)-row lift f 0)+
        (j:ZMod p)*(slope u lift e-slope u lift f) := by
  let v (n : ℕ) := u*((row lift e n:ZMod p)-row lift f n)
  let d := slope u lift e-slope u lift f
  change v j=v 0+(j:ZMod p)*d
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|j
    · simp
    rcases j with _|j
    · simp [d,slope,v]; ring
    have h := congrFun same (⟨j,by omega⟩ : Fin (k-2))
    change u*Erdos142DefectTransversals.defect _ _ _ =
      u*Erdos142DefectTransversals.defect _ _ _ at h
    simp only [Erdos142DefectTransversals.defect,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    have mid : v j+v (j+2)=2*v (j+1) := by
      dsimp only [v]
      linear_combination h
    have z := ih j (by omega) (by omega)
    have o := ih (j+1) (by omega) (by omega)
    rw [z,o] at mid
    push_cast at mid ⊢
    linear_combination mid

/-- Counting with replacement, there are at most v|M| ordered pairs of
rows giving a constant progression when a fixed first displacement has at
most v representatives. -/
theorem equal_slope_pairs (u : ZMod p) (lift : ℕ→ℕ) (M : Finset (ℕ×ℕ)) (v : ℕ)
    (few : ∀ s : ZMod p,(M.filter (fun e=>slope u lift e=s)).card≤v) :
    ((M ×ˢ M).filter (fun z=>slope u lift z.1=slope u lift z.2)).card≤M.card*v := by
  classical
  rw [card_filter,sum_product]
  calc
    _ ≤ ∑ _e∈M,v := sum_le_sum (fun e _=> by
      simpa only [card_filter,eq_comm] using few (slope u lift e))
    _ = _ := by simp

/-- Each marginal of the pair of rows embeds into the unrestricted
ordered source pairs, for an arbitrary condition on two original sites. -/
theorem pair_marginals {k H : ℕ} (A B : Finset ℕ) (g lift : ℕ→ℕ)
    (readback : ∀y∈B,lift y∈A ∧ g (lift y)=y)
    (M : Finset (ℕ×ℕ)) (sub : M⊆progressions k H B)
    (dis : (M:Set (ℕ×ℕ)).Pairwise (fun e f=>Disjoint (sites k e) (sites k f)))
    (j : ℕ) (hj : j<k) (C : ℕ×ℕ→Prop) :
    ((M ×ˢ M).filter (fun z=>C (row lift z.1 j,row lift z.2 j))).card ≤
      ((A ×ˢ A).filter C).card := by
  classical
  have ok (e) (he : e∈M) := readback _ ((mem_filter.mp (sub he)).2.2 j (mem_range.mpr hj))
  have inj (e f) (he : e∈M) (hf : f∈M) (eq : row lift e j=row lift f j) : e=f := by
    by_contra ne
    have same := congrArg g eq
    change g (lift (e.1+j*e.2))=g (lift (f.1+j*f.2)) at same
    rw [(ok e he).2,(ok f hf).2] at same
    exact disjoint_left.mp (dis he hf ne) (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
      (mem_image.mpr ⟨j,mem_range.mpr hj,same.symm⟩)
  apply card_le_card_of_injOn (fun z=>(row lift z.1 j,row lift z.2 j))
  · intro z hz
    obtain ⟨pair,cond⟩ := mem_filter.mp hz
    obtain ⟨e,f⟩ := mem_product.mp pair
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(ok _ e).1,(ok _ f).1⟩,cond⟩
  · intro x hx y hy same
    obtain ⟨x0,x1⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨y0,y1⟩ := mem_product.mp (mem_filter.mp hy).1
    exact Prod.ext (inj _ _ x0 y0 (congrArg Prod.fst same)) (inj _ _ x1 y1 (congrArg Prod.snd same))

end Erdos142SpreadRows
