import Erdos142DefectTransversals

/-! A dilation detects a full progression of prescribed nonzero second
differences on the original set. The coordinates of this pattern can be
chosen from a short fixed list after applying the dilation. -/
noncomputable section
namespace Erdos142DefectPatterns
open Finset Erdos142General Erdos142SumsetModel Erdos142DefectTransversals
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

def code (k : ℕ) (u : ZMod p) (x : ℕ→ℕ) (i : Fin (k-2)) : ZMod p :=
  u*defect (x i) (x (i.val+1)) (x (i.val+2))

def menu (k p t : ℕ) [NeZero p] : Finset (Fin (k-2)→ZMod p) :=
  (Fintype.piFinset (fun _ : Fin (k-2) => short p t)).erase 0

theorem menu_card (k p t : ℕ) [NeZero p] : (menu k p t).card ≤ (4*t+2)^(k-2) := by
  apply (card_le_card (erase_subset ..)).trans
  simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (short_card p t) (k-2)

def bucket (t : ℕ) (u : ZMod p) (x : ℕ) := (u*x).val/t

def Aligned (k t : ℕ) (u : ZMod p) (x : ℕ→ℕ) : Prop :=
  ∃ a d : ℕ, ∀ j<k, bucket t u (x j)=a+j*d

def CoversPatterns (k t : ℕ) (u : ZMod p) (A : Finset ℕ)
    (marks : (Fin (k-2)→ZMod p)→Finset ℕ) : Prop :=
  ∀ x : ℕ→ℕ, (∀ j<k, x j∈A) → Aligned k t u x → code k u x≠0 → ∃ j<k, x j∈marks (code k u x)

private theorem zero_lifts {k N : ℕ} (hp : 2*N≤p) (u : ZMod p) (hu : u≠0)
    (x : ℕ→ℕ) (fit : ∀ j<k, x j<N) (zero : code k u x=0) :
    ∀ j, j+2<k → x j+x (j+2)=2*x (j+1) := by
  intro j hj
  let i : Fin (k-2) := ⟨j,by omega⟩
  have h := congrFun zero i
  change u*defect (x j) (x (j+1)) (x (j+2))=0 at h
  have e := congrArg ZMod.val (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu))
  have a := fit j (by omega)
  have b := fit (j+1) (by omega)
  have c := fit (j+2) hj
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x j+x (j+2)<p by omega),
    Nat.mod_eq_of_lt (show 2*x (j+1)<p by omega)] using e

/-- A lifted positive-step chart progression has a short nonzero defect vector. -/
theorem code_of_positive {k N t : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (u : ZMod p) (hu : u≠0)
    (x : ℕ→ℕ) (hits : ∀ j<k,x j∈A) {a d : ℕ} (pos : 0<d)
    (line : ∀ j<k,bucket t u (x j)=a+j*d) : code k u x∈menu k p t := by
  refine mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr (fun i=> ?_)⟩
  · intro zero
    have same := first_equal (by omega : 2≤k) cap x hits
      (zero_lifts hp u hu x (fun j hj=>mem_range.mp (fit (hits j hj))) zero)
    have z := line 0 (by omega)
    have o := line 1 (by omega)
    rw [same] at z
    simp at z o
    omega
  · have hi := i.isLt
    apply rounded ht u
    change bucket t u (x i)+bucket t u (x (i.val+2))=2*bucket t u (x (i.val+1))
    rw [line _ (by omega), line _ (by omega), line _ (by omega)]
    ring

/-- After removing one transversal for each short pattern, the chart is
injective and its image is progression-free. A chart with equal values is
allowed, which accounts for collisions of distinct original sites. -/
theorem chart {k N t H : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t) (len : p≤H*t)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (u : ZMod p) (hu : u≠0)
    (marks : (Fin (k-2)→ZMod p)→Finset ℕ) (cover : CoversPatterns k t u A marks) :
    A.card ≤ r k H + ∑ b∈menu k p t,(marks b).card := by
  let g := bucket t u
  let bad := (menu k p t).biUnion marks
  let B := A \ bad
  have sub : B⊆A := sdiff_subset
  have same (x : ℕ→ℕ) (hit : ∀ j<k,x j∈B)
      (aligned : Aligned k t u x) : x 0=x 1 := by
    obtain ⟨a,d,line⟩ := aligned
    have affine (j : ℕ) (hj : j+2<k) : g (x j)+g (x (j+2))=2*g (x (j+1)) := by
      change bucket t u _+bucket t u _=2*bucket t u _
      rw [line j (by omega),line (j+2) hj,line (j+1) (by omega)]; ring
    have source (j) (hj : j<k) := sub (hit j hj)
    by_cases z : code k u x=0
    · exact first_equal (by omega : 2≤k) cap x source
        (zero_lifts hp u hu x (fun j hj=>mem_range.mp (fit (source j hj))) z)
    have member : code k u x∈menu k p t := mem_erase.mpr ⟨z,Fintype.mem_piFinset.mpr (fun i=>by
      have hi := i.isLt
      exact rounded ht u (affine i (by omega)))⟩
    obtain ⟨j,hj,h⟩ := cover x source ⟨a,d,line⟩ z
    exact False.elim ((mem_sdiff.mp (hit j hj)).2 (mem_biUnion.mpr ⟨_,member,h⟩))
  have inj : Set.InjOn g ↑B := by
    intro a ha b hb eq
    change a∈B at ha
    change b∈B at hb
    let x (j : ℕ) := if j=0 then a else b
    have constant (j : ℕ) : g (x j)=g b := by by_cases z : j=0 <;> simp [x,z,eq]
    have h := same x (fun j _=>by by_cases z : j=0 <;> simp [x,z,ha,hb]) ⟨g b,0,fun j _=>by simpa only [Nat.mul_zero,Nat.add_zero] using constant j⟩
    simpa [x] using h
  have free : APFree k (B.image g) := by
    intro a d hit
    have pre (j : ℕ) : ∃v : ℕ, j<k → v∈B ∧ g v=a+j*d := by
      by_cases hj : j<k
      · obtain ⟨v,hv,e⟩ := mem_image.mp (hit j hj)
        exact ⟨v,fun _=>⟨hv,e⟩⟩
      · exact ⟨0,fun h=>(hj h).elim⟩
    choose x hx using pre
    have flat := same x (fun j hj=>(hx j hj).1) ⟨a,d,fun j hj=>(hx j hj).2⟩
    have a0 := (hx 0 (by omega)).2
    have a1 := (hx 1 (by omega)).2
    rw [flat] at a0
    simp only [zero_mul,add_zero] at a0
    simp only [one_mul] at a1
    omega
  have inside : B.image g⊆range H := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr ((u*x).val_lt.trans_le len))
  have b := le_r inside free
  rw [card_image_of_injOn inj] at b
  exact (card_le_card_sdiff_add_card (s:=A) (t:=bad)).trans (Nat.add_le_add b card_biUnion_le)

/-- A normalized pattern of k−2 defects has a large transversal. -/
theorem large {k N t H m : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t) (len : p≤H*t)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (u : ZMod p) (hu : u≠0)
    (marks : (Fin (k-2)→ZMod p)→Finset ℕ) (cover : CoversPatterns k t u A marks)
    (gap : r k H+(4*t+2)^(k-2)*m<A.card) : ∃ b∈menu k p t, m<(marks b).card := by
  by_contra! small
  have sum : (∑ b∈menu k p t,(marks b).card)≤(4*t+2)^(k-2)*m := calc
    _ ≤ ∑ _b∈menu k p t,m := sum_le_sum small
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (menu_card k p t)
  exact (Nat.not_le_of_lt gap) ((chart hk hp ht len A fit cap u hu marks cover).trans
    (Nat.add_le_add_left sum _))


/-- The original sites used by a tuple, irrespective of repetitions. -/
def support (k : ℕ) (x : ℕ→ℕ) := (range k).image x

def family (k t : ℕ) (A : Finset ℕ) (u : ZMod p) (b : Fin (k-2)→ZMod p) :=
  A.powerset.filter (fun T=>∃ x : ℕ→ℕ, T=support k x ∧ Aligned k t u x ∧ code k u x=b)

theorem maximal (F : Finset (Finset ℕ)) (k : ℕ)
    (sizes : ∀ T∈F, T.Nonempty ∧ T.card≤k) :
    ∃ M⊆F, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      (∀ T∈F, ∃ x∈T, x∈M.biUnion id) ∧ (M.biUnion id).card≤k*M.card := by
  let candidates := F.powerset.filter (fun M : Finset (Finset ℕ)=>(M:Set (Finset ℕ)).Pairwise Disjoint)
  have ne : candidates.Nonempty := ⟨∅,by simp [candidates]⟩
  obtain ⟨M,good,best⟩ := candidates.exists_max_image Finset.card ne
  obtain ⟨sub,pairwise⟩ := mem_filter.mp good
  have part := mem_powerset.mp sub
  refine ⟨M,part,pairwise,?_,card_biUnion_le.trans ?_⟩
  · intro T hT
    by_contra! none
    have dis (V) (hV : V∈M) : Disjoint T V := disjoint_left.mpr (fun {x} hx hv=>
      none x hx (mem_biUnion.mpr ⟨V,hV,hv⟩))
    have out : T∉M := by
      intro inn
      obtain ⟨x,hx⟩ := (sizes T hT).1
      exact disjoint_left.mp (dis T inn) hx hx
    have new : insert T M∈candidates := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hT part),?_⟩
      rw [coe_insert,Set.pairwise_insert]
      exact ⟨pairwise,fun V hV _=>⟨dis V hV,(dis V hV).symm⟩⟩
    have big := best _ new
    rw [card_insert_of_notMem out] at big
    omega
  · exact (sum_le_sum (s:=M) (fun T hT=>(sizes T (part hT)).2)).trans_eq (by simp [mul_comm])

/-- The pattern can be realized by many mutually disjoint original
supports. Every nonzero multiplier has such a pattern. -/
theorem packing {k N t H m : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t) (len : p≤H*t)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) (u : ZMod p) (hu : u≠0)
    (gap : r k H+(4*t+2)^(k-2)*(k*m)<A.card) :
    ∃ b∈menu k p t, ∃ M⊆family k t A u b, (M:Set (Finset ℕ)).Pairwise Disjoint ∧ m<M.card := by
  have size (b : Fin (k-2)→ZMod p) (T) (hT : T∈family k t A u b) : T.Nonempty ∧ T.card≤k := by
    obtain ⟨x,rfl,_⟩ := (mem_filter.mp hT).2
    exact ⟨⟨x 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩,
      card_image_le.trans_eq (card_range k)⟩
  choose M sub pairwise hit budget using fun b=>maximal (family k t A u b) k (size b)
  let marks (b : Fin (k-2)→ZMod p) := (M b).biUnion id
  have cover : CoversPatterns k t u A marks := by
    intro x hx aligned nz
    have member : support k x∈family k t A u (code k u x) := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_,⟨x,rfl,aligned,rfl⟩⟩
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact hx j (mem_range.mp hj)
    obtain ⟨v,hv,hh⟩ := hit _ _ member
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact ⟨j,mem_range.mp hj,hh⟩
  obtain ⟨b,hb,rich⟩ := large hk hp ht len A fit cap u hu marks cover gap
  exact ⟨b,hb,M b,sub b,pairwise b,Nat.lt_of_mul_lt_mul_left (rich.trans_le (budget b))⟩

/-- At a fixed positive fraction of the true interval maximum, both the
alphabet and the proportion in the disjoint matching only depend on k
and the retained fraction. The field multiplier is arbitrary. -/
theorem near_max {k N j : ℕ} (hk : 3≤k) (hp : 2*N≤p) (room : p≤4*N)
    (long : 3^j≤N) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A)
    (ne : A.Nonempty) (size : 4*r k N≤2^j*A.card) (u : ZMod p) (hu : u≠0) :
    let t := 8*3^j
    ∃ b∈menu k p t, ∃ M⊆family k t A u b, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      A.card/(4*(4*t+2)^(k-2)*k)<M.card := by
  let J := 3^j
  let H := N/J
  let t := 8*J
  have jp : 0<J := pow_pos (by decide) _
  have hpos : 0<H := Nat.div_pos long jp
  have len : p≤H*t := by
    have eq := Nat.div_add_mod N J
    have md := Nat.mod_lt N jp
    change J*H+N%J=N at eq
    have plus := Nat.mul_le_mul_left J hpos
    dsimp only [t]
    nlinarith
  have ternary (i w : ℕ) : 2^i*r k w≤r k (3^i*w) := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*w))
  have hh : 4*r k H≤A.card := by
    have h := (ternary j H).trans (r_mono k (show 3^j*H≤N by dsimp only [H,J]; rw [mul_comm]; exact Nat.div_mul_le_self ..))
    exact Nat.le_of_mul_le_mul_left (show 2^j*(4*r k H)≤2^j*A.card by
      nlinarith only [Nat.mul_le_mul_left 4 h,size]) (pow_pos (by decide : 0<2) j)
  let n := (4*t+2)^(k-2)
  let m := A.card/(4*n*k)
  have budget : m*(4*n*k)≤A.card := Nat.div_mul_le_self .. 
  have a := ne.card_pos
  have gap : r k H+n*(k*m)<A.card := by nlinarith only [budget,hh,a]
  exact packing hk hp (show 0<t by dsimp [t]; positivity) len A fit cap u hu gap

/-- A superset of the ordered distinct pairs put in the same chart bin. -/
def clashes (A : Finset ℕ) (t : ℕ) (u : ZMod p) :=
  ((A ×ˢ A).filter (fun q=>q.1≠q.2)).filter (fun q=>u*defect q.1 q.2 q.2∈short p t)

/-- Across multipliers the cost of removing all collisions is at most
the chart width times the square of the source size. -/
theorem total_clashes {N : ℕ} (hp : 2*N≤p) (A : Finset ℕ) (fit : A⊆range N) (t : ℕ) :
    (∑ u : ZMod p,(clashes A t u).card)≤(4*t+2)*A.card^2 := by
  let F := (A ×ˢ A).filter (fun q=>q.1≠q.2)
  have ct (q : ℕ × ℕ) (hq : q∈F) :
      (∑ u : ZMod p, if u*defect q.1 q.2 q.2∈short p t then 1 else 0 : ℕ)=(short p t).card := by
    obtain ⟨pair,ne⟩ := mem_filter.mp hq
    obtain ⟨a,b⟩ := mem_product.mp pair
    have lo := mem_range.mp (fit a)
    have hi := mem_range.mp (fit b)
    have nz : defect (p:=p) q.1 q.2 q.2≠0 := by
      intro z
      have e := congrArg ZMod.val (sub_eq_zero.mp z)
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show q.1+q.2<p by omega),
        Nat.mod_eq_of_lt (show 2*q.2<p by omega)] at e
      omega
    rw [←Equiv.sum_comp (Equiv.mulRight₀ _ nz).symm]
    simp [Equiv.mulRight₀,nz]
  have eq (u : ZMod p) : (clashes A t u).card =
      ∑ q∈F,if u*defect q.1 q.2 q.2∈short p t then 1 else 0 := by simp [clashes,F]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _q∈F,(short p t).card := sum_congr rfl (fun q h=>ct q h)
    _ = (short p t).card*F.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul (short_card p t) ((card_filter_le ..).trans_eq (by simp [pow_two]))

/-- When few sites collide, every support in the matching can have full
size k, with distinct sites in all k roles. -/
theorem distinct_packing {k N t H m : ℕ} (hk : 3≤k) (hp : 2*N≤p) (ht : 0<t)
    (len : p≤H*t) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A)
    (u : ZMod p) (hu : u≠0)
    (gap : r k H+(4*t+2)^(k-2)*(k*m)+(clashes A t u).card<A.card) :
    ∃ b∈menu k p t, ∃ M⊆family k t A u b, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      m<M.card ∧ ∀ T∈M, T.card=k := by
  let removed := (clashes A t u).image Prod.fst
  let B := A \ removed
  have sub : B⊆A := sdiff_subset
  have lost := (card_le_card_sdiff_add_card (s:=A) (t:=removed)).trans
    (Nat.add_le_add_left (card_image_le (s:=clashes A t u) (f:=Prod.fst)) _)
  have g : r k H+(4*t+2)^(k-2)*(k*m)<B.card := by
    change A.card≤B.card+(clashes A t u).card at lost
    omega
  have inj : Set.InjOn (bucket t u) ↑B := by
    intro x hx y hy eq
    by_contra ne
    have e : (x,y)∈clashes A t u := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub hx,sub hy⟩,ne⟩,rounded ht u (by
        change bucket t u x + bucket t u y = 2*bucket t u y; rw [eq]; omega)⟩
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),e,rfl⟩)
  obtain ⟨b,hb,M,each,dis,big⟩ := packing hk hp ht len B (sub.trans fit)
    (fun a d hit=>cap a d (fun j hj=>sub (hit j hj))) u hu g
  have members (T) (hT : T∈M) := mem_filter.mp (each hT)
  refine ⟨b,hb,M,fun T hT=>mem_filter.mpr ⟨mem_powerset.mpr
    ((mem_powerset.mp (members T hT).1).trans sub),(members T hT).2⟩,dis,big,?_⟩
  intro T hT
  obtain ⟨inside,x,rfl,⟨a,d,line⟩,eq⟩ := members T hT
  have src (j) (hj : j<k) : x j∈B := mem_powerset.mp inside (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  have dp : d≠0 := by
    rintro rfl
    have same (j) (hj : j<k) : x j=x 0 := inj (src j hj) (src 0 (by omega)) (by
      simpa only [Nat.mul_zero,Nat.add_zero] using (line j hj).trans (line 0 (by omega)).symm)
    apply (mem_erase.mp hb).1
    rw [←eq]
    ext i
    have hi := i.isLt
    change u*defect (x i.val) (x (i.val+1)) (x (i.val+2))=0
    rw [same i.val (by omega),same (i.val+1) (by omega),same (i.val+2) (by omega)]
    simp [defect,two_mul]
  rw [support,card_image_of_injOn _,card_range]
  intro i hi j hj e
  have h := congrArg (bucket t u) e
  rw [line i (mem_range.mp hi),line j (mem_range.mp hj)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero dp) (Nat.add_left_cancel h)

end Erdos142DefectPatterns
