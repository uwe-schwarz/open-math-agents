import Erdos142SparseComponents

/-! # The stride distribution of a sparse expanding progression graph

A step law must cross short arcs after every invertible modular dilation.
The arc threshold is expressed in terms of the actual smaller interval
extremum. -/
namespace Erdos142StrideSpectrum
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical Pointwise

variable {p : ℕ} [NeZero p]

def dist (s : ZMod p) : ℕ := min s.val (p-s.val)

def window (h : ℕ) (ξ b : ZMod p) (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun x => (b+ξ*(x:ZMod p)).val<h)

/-- Any two sites on opposite sides of a window give a cut hyperedge. -/
def crosses (k : ℕ) (U : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (∃i∈range k, w.1+i*w.2∈U) ∧ (∃j∈range k, w.1+j*w.2∉U)

noncomputable def boundary (k N : ℕ) (B U : Finset ℕ) := (progressions k N B).filter (crosses k U)

theorem sums_small {N h Q : ℕ} (ξ b : ZMod p) (inj : Function.Injective (fun x => ξ*x))
    (room : 2*N≤p*Q) (B : Finset ℕ) (fit : B⊆range N) :
    ((window h ξ b B)+(window h ξ b B)).card≤Q*(2*h) := by
  let W := window h ξ b B
  let enc (x : ℕ) := (x/p,(2*b+ξ*(x:ZMod p)).val)
  have high {x} (hx : x∈W+W) : x<2*N := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    have := mem_range.mp (fit (mem_filter.mp hu).1)
    have := mem_range.mp (fit (mem_filter.mp hv).1)
    omega
  have sub : (W+W).image enc⊆range Q ×ˢ range (2*h) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have qBound := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr ((high hx).trans_le (by simpa [mul_comm] using room))
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    refine mem_product.mpr ⟨mem_range.mpr qBound,mem_range.mpr ?_⟩
    have he : 2*b+ξ*((u+v:ℕ):ZMod p)=(b+ξ*(u:ZMod p))+(b+ξ*(v:ZMod p)) := by push_cast; ring
    dsimp only [enc]; rw [he]
    have z := ZMod.val_add_le (b+ξ*(u:ZMod p)) (b+ξ*(v:ZMod p))
    have lu := (mem_filter.mp hu).2
    have lv := (mem_filter.mp hv).2
    omega
  have one : Set.InjOn enc (↑(W+W)) := by
    intro u hu v hv eq
    have qeq : u/p=v/p := congrArg Prod.fst eq
    have same : 2*b+ξ*(u:ZMod p)=2*b+ξ*(v:ZMod p) := ZMod.val_injective _ (congrArg Prod.snd eq)
    have castEq := inj (add_left_cancel same)
    have rem : u%p=v%p := by simpa only [ZMod.val_natCast] using congrArg ZMod.val castEq
    calc
      u = p*(u/p)+u%p := (Nat.div_add_mod ..).symm
      _ = p*(v/p)+v%p := by rw [qeq,rem]
      _ = v := Nat.div_add_mod .. 
  simpa only [card_image_of_injOn one,card_product,card_range] using card_le_card sub

/-- At a fixed fraction of the true extremum, a uniformly short relative
arc meets the short-interval threshold, independently of the ambient length. -/
theorem calibrate {k N h Q m C J : ℕ} (hk : 3≤k) (hm : 0 < m) (B : Finset ℕ)
    (occupied : B.Nonempty) (near : r k N≤C*B.card)
    (scale : 3^J*(64*Q*h)≤N) (choice : 1024*m*C<7*2^J) :
    1024*m*r k (64*Q*h)<7*B.card*r k (2*m) := by
  have grow (j n : ℕ) : 2^j*r k n≤r k (3^j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^j*n))
  have size := (grow J (64*Q*h)).trans ((r_mono k scale).trans near)
  have one : 1≤r k (2*m) := by
    have sub : ({0}:Finset ℕ)⊆range (2*m) := by simp [hm]
    have free : APFree k {0} := by intro a d all; have g := all 1 (by omega); simp only [one_mul,mem_singleton] at g;omega
    simpa using le_r sub free
  have e := Nat.mul_le_mul_left (1024*m) size
  have lt := Nat.mul_lt_mul_of_pos_right choice (card_pos.mpr occupied)
  have last := Nat.mul_le_mul_left (7*B.card) one
  apply Nat.lt_of_mul_lt_mul_left (a:=2^J)
  have loss := Nat.mul_le_mul_left (2^J) last
  nlinarith only [e,lt,loss]

/-- A sparse set of potentially extremal size cannot put half its vertices
into a sufficiently short arc at any invertible frequency. -/
theorem arcs_small {k N h Q m : ℕ} (hk : 3≤k) (hm : 0 < m) (room : 2*N≤p*Q)
    (ξ : ZMod p) (inj : Function.Injective (fun x => ξ*x)) (B : Finset ℕ) (fit : B⊆range N)
    (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q*h)<7*B.card*r k (2*m)) (b : ZMod p) :
    2*(window h ξ b B).card≤B.card := by
  classical
  let W := window h ξ b B
  have sub : W⊆B := filter_subset ..
  by_contra! big
  have mon : progressions k N W⊆progressions k N B := by
    intro w hw
    obtain ⟨inside,pos,sites⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨inside,pos,fun j hj => sub (sites j hj)⟩
  have small : (progressions k N W).card≤2*m*W.card := calc
    _ ≤ m*B.card := (card_le_card mon).trans budget
    _ ≤ m*(2*W.card) := Nat.mul_le_mul_left m (Nat.le_of_lt big)
    _ = _ := by ring
  have localBound :=  Erdos142SparseComponents.chart_bound hk (by omega : 0<2*m) W W
    (sub.trans fit) (Subset.rfl) small
  have cardS := sums_small (h:=h) ξ b inj room B fit
  have smaller := r_mono k (Nat.mul_le_mul_left 32 cardS)
  rw [show 32*(Q*(2*h))=64*Q*h by ring] at smaller
  have charge := localBound.trans (Nat.mul_le_mul_left (256*(2*m)) smaller)
  have positive := Nat.mul_le_mul_right (r k (2*m)) (Nat.mul_le_mul_left 7 (Nat.le_of_lt big))
  dsimp only [W] at charge positive ⊢
  nlinarith only [charge,positive,gap]

private def band (v : ZMod p) (l u : ℕ) := univ.filter (fun b : ZMod p => l≤(b+v).val ∧ (b+v).val<u)

private theorem card_band (v : ZMod p) (l u : ℕ) : (band v l u).card≤u-l := by
  have h : (band v l u).card≤(Ico l u).card := by
    apply card_le_card_of_injOn (fun b => (b+v).val)
    · intro b hb; exact mem_Ico.mpr (mem_filter.mp hb).2
    · intro b _ c _ eq; exact add_right_cancel (ZMod.val_injective _ eq)
  simpa using h

private def flips (h : ℕ) (x y : ZMod p) :=
  univ.filter (fun b : ZMod p => ((b+x).val<h ∧ h≤(b+y).val) ∨ ((b+y).val<h ∧ h≤(b+x).val))

private theorem forward (h : ℕ) (x z : ZMod p) :
    (flips h x (x+z)).card≤2*z.val := by
  have sub : flips h x (x+z)⊆band x (h-z.val) h ∪ band x (p-z.val) p := by
    intro b hb
    obtain inside|outside := (mem_filter.mp hb).2
    · apply mem_union_left
      apply mem_filter.mpr
      have le := ZMod.val_add_le (b+x) z
      rw [add_assoc] at le
      exact ⟨mem_univ _,by omega⟩
    · apply mem_union_right
      apply mem_filter.mpr
      have need : p≤(b+x).val+z.val := by
        by_contra! short
        have eq := ZMod.val_add_of_lt short
        rw [add_assoc] at eq
        omega
      exact ⟨mem_univ _,by have := ZMod.val_lt (b+x); omega⟩
  have h₁ := card_band x (h-z.val) h
  have h₂ := card_band x (p-z.val) p
  have both := (card_le_card sub).trans (card_union_le ..)
  omega

private theorem flip_bound (h : ℕ) (x z : ZMod p) :
    (flips h x (x+z)).card≤2*dist z := by
  have right := forward h x z
  have left := forward h (x+z) (-z)
  have reverse : flips h (x+z) (x+z+-z)=flips h x (x+z) := by
    ext b; simp [flips,or_comm]
  rw [reverse] at left
  by_cases ez : z=0
  · simp [ez,flips,dist]
  · let _ : NeZero z := ⟨ez⟩
    rw [ZMod.val_neg_of_ne_zero] at left
    unfold dist
    omega

private theorem first_flip {k : ℕ} (F : ℕ→Prop)
    (yes : ∃i∈range k, F i) (no : ∃i∈range k, ¬F i) :
    ∃i∈range (k-1), (F i ∧ ¬F (i+1)) ∨ (F (i+1) ∧ ¬F i) := by
  classical
  by_contra! none
  have stable {i} (hi : i+1<k) : F i ↔ F (i+1) := by
    have h := none i (mem_range.mpr (by omega))
    tauto
  have base (i : ℕ) (hi : i<k) : F 0 ↔ F i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (stable hi)
  obtain ⟨u,hu,fu⟩ := yes
  obtain ⟨v,hv,fv⟩ := no
  exact fv ((base v (mem_range.mp hv)).mp ((base u (mem_range.mp hu)).mpr fu))

private def enters (h : ℕ) (v : ZMod p) := univ.filter (fun b : ZMod p => (b+v).val<h)

private theorem enters_card (h : ℕ) (hp : h≤p) (v : ZMod p) : (enters h v).card=h := by
  let S : Finset (ZMod p) := (range h).image (fun i : ℕ => (i:ZMod p))
  have sm {x : ZMod p} : x∈S ↔ x.val<h := by
    constructor
    · intro hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      have small := mem_range.mp hi
      rwa [ZMod.val_natCast_of_lt (small.trans_le hp)]
    · intro lt
      exact mem_image.mpr ⟨x.val,mem_range.mpr lt,ZMod.natCast_zmod_val x⟩
  have si : Set.InjOn (fun i : ℕ => (i:ZMod p)) (↑(range h)) := by
    intro i hi j hj eq
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hp),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hp)] using congrArg ZMod.val eq
  have sz : S.card=h := by simp [S,card_image_of_injOn si]
  have eq : (enters h v).image (fun u => u+v)=S := by
    ext x
    constructor
    · intro hit; obtain ⟨u,hu,rfl⟩ := mem_image.mp hit
      exact sm.mpr (mem_filter.mp hu).2
    · intro hit
      refine mem_image.mpr ⟨x-v,mem_filter.mpr ⟨mem_univ _,?_⟩,sub_add_cancel ..⟩
      simpa using sm.mp hit
  have ce := congrArg Finset.card eq
  rwa [card_image_of_injective _ (fun _ _ e=>add_right_cancel e),sz] at ce

private noncomputable def events (k h : ℕ) (ξ : ZMod p) (B : Finset ℕ) (w : ℕ×ℕ) :=
  univ.filter (fun b : ZMod p => crosses k (window h ξ b B) w)

private theorem event_bound {k N h : ℕ} (hp : h≤p) (ξ : ZMod p) (B : Finset ℕ)
    {w : ℕ×ℕ} (hw : w∈progressions k N B) :
    (events k h ξ B w).card ≤ min (k*h) (2*(k-1)*dist (ξ*(w.2:ZMod p))) := by
  classical
  let X (j : ℕ) := w.1+j*w.2
  let V (j : ℕ) := ξ*(X j:ZMod p)
  let z := ξ*(w.2:ZMod p)
  have sites (j : ℕ) (hj : j<k) : X j∈B := (mem_filter.mp hw).2.2 j (mem_range.mpr hj)
  have memW (j : ℕ) (hj : j<k) (b : ZMod p) : X j∈window h ξ b B ↔ (b+V j).val<h := by
    simp [window,V,sites j hj]
  have step (j : ℕ) : V (j+1)=V j+z := by dsimp [V,X,z]; push_cast; ring
  apply le_min
  · have sub : events k h ξ B w ⊆ (range k).biUnion (fun j => enters h (V j)) := by
      intro b hb
      obtain ⟨j,hj,site⟩ := ((mem_filter.mp hb).2).1
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,(memW j (mem_range.mp hj) b).mp site⟩⟩
    have e := (card_le_card sub).trans card_biUnion_le
    simpa only [enters_card _ hp,sum_const,card_range,smul_eq_mul] using e
  · have sub : events k h ξ B w ⊆ (range (k-1)).biUnion (fun j => flips h (V j) (V j+z)) := by
      intro b hb
      obtain ⟨yes,no⟩ := (mem_filter.mp hb).2
      obtain ⟨j,hj,flip⟩ := first_flip (fun i => X i∈window h ξ b B) yes no
      have js := mem_range.mp hj
      rw [memW j (by omega),memW (j+1) (by omega),step j] at flip
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,by simpa only [not_lt] using flip⟩⟩
    calc
      _ ≤ ∑j∈range (k-1),(flips h (V j) (V j+z)).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑_j∈range (k-1),2*dist z := sum_le_sum (fun _ _ => flip_bound ..)
      _ = _ := by simp [z]; ring

/-- Every invertible orientation gives a lower bound for a truncated first
moment of all progression strides, counted with their true multiplicities. -/
theorem stride_bound {k N h Q m K : ℕ} (hk : 3≤k) (hm : 0 < m) (hp : h≤p)
    (room : 2*N≤p*Q) (ξ : ZMod p) (inj : Function.Injective (fun x => ξ*x))
    (B : Finset ℕ) (fit : B⊆range N) (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q*h)<7*B.card*r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card) :
    h*B.card ≤ K*∑w∈progressions k N B, min (k*h) (2*(k-1)*dist (ξ*(w.2:ZMod p))) := by
  classical
  have cuts (b : ZMod p) := expand (window h ξ b B) (filter_subset ..)
    (arcs_small hk hm room ξ inj B fit budget gap b)
  have mass : (∑b : ZMod p,(window h ξ b B).card)=h*B.card := by
    simp only [window,card_filter]
    rw [sum_comm]
    calc
      _ = ∑x∈B,(enters h (ξ*(x:ZMod p))).card := by simp only [enters,card_filter]
      _ = _ := by simp [enters_card _ hp,mul_comm]
  have flow : (∑b : ZMod p,(boundary k N B (window h ξ b B)).card)=
      ∑w∈progressions k N B,(events k h ξ B w).card := by
    simp only [boundary,events,card_filter]; rw [sum_comm]
  calc
    _ = ∑b : ZMod p,(window h ξ b B).card := mass.symm
    _ ≤ ∑b : ZMod p,K*(boundary k N B (window h ξ b B)).card := sum_le_sum (fun b _ => cuts b)
    _ = K*(∑w∈progressions k N B,(events k h ξ B w).card) := by rw [←mul_sum,flow]
    _ ≤ _ := Nat.mul_le_mul_left K (sum_le_sum (fun _ hw => event_bound hp ξ B hw))

/-- A positive fraction of the progression edges make a definite jump at
every invertible frequency. -/
theorem far_steps {k N h Q m K L : ℕ} (hk : 3≤k) (hm : 0 < m) (hh : 0<h) (hp : h≤p)
    (room : 2*N≤p*Q) (ξ : ZMod p) (inj : Function.Injective (fun x => ξ*x))
    (B : Finset ℕ) (fit : B⊆range N) (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q*h)<7*B.card*r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card)
    (short : 4*K*(k-1)*m*L≤h) :
    B.card≤2*K*k*((progressions k N B).filter
      (fun w => L<dist (ξ*(w.2:ZMod p)))).card := by
  classical
  let E := progressions k N B
  let far (w : ℕ×ℕ) := L<dist (ξ*(w.2:ZMod p))
  have cut := stride_bound hk hm hp room ξ inj B fit budget gap expand
  have pt (w : ℕ×ℕ) : min (k*h) (2*(k-1)*dist (ξ*(w.2:ZMod p)))≤
      2*(k-1)*L+(if far w then k*h else 0) := by
    split_ifs with bound
    · exact (min_le_left ..).trans (by omega)
    · simp only [far,not_lt] at bound
      simpa using (min_le_right ..).trans (Nat.mul_le_mul_left (2*(k-1)) bound)
  have total := (sum_le_sum (s:=E) (fun w _ => pt w))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at total
  have pay := cut.trans (Nat.mul_le_mul_left K total)
  have small₁ := Nat.mul_le_mul_left (4*K*(k-1)*L) budget
  have small₂ := Nat.mul_le_mul_right B.card short
  change B.card≤2*K*k*(E.filter far).card
  apply Nat.le_of_mul_le_mul_left (c:=h) _ hh
  change E.card ≤ m*B.card at budget
  change 4*K*(k-1)*L*E.card≤_ at small₁
  nlinarith only [pay,small₁,small₂]

end Erdos142StrideSpectrum
