import Erdos142ThreeBandGrowth
import Erdos142FourFaces

/-!
# Exterior extrapolations at a three-halves plateau

The two parity faces of one input furnish a central test with no cross
midpoints. All tests lacking an extrapolation from one outer copy can be
added simultaneously within a short interior window.
-/

namespace Erdos142ParityExterior

open Finset Erdos142General Erdos142DensityCells

/-- Central labels that evade extrapolation from both copies of the outer face. -/
def missing (B C : Finset ℕ) (L K : ℕ) : Finset ℕ := by
  classical
  exact C.filter (fun c => ∀ x ∈ B, ∀ y ∈ B,
    x+(L+c) ≠ 2*y ∧ K+x+(L+c) ≠ 2*(K+y))

theorem insert_window {H L K a b : ℕ} {B C : Finset ℕ}
    (hb : B ⊆ range H) (bf : ThreeAPFree (B : Set ℕ)) (cf : ThreeAPFree (C : Set ℕ))
    (gap : 2*H ≤ K+1) (midlo : H ≤ L+a) (midhi : L+b ≤ K)
    (shortlo : H+(b-a) ≤ L+a+1) (shorthi : L+b+(b-a) ≤ K+1)
    (guard : ∀ x∈B, ∀ y∈B, ∀ z∈C, x+y+K≠2*(L+z)) :
    2*B.card + (missing B C L K ∩ Ico a b).card ≤ r 3 (K+H) := by
  classical
  let D := missing B C L K ∩ Ico a b
  let left := B
  let mid := D.image (L+·)
  let right := B.image (K+·)
  let out := (left ∪ mid) ∪ right
  have low {x : ℕ} (h : x∈left) : x∈B ∧ x<H := ⟨h,mem_range.mp (hb h)⟩
  have middle {x : ℕ} (h : x∈mid) :
      ∃ z, z∈C ∧ a≤z ∧ z<b ∧
        (∀ u∈B, ∀ v∈B, u+(L+z)≠2*v ∧ K+u+(L+z)≠2*(K+v)) ∧ x=L+z := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hr⟩ := mem_inter.mp hz
    obtain ⟨hc,hg⟩ := mem_filter.mp hp
    exact ⟨z,hc,(mem_Ico.mp hr).1,(mem_Ico.mp hr).2,hg,rfl⟩
  have high {x : ℕ} (h : x∈right) : ∃ z∈B, z<H ∧ x=K+z := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨z,hz,mem_range.mp (hb hz),rfl⟩
  have dis1 : Disjoint left mid := by
    apply disjoint_left.mpr
    intro x p q
    obtain ⟨_,px⟩ := low p
    obtain ⟨z,_,zl,zu,_,eq⟩ := middle q
    omega
  have dis2 : Disjoint (left∪mid) right := by
    apply disjoint_left.mpr
    intro x p q
    obtain ⟨z,_,zu,eq⟩ := high q
    rcases mem_union.mp p with hp|hp
    · have := (low hp).2
      omega
    · obtain ⟨w,_,wl,wu,_,we⟩ := middle hp
      omega
  have inside : out ⊆ range (K+H) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · have := (low hx).2
        omega
      · obtain ⟨w,_,_,wu,_,we⟩ := middle hx
        omega
    · obtain ⟨w,_,wu,we⟩ := high hx
      omega
  have origin {x : ℕ} (hx : x∈out) : x∈left ∨ x∈mid ∨ x∈right := by
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have cap : APFree 3 out := by
    intro x d line
    by_contra! positive
    have l : x∈out := by simpa using line 0 (by decide)
    have c : x+d∈out := by simpa using line 1 (by decide)
    have r := line 2 (by decide)
    rcases origin l with px|px|px
    · obtain ⟨xl,xlo⟩ := low px
      rcases origin c with py|py|py
      · obtain ⟨yl,ylo⟩ := low py
        rcases origin r with pz|pz|pz
        · have := bf xl yl (low pz).1 (by omega)
          omega
        · obtain ⟨z,hz,_,_,ng,eq⟩ := middle pz
          exact (ng x xl (x+d) yl).1 (by omega)
        · obtain ⟨z,_,_,eq⟩ := high pz
          omega
      · obtain ⟨y,hy,yl,yu,_,ye⟩ := middle py
        rcases origin r with pz|pz|pz
        · have := (low pz).2
          omega
        · obtain ⟨z,_,zl,zu,_,ze⟩ := middle pz
          omega
        · obtain ⟨z,hz,_,ze⟩ := high pz
          exact (guard x xl z hz y hy) (by omega)
      · obtain ⟨y,_,yu,ye⟩ := high py
        have := mem_range.mp (inside r)
        omega
    · obtain ⟨u,hu,ul,uu,ng,ue⟩ := middle px
      rcases origin c with py|py|py
      · have := (low py).2
        omega
      · obtain ⟨v,hv,vl,vu,_,ve⟩ := middle py
        rcases origin r with pz|pz|pz
        · have := (low pz).2
          omega
        · obtain ⟨w,hw,_,_,_,we⟩ := middle pz
          have := cf hu hv hw (by omega)
          omega
        · obtain ⟨w,_,_,we⟩ := high pz
          omega
      · obtain ⟨v,hv,vl,ve⟩ := high py
        rcases origin r with pz|pz|pz
        · have := (low pz).2
          omega
        · obtain ⟨w,_,wl,wu,_,we⟩ := middle pz
          omega
        · obtain ⟨w,hw,_,we⟩ := high pz
          exact (ng w hw v hv).2 (by omega)
    · obtain ⟨u,hu,_,ue⟩ := high px
      rcases origin c with py|py|py
      · have := (low py).2
        omega
      · obtain ⟨v,_,_,vu,_,ve⟩ := middle py
        omega
      · obtain ⟨v,hv,_,ve⟩ := high py
        rcases origin r with pz|pz|pz
        · have := (low pz).2
          omega
        · obtain ⟨w,_,_,wu,_,we⟩ := middle pz
          omega
        · obtain ⟨w,hw,_,we⟩ := high pz
          have := bf hu hv hw (by omega)
          omega
  have card : out.card=2*B.card+D.card := by
    rw [show out=(left∪mid)∪right from rfl,card_union_of_disjoint dis2,card_union_of_disjoint dis1]
    have c1 : mid.card=D.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    have c2 : right.card=B.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [c1,c2]
    change B.card+D.card+B.card=_
    omega
  simpa [card,D] using le_r inside cap

/-- The two short end intervals cost at most two local extrema. The remaining
sites are partitioned into interior windows of width w. -/
theorem missing_bound {H L : ℕ} {B C : Finset ℕ} (hb : B ⊆ range H) (hc : C⊆range H)
    (bf : ThreeAPFree (B : Set ℕ)) (cf : ThreeAPFree (C : Set ℕ))
    (center : H-1 ≤ L) (center' : L≤H)
    (guard : ∀ x∈B, ∀ y∈B, ∀ z∈C, x+y+(2*H-1)≠2*(L+z))
    {w : ℕ} (hw : 0<w) (room : 2*w≤H) :
    (missing B C L (2*H-1)).card ≤
      2*r 3 (2*w)+(H/w)*(r 3 (3*H)-2*B.card) := by
  classical
  let E := missing B C L (2*H-1)
  let q := H/w
  let D := r 3 (3*H)-2*B.card
  have sub : E⊆C := filter_subset _ _
  have ef : ThreeAPFree (E : Set ℕ) := fun _ hx _ hy _ hz eq => cf (sub hx) (sub hy) (sub hz) eq
  have small (u v : ℕ) : mass E u v ≤ r 3 v := by
    have cap : ThreeAPFree ((E∩Ico u (u+v) : Finset ℕ) : Set ℕ) :=
      fun _ hx _ hy _ hz eq => ef (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 eq
    have bnd := cap.le_addRothNumber (show E∩Ico u (u+v) ⊆ Ico u (u+v) from inter_subset_right)
    simpa [mass,Erdos142BohrUpper.r_three_eq_roth,addRothNumber_Ico] using bnd
  have qlo : 2≤q := (Nat.le_div_iff_mul_le hw).mpr room
  have qhi : q*w≤H := Nat.div_mul_le_self H w
  have qend : H<q*w+w := by
    have eq := Nat.div_add_mod H w
    have remainder := Nat.mod_lt H hw
    dsimp [q]
    rw [Nat.mul_comm] at eq
    omega
  have core (j : ℕ) (hj : j<q-2) : mass E (w+j*w) w ≤ D := by
    let a := w+j*w
    have endroom : a+2*w≤H := by
      have := Nat.mul_le_mul_right w (show j+3≤q by omega)
      dsimp [a]
      rw [Nat.add_mul] at this
      omega
    have ins := insert_window hb bf cf (K:=2*H-1) (L:=L) (a:=a) (b:=a+w)
      (by omega) (by dsimp [a]; omega) (by omega) (by dsimp [a]; omega) (by omega) guard
    have upper := r_mono 3 (show 2*H-1+H≤3*H by omega)
    change (E∩Ico a (a+w)).card≤D
    dsimp [E,D] at *
    omega
  have mid := sum_cell_mass E w (q-2) w
  have middle : mass E w ((q-2)*w) ≤ (q-2)*D := by
    rw [←mid]
    simpa using sum_le_sum (s:=range (q-2)) (fun j hj => core j (mem_range.mp hj))
  let u := w+(q-2)*w
  have splitlen : u+w=q*w := by
    have eq : q=q-2+2 := by omega
    conv_rhs => rw [eq,Nat.add_mul]
    dsimp [u]
    omega
  have us : u≤H := by omega
  have head := (small 0 w).trans (r_mono 3 (show w≤2*w by omega))
  have tail := (small u (H-u)).trans (r_mono 3 (show H-u≤2*w by omega))
  have split1 := mass_add E 0 w ((q-2)*w)
  have split2 := mass_add E 0 u (H-u)
  have card : mass E 0 H=E.card := by
    simp only [mass,zero_add,Nat.Ico_zero_eq_range,inter_eq_left.mpr (sub.trans hc)]
  rw [Nat.add_sub_of_le us,card,zero_add] at split2
  rw [zero_add] at split1
  change mass E 0 u=_ at split1
  have scale := Nat.mul_le_mul_right D (show q-2≤q by omega)
  change E.card≤2*r 3 (2*w)+q*D
  omega

/-- Both signed orientations for the parity faces of the same ordinary cap.
The central starting positions differ by one, ensuring that both exclusions
give the same absolute wrapped defect 2H−1 in the original coordinates. -/
theorem parity_endpoints {H w : ℕ} {A : Finset ℕ} (free : APFree 3 A)
    (hw : 0<w) (room : 2*w≤H) :
    let B := Erdos142FourFaces.face A H 0 2
    let C := Erdos142FourFaces.face A H 1 2
    (missing B C H (2*H-1)).card ≤ 2*r 3 (2*w)+(H/w)*(r 3 (3*H)-2*B.card) ∧
    (missing C B (H-1) (2*H-1)).card ≤ 2*r 3 (2*w)+(H/w)*(r 3 (3*H)-2*C.card) := by
  let B := Erdos142FourFaces.face A H 0 2
  let C := Erdos142FourFaces.face A H 1 2
  have bfit : B⊆range H := filter_subset _ _
  have cfit : C⊆range H := filter_subset _ _
  have bf := (Erdos142BohrUpper.apFree_three_iff B).mp
    (Erdos142FourFaces.face_free free H 0 2 (by decide))
  have cf := (Erdos142BohrUpper.apFree_three_iff C).mp
    (Erdos142FourFaces.face_free free H 1 2 (by decide))
  have memB {x : ℕ} (hx : x∈B) : 2*x∈A := by simpa using (mem_filter.mp hx).2
  have memC {x : ℕ} (hx : x∈C) : 1+2*x∈A := (mem_filter.mp hx).2
  have af := (Erdos142BohrUpper.apFree_three_iff A).mp free
  constructor
  · apply missing_bound bfit cfit bf cf (by omega) le_rfl _ hw room
    intro x hx y hy z hz eq
    have := af (memB hx) (memC hz) (memB hy) (by omega)
    omega
  · apply missing_bound cfit bfit cf bf le_rfl (by omega) _ hw room
    intro x hx y hy z hz eq
    have := af (memC hx) (memB hz) (memC hy) (by omega)
    omega

private theorem padded_face {A : Finset ℕ} {H : ℕ} (fit : A⊆range (2*H)) (s j : ℕ) :
    Erdos142FourFaces.face A (H+s) j 2=Erdos142FourFaces.face A H j 2 := by
  ext z
  simp only [Erdos142FourFaces.face,mem_filter,mem_range]
  constructor
  · rintro ⟨_,h⟩
    have := mem_range.mp (fit h)
    exact ⟨by omega,h⟩
  · rintro ⟨hz,h⟩
    exact ⟨by omega,h⟩

/-- Across the entire signed macroscopic window, compare the sum of all
exceptional test counts with the extremal loss at its farthest end. -/
theorem macro_window {A : Finset ℕ} {H w : ℕ} (fit : A⊆range (2*H)) (free : APFree 3 A)
    (hw : 0<w) (room : 2*w≤H) (Q : ℕ) :
    let B := Erdos142FourFaces.face A H 0 2
    let C := Erdos142FourFaces.face A H 1 2
    let cost (b : ℕ) := 2*r 3 (2*w)+((H+Q)/w)*(r 3 (3*(H+Q))-2*b)
    (∑s∈range Q, (missing B C (H+s) (2*(H+s)-1)).card) ≤ Q*cost B.card ∧
    (∑s∈range Q, (missing C B (H+s-1) (2*(H+s)-1)).card) ≤ Q*cost C.card := by
  let B := Erdos142FourFaces.face A H 0 2
  let C := Erdos142FourFaces.face A H 1 2
  let cost (s b : ℕ) := 2*r 3 (2*w)+((H+s)/w)*(r 3 (3*(H+s))-2*b)
  have mono {s : ℕ} (hs : s≤Q) (b : ℕ) : cost s b ≤ cost Q b := by
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul
    · exact Nat.div_le_div_right (by omega)
    · exact Nat.sub_le_sub_right (r_mono 3 (by omega)) _
  have individual (s : ℕ) (hs : s<Q) :
      (missing B C (H+s) (2*(H+s)-1)).card ≤ cost Q B.card ∧
      (missing C B (H+s-1) (2*(H+s)-1)).card ≤ cost Q C.card := by
    obtain ⟨x,y⟩ := parity_endpoints (H:=H+s) free hw (by omega)
    simp only [padded_face fit] at x y
    exact ⟨x.trans (mono hs.le _),y.trans (mono hs.le _)⟩
  constructor
  · simpa [cost,B,C] using sum_le_sum (s:=range Q) (fun s hs => (individual s (mem_range.mp hs)).1)
  · simpa [cost,B,C] using sum_le_sum (s:=range Q) (fun s hs => (individual s (mem_range.mp hs)).2)

/-- Extrapolations leaving the original interval, using an endpoint of the
same parity as the midpoint. -/
def parityExterior (N : ℕ) (A : Finset ℕ) : Finset ℤ :=
  (((A ×ˢ A).filter (fun p => p.1%2=p.2%2)).image (fun p => 2*(p.1:ℤ)-p.2)).filter
    (fun z => z<0 ∨ (N:ℤ)≤z)

private def offsets (N x : ℕ) (E : Finset ℤ) : Finset ℕ :=
  E.image (fun e => ((e-(x:ℤ)).natAbs-(N+1))/2)

private theorem near (q a b : ℕ) (ha : a<2*q) (hb : b<2*q) (eq : a%q=b%q) :
    a=b ∨ a+q=b ∨ a=b+q := by
  have part (x : ℕ) (small : x<2*q) : (x<q ∧ x%q=x) ∨ (q≤x ∧ x%q=x-q) := by
    by_cases low : x<q
    · exact Or.inl ⟨low,Nat.mod_eq_of_lt low⟩
    · exact Or.inr ⟨by omega,(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))⟩
  rcases part a ha with al|ah <;> rcases part b hb with bl|bh <;> omega

/-- One odd modulus just above the interval length makes all but the displayed
fraction of the cap into a genuine cyclic cap, using only same-parity
extrapolations. -/
theorem cyclic {H w : ℕ} (hw : 0<w) (A : Finset ℕ) (fit : A⊆range (2*H))
    (free : APFree 3 A) :
    ∃ s<w, ∃ D : Finset (ZMod (2*H+1+2*s)), ThreeAPFree (D : Set (ZMod (2*H+1+2*s))) ∧
      w*(A.card-D.card) ≤ A.card*(parityExterior (2*H) A).card := by
  classical
  let E := parityExterior (2*H) A
  let bad (s : ℕ) := A.filter (fun x => s∈offsets (2*H) x E)
  have sum : (∑ s ∈ range w, (bad s).card) ≤ A.card*E.card := calc
    _ = ∑ x ∈ A, ∑ s ∈ range w, if s∈offsets (2*H) x E then 1 else 0 := by
      rw [sum_comm]
      simp [bad]
    _ ≤ ∑ _x ∈ A, E.card := by
      apply sum_le_sum
      intro x _
      simp only [sum_boole,Nat.cast_id]
      exact (card_le_card (fun _ h => (mem_filter.mp h).2 :
        (range w).filter (· ∈ offsets (2*H) x E) ⊆ offsets (2*H) x E)).trans card_image_le
    _ = _ := by simp
  obtain ⟨s,sw,minimal⟩ := (range w).exists_min_image (fun s => (bad s).card)
    (nonempty_range_iff.mpr hw.ne')
  have pay : w*(bad s).card ≤ A.card*E.card := by simpa using (sum_le_sum minimal).trans sum
  let q := 2*H+1+2*s
  have qpos : 0<q := by dsimp [q]; omega
  let _ : NeZero q := ⟨qpos.ne'⟩
  let S := A\bad s
  let D := S.image (fun x : ℕ => (x : ZMod q))
  have old {x : ℕ} (hx : x∈S) : x∈A := (mem_sdiff.mp hx).1
  have bound {x : ℕ} (hx : x∈S) : x<2*H := mem_range.mp (fit (old hx))
  have no {x y z : ℕ} (hx : x∈S) (hy : y∈S) (hz : z∈S) (par : x%2=y%2)
      (wrap : x+z+q=2*y ∨ x+z=2*y+q) : False := by
    let e : ℤ := 2*(y:ℤ)-x
    have xx := bound hx
    have yy := bound hy
    have zz := bound hz
    have ex : e∈E := by
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨old hy,old hx⟩,par.symm⟩,rfl⟩,?_⟩
      dsimp [q] at wrap
      dsimp [e]; omega
    have dist : (e-(z:ℤ)).natAbs=q := by
      rcases wrap with w|w
      · have eq : e-z=(q:ℤ) := by dsimp [e]; omega
        simp [eq]
      · have eq : e-z= -(q:ℤ) := by dsimp [e]; omega
        simp [eq]
    apply (mem_sdiff.mp hz).2
    apply mem_filter.mpr
    exact ⟨old hz,mem_image.mpr ⟨e,ex,by rw [dist]; dsimp [q]; omega⟩⟩
  have cap : ThreeAPFree (D : Set (ZMod q)) := by
    intro a ha b hb c hc mid
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have xx := bound hx
    have yy := bound hy
    have zz := bound hz
    have eq : (x+z)%q=(2*y)%q := by
      have cast : ((x+z:ℕ) : ZMod q)=((2*y:ℕ) : ZMod q) := by push_cast; linear_combination mid
      simpa only [ZMod.val_natCast] using congrArg ZMod.val cast
    rcases near q (x+z) (2*y) (by dsimp [q]; omega) (by dsimp [q]; omega) eq with ord|w|w
    · have := (Erdos142BohrUpper.apFree_three_iff A).mp free (old hx) (old hy) (old hz) (by omega)
      exact congrArg (fun t : ℕ => (t : ZMod q)) this
    · by_cases par : x%2=y%2
      · exact (no hx hy hz par (Or.inl w)).elim
      · have zp : z%2=y%2 := by dsimp [q] at w; omega
        exact (no hz hy hx zp (Or.inl (by omega))).elim
    · by_cases par : x%2=y%2
      · exact (no hx hy hz par (Or.inr w)).elim
      · have zp : z%2=y%2 := by dsimp [q] at w; omega
        exact (no hz hy hx zp (Or.inr (by omega))).elim
  have sz : D.card=S.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt (by have := bound hx; dsimp [q]; omega),
      ZMod.val_natCast_of_lt (by have := bound hy; dsimp [q]; omega)] at this
  have partition := card_sdiff_add_card_eq_card (filter_subset _ A : bad s⊆A)
  change S.card+(bad s).card=A.card at partition
  exact ⟨s,mem_range.mp sw,D,cap,by rwa [sz,show A.card-S.card=(bad s).card by omega]⟩

/-- A translate of a cyclic cap has at least its mean density on a window of
length at most twice its period. A nonzero vertical step cannot fit. -/
theorem sample_window {q T : ℕ} (hq : 0<q) (fit : T≤2*q) (D : Finset (ZMod q))
    (free : ThreeAPFree (D : Set (ZMod q))) : T*D.card ≤ q*r 3 T := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let W (b : ZMod q) := (range T).filter (fun t : ℕ => b+(t:ZMod q)∈D)
  have each (b : ZMod q) : (W b).card ≤ r 3 T := by
    apply le_r (filter_subset _ _)
    intro a d isAP
    have h0 := (mem_filter.mp (isAP 0 (by decide))).2
    have h1 := (mem_filter.mp (isAP 1 (by decide))).2
    have h2 := (mem_filter.mp (isAP 2 (by decide))).2
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1 h2
    have eq := free h0 h1 h2 (by ring)
    have zero : (d : ZMod q)=0 := by linear_combination -eq
    have small := mem_range.mp (mem_filter.mp (isAP 2 (by decide))).1
    have val := congrArg ZMod.val zero
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at val
  have shifts (i : ℕ) : (∑ b : ZMod q, if b+(i:ZMod q)∈D then 1 else 0)=D.card := by
    have e := Equiv.sum_comp (Equiv.addRight (i:ZMod q)) (fun b => if b∈D then 1 else (0:ℕ))
    change (∑ b : ZMod q, if b+(i:ZMod q)∈D then 1 else 0)=(∑ b : ZMod q, if b∈D then 1 else 0) at e
    simpa only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using e
  calc
    T*D.card = ∑ i∈range T, ∑ b : ZMod q, if b+(i:ZMod q)∈D then 1 else 0 := by simp [shifts]
    _ = ∑ b : ZMod q, (W b).card := by rw [sum_comm]; simp only [W,sum_boole,Nat.cast_id]
    _ ≤ ∑ _b : ZMod q, r 3 T := sum_le_sum (fun b _ => each b)
    _ = q*r 3 T := by simp [ZMod.card]

/-- A finite unrestricted interval lower bound accounting for all same-parity
exterior extrapolations, with a freely chosen search width for the modulus. -/
theorem interval {H w T : ℕ} (hw : 0<w) (ht : T≤4*H) (A : Finset ℕ)
    (fit : A⊆range (2*H)) (free : APFree 3 A) :
    w*T*A.card ≤ w*(2*H+2*w)*r 3 T+T*A.card*(parityExterior (2*H) A).card := by
  obtain ⟨s,sw,D,cap,pay⟩ := cyclic hw A fit free
  have sample := sample_window (q:=2*H+1+2*s) (T:=T) (by omega) (by omega) D cap
  have hi := sample.trans (Nat.mul_le_mul_right (r 3 T) (show 2*H+1+2*s≤2*H+2*w by omega))
  have base : A.card≤D.card+(A.card-D.card) := by omega
  calc
    w*T*A.card ≤ w*T*(D.card+(A.card-D.card)) := Nat.mul_le_mul_left _ base
    _ = w*(T*D.card)+T*(w*(A.card-D.card)) := by ring
    _ ≤ w*((2*H+2*w)*r 3 T)+T*(A.card*(parityExterior (2*H) A).card) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ pay)
    _ = _ := by ring

/-- All ordinary extrapolations from a single face that leave its ambient interval. -/
def exterior (H : ℕ) (B : Finset ℕ) : Finset ℤ := ((B×ˢB).image
  (fun p => 2*(p.1:ℤ)-p.2)).filter (fun z => z<0 ∨ (H:ℤ)≤z)

private def faceOffsets (H c v : ℕ) (E : Finset ℤ) : Finset ℕ :=
  E.image (fun e => (if e<0 then (c:ℤ)+v-H-1-e else e-H-c-v).toNat)

/-- The two end ninths can be discarded and the remainder partitioned into
five simultaneous insertion tests. This gives a one-face sufficient condition
for a positive gain at the three-halves threshold. -/
theorem one_face {h t v : ℕ} (ht : 0<t) (hv : v≤1) (B C : Finset ℕ)
    (bf : ThreeAPFree (B : Set ℕ)) (cf : ThreeAPFree (C : Set ℕ))
    (hb : B⊆range (9*h)) (hc : C⊆range (9*h))
    (guard : ∀ x∈B, ∀ y∈B, ∀ z∈C, x+y+1≠2*(z+v)) :
    t*C.card ≤ t*(2*r 3 h+5*(r 3 (27*h+3*t)-2*B.card))+C.card*(exterior (9*h) B).card := by
  classical
  let E := exterior (9*h) B
  let bad (s : ℕ) := C.filter (fun c => s∈faceOffsets (9*h) c v E)
  have total : (∑ s∈range t,(bad s).card)≤C.card*E.card := calc
    _ = ∑ c∈C, ∑ s∈range t, if s∈faceOffsets (9*h) c v E then 1 else 0 := by
      rw [sum_comm]; simp [bad]
    _ ≤ ∑ _c∈C,E.card := by
      apply sum_le_sum
      intro c _
      simp only [sum_boole,Nat.cast_id]
      exact (card_le_card (fun _ h => (mem_filter.mp h).2 :
        (range t).filter (·∈faceOffsets (9*h) c v E) ⊆ faceOffsets (9*h) c v E)).trans card_image_le
    _ = _ := by simp
  obtain ⟨s,st,minimum⟩ := (range t).exists_min_image (fun s => (bad s).card) (nonempty_range_iff.mpr ht.ne')
  have pay : t*(bad s).card≤C.card*E.card := by simpa using (sum_le_sum minimum).trans total
  have sl := mem_range.mp st
  let L := 9*h+s+v
  let K := 18*h+2*s+1
  let G := C\bad s
  let d := r 3 (27*h+3*t)-2*B.card
  have sub : G⊆missing B C L K := by
    intro c hc'
    obtain ⟨mem,clean⟩ := mem_sdiff.mp hc'
    have cl := mem_range.mp (hc mem)
    apply mem_filter.mpr
    refine ⟨mem,?_⟩
    intro x hx y hy
    let e : ℤ := 2*(y:ℤ)-x
    have p : e ∈ (B×ˢB).image (fun z => 2*(z.1:ℤ)-z.2) :=
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
    have excluded (out : e<0 ∨ (9:ℤ)*h≤e)
        (recover : (if e<0 then (c:ℤ)+v-9*h-1-e else e-9*h-c-v).toNat=s) : False := by
      apply clean
      apply mem_filter.mpr
      refine ⟨mem,mem_image.mpr ⟨e,mem_filter.mpr ⟨p,by simpa using out⟩,?_⟩⟩
      simpa using recover
    constructor
    · intro eq
      change x+(9*h+s+v+c)=2*y at eq
      have pos : (9:ℤ)*h≤e := by dsimp [e]; omega
      apply excluded (Or.inr pos)
      rw [ite_eq_right (by omega)]
      dsimp [e]
      omega
    · intro eq
      change 18*h+2*s+1+x+(9*h+s+v+c)=2*(18*h+2*s+1+y) at eq
      have neg : e<0 := by dsimp [e]; omega
      apply excluded (Or.inl neg)
      rw [ite_eq_left neg]
      dsimp [e]
      omega
  have Gsub : G⊆C := sdiff_subset
  have cap : ThreeAPFree (G : Set ℕ) := fun _ hx _ hy _ hz eq => cf (Gsub hx) (Gsub hy) (Gsub hz) eq
  have edge (a : ℕ) : mass G a h ≤ r 3 h := by
    have f : ThreeAPFree ((G∩Ico a (a+h) : Finset ℕ) : Set ℕ) :=
      fun _ hx _ hy _ hz eq => cap (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 eq
    simpa [mass,Erdos142BohrUpper.r_three_eq_roth,addRothNumber_Ico] using
      f.le_addRothNumber (show G∩Ico a (a+h) ⊆ Ico a (a+h) from inter_subset_right)
  have part (a b : ℕ) (safe1 : b≤a+1) (safe2 : a+2*b≤9*h+1)
      (endfit : a+b≤9*h) : mass G a b ≤ d := by
    have z := insert_window hb bf cf (K:=K) (L:=L) (a:=a) (b:=a+b)
      (by dsimp [K]; omega) (by dsimp [L]; omega) (by dsimp [L,K]; omega)
      (by dsimp [L]; omega) (by dsimp [L,K]; omega)
      (fun x hx y hy z hz eq => guard x hx y hy z hz (by dsimp [K,L] at eq; omega))
    have rt := r_mono 3 (show K+9*h≤27*h+3*t by dsimp [K]; omega)
    have sm : mass G a b ≤ (missing B C L K ∩ Ico a (a+b)).card :=
      card_le_card (inter_subset_inter_right sub)
    dsimp [d]
    omega
  have s1 := part h h (by omega) (by omega) (by omega)
  have s2 := part (2*h) (2*h) (by omega) (by omega) (by omega)
  have s3 := part (4*h) h (by omega) (by omega) (by omega)
  have s4 := part (5*h) (2*h) (by omega) (by omega) (by omega)
  have s5 := part (7*h) h (by omega) (by omega) (by omega)
  have join (a b : ℕ) : mass G 0 (a+b)=mass G 0 a+mass G a b := by simpa using mass_add G 0 a b
  have j1 := join h h
  have j2 := join (2*h) (2*h)
  have j3 := join (4*h) h
  have j4 := join (5*h) (2*h)
  have j5 := join (7*h) h
  have j6 := join (8*h) h
  rw [show h+h=2*h by omega] at j1
  rw [show 2*h+2*h=4*h by omega] at j2
  rw [show 4*h+h=5*h by omega] at j3
  rw [show 5*h+2*h=7*h by omega] at j4
  rw [show 7*h+h=8*h by omega] at j5
  rw [show 8*h+h=9*h by omega] at j6
  have full : mass G 0 (9*h)=G.card := by
    simp only [mass,zero_add,Nat.Ico_zero_eq_range,inter_eq_left.mpr (Gsub.trans hc)]
  have cost : G.card≤2*r 3 h+5*d := by
    have := edge 0
    have := edge (8*h)
    omega
  have partition := card_sdiff_add_card_eq_card (filter_subset _ C : bad s⊆C)
  change G.card+(bad s).card=C.card at partition
  rw [←partition,Nat.mul_add]
  change t*G.card+t*(bad s).card≤t*(2*r 3 h+5*d)+(G.card+(bad s).card)*E.card
  rw [partition]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ cost) pay

/-- Apply the one-face bound in both orientations directly to a single input cap. -/
theorem parity_gain {h t : ℕ} (ht : 0<t) (A : Finset ℕ) (free : APFree 3 A) :
    let B := Erdos142FourFaces.face A (9*h) 0 2
    let C := Erdos142FourFaces.face A (9*h) 1 2
    t*C.card ≤ t*(2*r 3 h+5*(r 3 (27*h+3*t)-2*B.card))+C.card*(exterior (9*h) B).card ∧
    t*B.card ≤ t*(2*r 3 h+5*(r 3 (27*h+3*t)-2*C.card))+B.card*(exterior (9*h) C).card := by
  let B := Erdos142FourFaces.face A (9*h) 0 2
  let C := Erdos142FourFaces.face A (9*h) 1 2
  have bf := (Erdos142BohrUpper.apFree_three_iff B).mp
    (Erdos142FourFaces.face_free free (9*h) 0 2 (by decide))
  have cf := (Erdos142BohrUpper.apFree_three_iff C).mp
    (Erdos142FourFaces.face_free free (9*h) 1 2 (by decide))
  have memB {x : ℕ} (hx : x∈B) : 2*x∈A := by simpa using (mem_filter.mp hx).2
  have memC {x : ℕ} (hx : x∈C) : 1+2*x∈A := (mem_filter.mp hx).2
  have af := (Erdos142BohrUpper.apFree_three_iff A).mp free
  constructor
  · apply one_face (v:=1) ht (by decide) B C bf cf (filter_subset _ _) (filter_subset _ _)
    intro x hx y hy z hz eq
    have := af (memB hx) (memC hz) (memB hy) (by omega)
    omega
  · apply one_face (v:=0) ht (by decide) C B cf bf (filter_subset _ _) (filter_subset _ _)
    intro x hx y hy z hz eq
    have := af (memC hx) (memB hz) (memC hy) (by omega)
    omega

private theorem combine_faces {t a b c e h R : ℕ} (card : a≤b+c)
    (small : 8*h≤R) (twob : 2*b≤R) (twoc : 2*c≤R)
    (gain : t*c≤t*(2*h+5*(R-2*b))+c*e) :
    40*(t*a)≤39*(t*R)+4*(c*e) := by
  have p := Nat.mul_le_mul_left t card
  have s := Nat.mul_le_mul_left t small
  have v := Nat.mul_le_mul_left t twoc
  have sub : t*(R-2*b)+2*(t*b)=t*R := by
    calc
      _ = t*((R-2*b)+2*b) := by ring
      _ = _ := by rw [Nat.sub_add_cancel twob]
  ring_nf at gain p s v sub ⊢
  omega

/-- With either parity-face exterior sublinear in the input width, this
finite bound yields growth by a factor of at least 40/39 for a
three-halves dilation, independently of the preceding doubling ratio. -/
theorem unrestricted_gain {h t : ℕ} (ht : 0<t) (A : Finset ℕ) (fit : A⊆range (18*h))
    (free : APFree 3 A) :
    let B := Erdos142FourFaces.face A (9*h) 0 2
    let C := Erdos142FourFaces.face A (9*h) 1 2
    let common := 39*(t*r 3 (27*h+3*t))
    40*(t*A.card) ≤ common+4*(C.card*(exterior (9*h) B).card) ∧
    40*(t*A.card) ≤ common+4*(B.card*(exterior (9*h) C).card) := by
  let B := Erdos142FourFaces.face A (9*h) 0 2
  let C := Erdos142FourFaces.face A (9*h) 1 2
  have card : A.card≤B.card+C.card := by
    have cover : A⊆B.image (2*·) ∪ C.image (fun z => 1+2*z) := by
      intro z hz
      have zfit := mem_range.mp (fit hz)
      by_cases parity : z%2=0
      · apply mem_union_left _
        apply mem_image.mpr
        refine ⟨z/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
        rwa [show 0+2*(z/2)=z by omega]
      · apply mem_union_right _
        apply mem_image.mpr
        refine ⟨z/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
        rwa [show 1+2*(z/2)=z by omega]
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have cap (i : ℕ) : 2*(Erdos142FourFaces.face A (9*h) i 2).card≤r 3 (27*h+3*t) := by
    have f := le_r (N:=9*h) (filter_subset _ _) (Erdos142FourFaces.face_free free (9*h) i 2 (by decide))
    change (Erdos142FourFaces.face A (9*h) i 2).card≤r 3 (9*h) at f
    have tern := r_ternary 3 (by decide) (9*h)
    have inc := r_mono 3 (show 3*(9*h)≤27*h+3*t by omega)
    omega
  have t1 := r_ternary 3 (by decide) h
  have t2 := r_ternary 3 (by decide) (3*h)
  have t3 := r_ternary 3 (by decide) (9*h)
  norm_num [← Nat.mul_assoc] at t2 t3
  have inc := r_mono 3 (show 27*h≤27*h+3*t by omega)
  have cheap : 8*r 3 h≤r 3 (27*h+3*t) := by omega
  obtain ⟨evenGain,oddGain⟩ := parity_gain (h:=h) ht A free
  exact ⟨combine_faces card cheap (cap 0) (cap 1) evenGain,
    combine_faces (by simpa [Nat.add_comm] using card) cheap (cap 1) (cap 0) oddGain⟩

private theorem face_obstruction {u b c e : ℕ}
    (test : u*c ≤ u*(2*r 3 (27*u)+5*(r 3 (729*u+3*u)-2*b))+c*e) :
    16*(u*c) ≤ u*(13*r 3 (243*u)+80*(r 3 (729*u)-2*b))+16*(c*e) := by
  have tree (v : ℕ) : 2*r 3 v ≤ r 3 (3*v) := r_ternary 3 (by decide) v
  have s1 := tree (3*u)
  have s2 := tree (9*u)
  have s3 := tree (27*u)
  have s4 := tree (81*u)
  have endcap : 32*r 3 (27*u)+80*r 3 (3*u) ≤ 13*r 3 (243*u) := by
    norm_num [← Nat.mul_assoc] at s1 s2 s3 s4
    omega
  have small := r_add_le 3 (729*u) (3*u) (by decide)
  have cost : 16*(2*r 3 (27*u)+5*(r 3 (729*u+3*u)-2*b)) ≤
      13*r 3 (243*u)+80*(r 3 (729*u)-2*b) := by omega
  calc
    16*(u*c) ≤ 16*(u*(2*r 3 (27*u)+5*(r 3 (729*u+3*u)-2*b))+c*e) :=
      Nat.mul_le_mul_left _ test
    _ = u*(16*(2*r 3 (27*u)+5*(r 3 (729*u+3*u)-2*b)))+16*(c*e) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left u cost) _

/-- Each face of a near-maximizer at a three-halves plateau must have at least
an asymptotic fraction 1/1296 of the interval width in exterior sites. -/
theorem plateau_exteriors {u : ℕ} (hu : 0<u) (A : Finset ℕ) (free : APFree 3 A) :
    let H := 243*u
    let B := Erdos142FourFaces.face A H 0 2
    let C := Erdos142FourFaces.face A H 1 2
    16*(u*C.card) ≤ u*(13*r 3 H+80*(r 3 (729*u)-2*B.card))+16*(C.card*(exterior H B).card) ∧
    16*(u*B.card) ≤ u*(13*r 3 H+80*(r 3 (729*u)-2*C.card))+16*(B.card*(exterior H C).card) := by
  obtain ⟨oddTest,evenTest⟩ := parity_gain (h:=27*u) hu A free
  norm_num [← Nat.mul_assoc] at oddTest evenTest
  exact ⟨face_obstruction oddTest,face_obstruction evenTest⟩

end Erdos142ParityExterior
