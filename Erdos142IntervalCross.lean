import Erdos142CrossSheets
import Erdos142IntervalSumset
import Erdos142DilationBounds
import Erdos142ThreeBandGrowth
import Erdos142PrimeDilation

/-! # Directed extrapolates of two interval caps

The two sets may be unrelated. Averaging positive and negative translations
charges the points removed when making their sheets compatible to the two
directed extrapolates, with no self-sumset term. -/

namespace Erdos142IntervalCross
open Finset Erdos142General Erdos142CrossSheets Erdos142IntervalSumset
open scoped Classical Pointwise

private theorem crop {k N h : ℕ} (hk : 3≤k) (X Y : Finset ℤ)
    (fx : ∀x∈X,0≤x ∧ x<N) (fy : ∀y∈Y,0≤y ∧ y<N)
    (cx : Free k X) (cy : Free k Y) :
    (X.card+Y.card ≤ r k N+r k h+cost X Y h) ∧
    2*(X.card+Y.card) ≤ 2*r k N+(X.filter (fun x => x<(h:ℤ))).card+
      (Y.filter (fun y => (N:ℤ)≤y+(h:ℤ))).card+2*cost X Y h := by
  classical
  obtain ⟨E,eSub,F,fSub,dis,path,num⟩ := Erdos142CrossSheets.sheets X Y (h:ℤ)
  let T := F.image (·+(h:ℤ))
  let C := E∪T
  have card : C.card=E.card+F.card := by
    rw [show C=E∪F.image (·+(h:ℤ)) from rfl,card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective _)]
  have good : Free k C := by
    intro a d sites
    obtain e|f := path k hk (fun j => a+((j*d:ℕ):ℤ)) sites (by intro j _; push_cast; ring)
    · exact cx a d (fun j hj => eSub (e j hj))
    · apply cy (a-h) d
      intro j hj
      obtain ⟨v,hv,eq⟩ := mem_image.mp (f j hj)
      apply fSub
      convert hv using 1
      omega
  have bounds (z : ℤ) (hz : z∈C) : 0≤z ∧ z<(N:ℤ)+h := by
    obtain he|hf := mem_union.mp hz
    · have := fx z (eSub he); omega
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      have := fy v (fSub hv); omega
  have above : C.filter (fun z => ¬(0≤z ∧ z<0+(N:ℤ))) ⊆
      (Y.filter (fun y => (N:ℤ)≤y+(h:ℤ))).image (·+(h:ℤ)) := by
    intro z hz
    obtain ⟨hz,cut⟩ := mem_filter.mp hz
    have full := bounds z hz
    obtain he|hf := mem_union.mp hz
    · have := fx z (eSub he); omega
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨fSub hv,by omega⟩,rfl⟩
  have below : C.filter (fun z => ¬((h:ℤ)≤z ∧ z<(h:ℤ)+(N:ℤ))) ⊆ X.filter (fun x => x<(h:ℤ)) := by
    intro z hz
    obtain ⟨hz,cut⟩ := mem_filter.mp hz
    have full := bounds z hz
    obtain he|hf := mem_union.mp hz
    · exact mem_filter.mpr ⟨eSub he,by omega⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      have := fy v (fSub hv); omega
  have l := window (N:=N) C good 0
  have r := window (N:=N) C good h
  have c₁ := card_filter_add_card_filter_not (s:=C) (fun z => 0≤z ∧ z<0+(N:ℤ))
  have c₂ := card_filter_add_card_filter_not (s:=C) (fun z => (h:ℤ)≤z ∧ z<(h:ℤ)+(N:ℤ))
  have o₁ := card_le_card above
  have o₂ := card_le_card below
  rw [card_image_of_injective _ (add_left_injective _)] at o₁
  have edge : (X.filter (fun x => x<(h:ℤ))).card≤Erdos142General.r k h := by
    apply le_trans _ (window (N:=h) X cx 0)
    apply card_le_card
    intro x hx
    obtain ⟨xX,cut⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xX,(fx x xX).1,by simpa using cut⟩
  omega

private theorem row (U V : Finset ℤ) {H : ℕ} (x : ℤ) :
    (∑h∈Icc 1 H, ((mark U (x+h)+mark V (x-((h:ℤ)+h)))+
      (mark V (x+((h:ℤ)+h))+mark U (x-h))))≤U.card+V.card := by
  have pos (s : ℕ) (hs : s∈Icc 1 H) : 0<s := (mem_Icc.mp hs).1
  have a := signed_mark_sum U x (Icc 1 H) pos 1 (by decide)
  have b := signed_mark_sum V x (Icc 1 H) pos 2 (by decide)
  simp only [one_mul,two_mul,sum_add_distrib] at a b
  simp only [mark,sum_add_distrib]
  omega

private theorem total (X Y : Finset ℤ) (H : ℕ) :
    (∑h∈Icc 1 H,(cost X Y h+cost Y X h))≤
      (X.card+Y.card)*((ext X Y).card+(ext Y X).card) := by
  let U := ext X Y
  let V := ext Y X
  let f (U V : Finset ℤ) (x : ℤ) (h : ℕ) := mark U (x+h)+mark V (x-((h:ℤ)+h))
  let g (U V : Finset ℤ) (x : ℤ) (h : ℕ) := mark V (x+((h:ℤ)+h))+mark U (x-h)
  have r (Z U V : Finset ℤ) : (∑h∈Icc 1 H,∑z∈Z,(f U V z h+g U V z h))≤Z.card*(U.card+V.card) := by
    rw [sum_comm]
    simpa using (sum_le_sum (s:=Z) (fun z _ => row (H:=H) U V z))
  have a := r X U V
  have b := r Y V U
  calc
    _ = (∑h∈Icc 1 H, ∑x∈X,(f U V x h+g U V x h))+
      ∑h∈Icc 1 H, ∑y∈Y,(f V U y h+g V U y h) := by
      simp only [cost,U,V,f,g,sum_add_distrib]; omega
    _ ≤ X.card*(U.card+V.card)+Y.card*(V.card+U.card) := Nat.add_le_add a b
    _ = _ := by dsimp [U,V]; ring

/-- Each crop loses at most the extremal number on H sites when testing H
small shifts. The estimate is positive as soon as the combined mass beats
r(k,N)+r(k,H). -/
theorem short {k N H : ℕ} (hk : 3≤k) (X Y : Finset ℤ)
    (fx : ∀x∈X,0≤x ∧ x<N) (fy : ∀y∈Y,0≤y ∧ y<N)
    (cx : Free k X) (cy : Free k Y) :
    2*H*(X.card+Y.card)≤2*H*(r k N+r k H)+(X.card+Y.card)*((ext X Y).card+(ext Y X).card) := by
  have per (s : ℕ) (hs : s∈Icc 1 H) :
      2*(X.card+Y.card)≤2*(r k N+r k H)+(cost X Y s+cost Y X s) := by
    have a := (crop (h:=s) hk X Y fx fy cx cy).1
    have b := (crop (h:=s) hk Y X fy fx cy cx).1
    have c := r_mono k (mem_Icc.mp hs).2
    omega
  have s := sum_le_sum (s:=Icc 1 H) per
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc] at s
  have t := total X Y H
  rw [sum_add_distrib] at t
  simp only [show H+1-1=H by omega] at s
  nlinarith only [s,t]

/-- Both endpoint crops give a stronger absolute constant when testing all N shifts. -/
theorem full {k N : ℕ} (hk : 3≤k) (X Y : Finset ℤ)
    (fx : ∀x∈X,0≤x ∧ x<N) (fy : ∀y∈Y,0≤y ∧ y<N)
    (cx : Free k X) (cy : Free k Y) :
    4*N*(X.card+Y.card) ≤ 4*N*r k N+(N+1)*(X.card+Y.card)+
      2*(X.card+Y.card)*((ext X Y).card+(ext Y X).card) := by
  let E (S : Finset ℤ) (s : ℕ) := (S.filter (fun x => x<(s:ℤ))).card
  let F (S : Finset ℤ) (s : ℕ) := (S.filter (fun x => (N:ℤ)≤x+(s:ℤ))).card
  have per (s : ℕ) : 4*(X.card+Y.card) ≤ 4*r k N+
      (E X s+F X s)+(E Y s+F Y s)+2*(cost X Y s+cost Y X s) := by
    have a := (crop (h:=s) hk X Y fx fy cx cy).2
    have b := (crop (h:=s) hk Y X fy fx cy cx).2
    dsimp only [E,F]; omega
  have a : (∑s∈Icc 1 N,(E X s+F X s))=(N+1)*X.card := edge_sum X fx
  have b : (∑s∈Icc 1 N,(E Y s+F Y s))=(N+1)*Y.card := edge_sum Y fy
  have t := total X Y N
  have all := sum_le_sum (s:=Icc 1 N) (fun s _ => per s)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,←mul_sum,
    show N+1-1=N by omega] at all a b t
  nlinarith only [all,a,b,t]

/-- The two physical extrapolates arising from these local values lie at least
H sites outside the ambient interval of length 2N. -/
def inside (N H : ℕ) (U : Finset ℤ) := U∩Ico (H:ℤ) ((N:ℤ)-H)

private theorem localized_total {N H : ℕ} (X Y : Finset ℤ)
    (fx : ∀x∈X,3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H) (fy : ∀y∈Y,3*(H:ℤ)≤y ∧ y<(N:ℤ)-3*H) :
    (∑h∈Icc 1 H,(cost X Y h+cost Y X h))≤
      (X.card+Y.card)*((inside N H (ext X Y)).card+(inside N H (ext Y X)).card) := by
  let U := ext X Y
  let V := ext Y X
  let f (A B : Finset ℤ) (x : ℤ) (h : ℕ) := mark A (x+h)+mark B (x-((h:ℤ)+h))
  let g (A B : Finset ℤ) (x : ℤ) (h : ℕ) := mark B (x+((h:ℤ)+h))+mark A (x-h)
  have r (Z A B : Finset ℤ) (safe : ∀x∈Z,3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H) :
      (∑h∈Icc 1 H,∑x∈Z,(f A B x h+g A B x h))≤Z.card*((inside N H A).card+(inside N H B).card) := by
    rw [sum_comm]
    have z (x : ℤ) (hx : x∈Z) : (∑ h∈Icc 1 H, (f A B x h+g A B x h))≤_ :=
      calc
        _ = ∑ h∈Icc 1 H, (f (inside N H A) (inside N H B) x h +g (inside N H A) (inside N H B) x h) := by
          apply sum_congr rfl
          intro h hh
          have e := safe x hx
          have b := (mem_Icc.mp hh).2
          have lift (U : Finset ℤ) (w : ℤ) (hw : (H:ℤ)≤w ∧ w<(N:ℤ)-H) : mark (inside N H U) w=mark U w := by
            simp [inside,mark,hw]
          dsimp [f,g]
          rw [lift _ _ (by omega),lift _ _ (by omega),lift _ _ (by omega),lift _ _ (by omega)]
        _ ≤ (inside N H A).card+(inside N H B).card := row _ _ x
    simpa using sum_le_sum (s:=Z) z
  have a := r X U V fx
  have b := r Y V U fy
  calc
    _ = (∑h∈Icc 1 H, ∑x∈X,(f U V x h+g U V x h))+
      ∑h∈Icc 1 H, ∑y∈Y,(f V U y h+g V U y h) := by
      simp only [cost,U,V,f,g,sum_add_distrib]; omega
    _ ≤ X.card*((inside N H U).card+(inside N H V).card)+
        Y.card*((inside N H V).card+(inside N H U).card) := Nat.add_le_add a b
    _ = _ := by dsimp [U,V]; ring

private theorem trim_card {N H k : ℕ} (S : Finset ℤ) (fit : ∀x∈S,0≤x ∧ x<N) (free : Free k S) :
    S.card ≤ (S.filter (fun x => 3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H)).card+2*r k (3*H) := by
  classical
  have outer : (S.filter (fun x => ¬(3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H))) ⊆
      (S.filter (fun x => 0≤x ∧ x<0+((3*H:ℕ):ℤ)))∪
        (S.filter (fun x => (N:ℤ)-3*H≤x ∧ x<((N:ℤ)-3*H)+((3*H:ℕ):ℤ))) := by
    intro x hx
    obtain ⟨hs,cut⟩ := mem_filter.mp hx
    have := fit x hs
    by_cases l : x<3*(H:ℤ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,by push_cast; omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,by push_cast; omega⟩)
  have e := (card_le_card outer).trans (card_union_le _ _)
  have a := window (N:=3*H) S free 0
  have b := window (N:=3*H) S free ((N:ℤ)-3*H)
  have c := card_filter_add_card_filter_not (s:=S) (fun x => 3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H)
  omega

private theorem ext_mono {X X' Y Y' : Finset ℤ} (hx : X⊆X') (hy : Y⊆Y') :
    ext X Y⊆ext X' Y' := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
  exact mem_sub.mpr ⟨_,mem_image.mpr ⟨x,hx hx',rfl⟩,_,hy hb,rfl⟩

/-- Only genuinely exterior values occur in this version of the short-shift
estimate. Boundary erasures cost at most four caps of width 3H. -/
theorem exterior {k N H : ℕ} (hk : 3≤k) (X Y : Finset ℤ)
    (fx : ∀x∈X,0≤x ∧ x<N) (fy : ∀y∈Y,0≤y ∧ y<N) (cx : Free k X) (cy : Free k Y) :
    2*H*(X.card+Y.card) ≤ 2*H*(r k N+r k H+4*r k (3*H))+
      (X.card+Y.card)*((inside N H (ext X Y)).card+(inside N H (ext Y X)).card) := by
  classical
  let cut (S : Finset ℤ) := S.filter (fun x => 3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H)
  have sub (S : Finset ℤ) : cut S⊆S := filter_subset _ _
  have trim (S : Finset ℤ) (x : ℤ) (hx : x∈cut S) : 3*(H:ℤ)≤x ∧ x<(N:ℤ)-3*H := (mem_filter.mp hx).2
  have r1 := trim_card (H:=H) X fx cx
  have r2 := trim_card (H:=H) Y fy cy
  change X.card ≤ (cut X).card+_ at r1
  change Y.card ≤ (cut Y).card+_ at r2
  have clean (S : Finset ℤ) (g : Free k S) : Free k (cut S) :=
    fun a d hit => g a d (fun j hj => sub S (hit j hj))
  have per (s : ℕ) (hs : s∈Icc 1 H) :
      2*((cut X).card+(cut Y).card)≤2*(r k N+r k H)+(cost (cut X) (cut Y) s+cost (cut Y) (cut X) s) := by
    have a := (crop (h:=s) hk (cut X) (cut Y) (fun x hx => fx x (sub X hx))
      (fun y hy => fy y (sub Y hy)) (clean X cx) (clean Y cy)).1
    have b := (crop (h:=s) hk (cut Y) (cut X) (fun y hy => fy y (sub Y hy))
      (fun x hx => fx x (sub X hx)) (clean Y cy) (clean X cx)).1
    have := r_mono k (mem_Icc.mp hs).2
    omega
  have all := sum_le_sum (s:=Icc 1 H) per
  have t := localized_total (cut X) (cut Y) (trim X) (trim Y)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,
    show H+1-1=H by omega] at all t
  have mono (S T : Finset ℤ) : (inside N H (ext (cut S) (cut T))).card ≤ (inside N H (ext S T)).card :=
    card_le_card (inter_subset_inter (ext_mono (sub S) (sub T)) subset_rfl)
  have size := Nat.add_le_add (card_le_card (sub X)) (card_le_card (sub Y))
  have costs := Nat.mul_le_mul size (Nat.add_le_add (mono X Y) (mono Y X))
  have w := Nat.mul_le_mul_left (2*H) (Nat.add_le_add r1 r2)
  nlinarith only [all,t,costs,w]

/-- The interval beginning at u, expressed in integer coordinates beginning at zero. -/
noncomputable def block (A : Finset ℕ) (u N : ℕ) : Finset ℤ :=
  (A∩Ico u (u+N)).image (fun n : ℕ => (n:ℤ)-u)

theorem bmass (A : Finset ℕ) (u N : ℕ) : (block A u N).card=Erdos142DensityCells.mass A u N := by
  unfold block Erdos142DensityCells.mass
  apply card_image_of_injective
  intro a b he
  change (a:ℤ)-u=(b:ℤ)-u at he
  omega

theorem bfit (A : Finset ℕ) (u N : ℕ) (x : ℤ) (hx : x∈block A u N) : 0≤x ∧ x<N := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_inter.mp ha).2
  omega

theorem bfree {k : ℕ} (hk : 0<k) (A : Finset ℕ) (free : APFree k A) (u N : ℕ) :
    Free k (block A u N) := by
  intro a h sites
  have ax : a∈block A u N := by simpa using sites 0 hk
  obtain ⟨v,hv,e⟩ := mem_image.mp ax
  apply free v h
  intro j hj
  obtain ⟨w,hw,eq⟩ := mem_image.mp (sites j hj)
  have same : v+j*h=w := by omega
  exact same ▸ (mem_inter.mp hw).1

private theorem mass_halves {N : ℕ} (A : Finset ℕ) (fit : A⊆range (2*N)) :
    (block A 0 N).card+(block A N N).card=A.card := by
  rw [bmass,bmass]
  have h := Erdos142DensityCells.mass_add A 0 N N
  rw [zero_add] at h
  rw [←h,Erdos142DensityCells.mass,zero_add,Nat.Ico_zero_eq_range,←two_mul,inter_eq_left.mpr fit]

/-- Physical exterior values from the two directed cross extrapolates. -/
noncomputable def outside (A : Finset ℕ) (N H : ℕ) : Finset ℤ :=
  ((inside N H (ext (block A 0 N) (block A N N))).image (fun x => x-(N:ℤ))) ∪
  ((inside N H (ext (block A N N) (block A 0 N))).image (fun x => x+2*(N:ℤ)))

private theorem outside_card (A : Finset ℕ) (N H : ℕ) :
    (outside A N H).card=(inside N H (ext (block A 0 N) (block A N N))).card+
      (inside N H (ext (block A N N) (block A 0 N))).card := by
  unfold outside
  rw [card_union_of_disjoint,card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e),
    card_image_of_injective _ (add_left_injective _)]
  apply disjoint_left.mpr
  intro v hl hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨y,hy,eq⟩ := mem_image.mp hr
  have a := (mem_Ico.mp (mem_inter.mp hx).2).2
  have b := (mem_Ico.mp (mem_inter.mp hy).2).1
  omega

/-- Every reported value is an actual extrapolate from opposite halves, and
lies beyond the indicated exterior margin. -/
theorem outside_spec {N H : ℕ} {A : Finset ℕ} {e : ℤ} (he : e∈outside A N H) :
    ∃x∈A, ∃y∈A, x<N ∧ N≤y ∧
      ((e=2*(x:ℤ)-y ∧ e< -(H:ℤ)) ∨ (e=2*(y:ℤ)-x ∧ 2*(N:ℤ)+H≤e)) := by
  rcases mem_union.mp he with h|h
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨e',bnd⟩ := mem_inter.mp hc
    obtain ⟨v,hv,z,hz,rfl⟩ := mem_sub.mp e'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have xb := mem_Ico.mp (mem_inter.mp hx).2
    have yb := mem_Ico.mp (mem_inter.mp hy).2
    have far := (mem_Ico.mp bnd).2
    refine ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,by omega,yb.1,Or.inl ⟨?_,by omega⟩⟩
    push_cast; ring
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨e',bnd⟩ := mem_inter.mp hc
    obtain ⟨v,hv,z,hz,rfl⟩ := mem_sub.mp e'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have xb := mem_Ico.mp (mem_inter.mp hx).2
    have yb := mem_Ico.mp (mem_inter.mp hy).2
    have far := (mem_Ico.mp bnd).1
    refine ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,by omega,yb.1,Or.inr ⟨?_,by omega⟩⟩
    push_cast; ring

/-- A deficit of at most one sixty-fourth of the extremal number at the
half-length still leaves linearly many exterior cross extrapolates. -/
theorem near_halves {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (2*N))
    (free : APFree k A) (near : 64*r k (2*N)≤64*A.card+r k N) :
    N/729 ≤ 25*(outside A N (N/729)).card := by
  let H := N/729
  let X := block A 0 N
  let Y := block A N N
  have cap := exterior (H:=H) hk X Y (bfit A 0 N) (bfit A N N) (bfree (by omega) A free 0 N)
    (bfree (by omega) A free N N)
  change 2*H*((block A 0 N).card+(block A N N).card) ≤
    2*H*(r k N+r k H+4*r k (3*H))+
    ((block A 0 N).card+(block A N N).card)*_ at cap
  rw [mass_halves A fit,←outside_card A N H] at cap
  have tern (v : ℕ) : 2*r k v≤r k (3*v) :=
    Erdos142PrimeDilation.prime_dilation (p:=3) (by decide) hk v
  have pow3 (v j : ℕ) : 2^j*r k v≤r k (3^j*v) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = 2*(2^j*r k v) := by rw [pow_succ]; ring
        _ ≤ 2*r k (3^j*v) := Nat.mul_le_mul_left _ ih
        _ ≤ r k (3*(3^j*v)) := tern _
        _ = _ := by rw [pow_succ]; ring_nf
  have wbound : 729*H≤N := by dsimp [H]; omega
  have sm := (pow3 H 6).trans (r_mono k (by norm_num; exact wbound : 3^6*H≤N))
  have sm' := (pow3 (3*H) 5).trans (r_mono k (by norm_num; omega : 3^5*(3*H)≤N))
  norm_num at sm sm'
  have old := Erdos142ThreeBandGrowth.all_lengths hk N
  have bound : A.card+50*(r k N+r k H+4*r k (3*H))≤50*A.card := by omega
  have extra := Nat.mul_le_mul_left H bound
  by_cases pos : 0<A.card
  · apply Nat.le_of_mul_le_mul_left (c:=A.card) _ pos
    change A.card*H≤A.card*(25*(outside A N H).card)
    nlinarith only [extra,Nat.mul_le_mul_left 25 cap]
  · by_cases n : N=0
    · simp [n]
    · have one : ({0}:Finset ℕ)⊆range N := by simpa using (show 0<N by omega)
      have single : APFree k ({0}:Finset ℕ) := by
        intro a d sites
        have q := sites 1 (by omega)
        simp at q
        omega
      have e := le_r one single
      rw [card_singleton] at e
      exact (pos (by omega)).elim

/-- An exact maximizer on 2N sites has linearly many distinct exterior
cross extrapolates for every k≥3, separated from the interval by floor(N/729). -/
theorem maximizing_halves {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range (2*N))
    (free : APFree k A) (maximal : A.card=r k (2*N)) :
    N/729 ≤ 25*(outside A N (N/729)).card :=
  near_halves hk A fit free (by rw [maximal]; omega)

/-- The physical separation of the generating pair is at least half the
interval's half-length plus half the exterior margin. -/
theorem separated {N H : ℕ} {A : Finset ℕ} (fit : A⊆range (2*N))
    {e : ℤ} (he : e∈outside A N H) :
    ∃x∈A, ∃y∈A, x<N ∧ N≤y ∧ N+H≤2*(y-x) ∧
      (e=2*(x:ℤ)-y ∨ e=2*(y:ℤ)-x) := by
  obtain ⟨x,hx,y,hy,low,high,east|west⟩ := outside_spec he
  · exact ⟨x,hx,y,hy,low,high,by omega,Or.inl east.1⟩
  · have top := mem_range.mp (fit hy)
    exact ⟨x,hx,y,hy,low,high,by omega,Or.inr west.1⟩

/-- At lengths k≥4 the full, unlocalized directed extrapolates from
the actual halves have combined size at least (N−3)/6. -/
theorem four_halves {k N : ℕ} (hk : 4≤k) (A : Finset ℕ) (fit : A⊆range (2*N))
    (free : APFree k A) (maximal : A.card=r k (2*N)) :
    N-3 ≤ 6*((ext (block A 0 N) (block A N N)).card+
      (ext (block A N N) (block A 0 N)).card) := by
  have h := full (by omega : 3≤k) (block A 0 N) (block A N N) (bfit A 0 N)
    (bfit A N N) (bfree (by omega) A free 0 N) (bfree (by omega) A free N N)
  rw [mass_halves A fit] at h
  have gain := doubling_three_halves_exact hk N
  rw [←maximal] at gain
  have big := Nat.mul_le_mul_left (4*N) gain
  by_cases pos : 0<A.card
  · by_cases small : N≤3
    · omega
    · apply Nat.le_of_mul_le_mul_left (c:=A.card) _ pos
      have eq : N-3+3=N := by omega
      nlinarith only [big,Nat.mul_le_mul_left 3 h,congrArg (fun n : ℕ => n*A.card) eq]
  · by_cases small : N=0
    · simp [small]
    · have sing : ({0}:Finset ℕ)⊆range (2*N) := by simpa using (show 0<2*N by omega)
      have sf : APFree k ({0}:Finset ℕ) := by
        intro a d sites
        have z := sites 1 (by omega)
        simp at z
        omega
      have e := le_r sing sf
      rw [←maximal,card_singleton] at e
      omega

end Erdos142IntervalCross
