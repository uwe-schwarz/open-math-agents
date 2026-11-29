import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Counting occupied residue classes in an affine chart that can permute
the three positions in an arithmetic progression. -/
namespace Erdos142LaneRigidity
open Finset
open scoped Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def reflect (r x : G) := r+r-x

omit [Fintype G] [DecidableEq G] in
private theorem reflect_inj (r : G) : Function.Injective (reflect r) :=
  fun _ _ e => sub_right_inj.mp e

/-- Coefficient identities for the three possible choices of source midpoint.
The functions are the slope and intercept on each occupied residue class. -/
def Roles (a b : G→ℝ) (x y z : G) : Prop :=
  (a x=a y ∧ a z=a y ∧ b x+b z=2*b y) ∨
  (a y=4*a x ∧ a z= -(2*a x)) ∨ (a y=4*a z ∧ a x= -(2*a z))

private theorem line_cover {ι : Type*} (C : Finset ι) (a b : ι→ℝ) (I : Set ℝ)
    (hi : I.Infinite) (cover : ∀t∈I, ∃i∈C,a i*t+b i=0) :
    ∃i∈C,a i=0 ∧ b i=0 := by
  classical
  obtain ⟨t,ht,out⟩ := hi.exists_notMem_finset (C.image (fun i=> -b i/a i))
  obtain ⟨i,ic,e⟩ := cover t ht
  have z : a i=0 := by
    by_contra nz
    have root : -b i/a i=t := (div_eq_iff nz).mpr (by linarith)
    exact out (mem_image.mpr ⟨i,ic,root⟩)
  exact ⟨i,ic,z,by simpa [z] using e⟩

private theorem plane_cover {ι : Type*} (C : Finset ι) (a b c : ι→ℝ) (I J : Set ℝ)
    (hi : I.Infinite) (hj : J.Infinite) (cover : ∀t∈I,∀u∈J,∃i∈C,a i*t+(b i*u+c i)=0) :
    ∃i∈C,a i=0 ∧ b i=0 ∧ c i=0 := by
  let D := C.filter (fun i=>a i=0)
  have slice (u) (hu:u∈J) : ∃i∈D,b i*u+c i=0 := by
    obtain ⟨i,h,e,f⟩ := line_cover C a (fun i=>b i*u+c i) I hi (fun t ht=>cover t ht u hu)
    exact ⟨i,mem_filter.mpr ⟨h,e⟩,f⟩
  obtain ⟨i,h,e,f⟩ := line_cover D b c J hj slice
  exact ⟨i,(mem_filter.mp h).1,(mem_filter.mp h).2,e,f⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- If the three affine images form a progression for every center and step
in a product of infinite sets, one midpoint choice works identically. -/
theorem roles_of_box (a b : G→ℝ) (x y z : G) (I J : Set ℝ) (hi : I.Infinite) (hj : J.Infinite)
    (maps : ∀t∈I,∀u∈J,
      let l := a x*(t-u)+b x
      let m := a y*t+b y
      let r := a z*(t+u)+b z
      l+r=2*m ∨ m+r=2*l ∨ l+m=2*r) : Roles a b x y z := by
  let A : Fin 3→ℝ := ![a x+a z-2*a y,a y+a z-2*a x,a x+a y-2*a z]
  let B : Fin 3→ℝ := ![a z-a x,a z+2*a x,-a x-2*a z]
  let C : Fin 3→ℝ := ![b x+b z-2*b y,b y+b z-2*b x,b x+b y-2*b z]
  have cover (t) (ht:t∈I) (u) (hu:u∈J) :
      ∃i∈(univ : Finset (Fin 3)), A i*t+(B i*u+C i)=0 := by
    rcases maps t ht u hu with e|e|e
    · refine ⟨0,mem_univ _,?_⟩
      change (a x+a z-2*a y)*t+((a z-a x)*u+(b x+b z-2*b y))=0
      linarith only [e]
    · refine ⟨1,mem_univ _,?_⟩
      change (a y+a z-2*a x)*t+((a z+2*a x)*u+(b y+b z-2*b x))=0
      linarith only [e]
    · refine ⟨2,mem_univ _,?_⟩
      change (a x+a y-2*a z)*t+((-a x-2*a z)*u+(b x+b y-2*b z))=0
      linarith only [e]
  obtain ⟨i,_,h₁,h₂,h₃⟩ := plane_cover univ A B C I J hi hj cover
  fin_cases i
  · left
    change a x+a z-2*a y=0 at h₁
    change a z-a x=0 at h₂
    change b x+b z-2*b y=0 at h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · right; left
    change a y+a z-2*a x=0 at h₁
    change a z+2*a x=0 at h₂
    exact ⟨by linarith,by linarith⟩
  · right; right
    change a x+a y-2*a z=0 at h₁
    change -a x-2*a z=0 at h₂
    exact ⟨by linarith,by linarith⟩

def family (S : Finset G) (a b : G→ℝ) (r : G) := S.filter (fun x=>a x=a r ∧ b x=b r)

omit [Fintype G] in
private theorem away {P U V : Finset G} {r : G} (sub : U⊆P)
    (maps : ∀x∈V,reflect r x∈P ∧ reflect r x∉U) : V.card+U.card≤P.card := by
  have inc : V.image (reflect r)⊆P\U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr (maps x hx)
  have count := card_le_card inc
  rw [card_image_of_injective _ (reflect_inj r),card_sdiff_of_subset sub] at count
  have := card_le_card sub
  omega

omit [Fintype G] [DecidableEq G] in
/-- At an extreme occupied lane, every occupied reflected pair has exactly
the slope and intercept of the central lane. -/
theorem extreme (S : Finset G) (a b : G→ℝ) (ne : S.Nonempty)
    (nz : ∀x∈S,a x≠0)
    (roles : ∀y∈S,∀x∈S,reflect y x∈S→Roles a b x y (reflect y x)) :
    ∃r∈S, (∀x∈S,|a r|≤|a x|) ∧ ∀x∈S,reflect r x∈S→x∈family S a b r := by
  obtain ⟨s,hs,minim⟩ := S.exists_min_image (fun x=>|a x|) ne
  let B := S.filter (fun x=>a x=a s)
  obtain ⟨r,hr,top⟩ := B.exists_max_image b ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  obtain ⟨rs,re⟩ := mem_filter.mp hr
  have low (x) (hx:x∈S) : |a r|≤|a x| := re ▸ minim x hx
  refine ⟨r,rs,low,?_⟩
  intro x hx hz
  let z := reflect r x
  have bad (t) (ht:t∈S) (eq:a r=4*a t) : False := by
    have e := congrArg abs eq
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at e
    have pos := abs_pos.mpr (nz t ht)
    linarith [low t ht]
  rcases roles r rs x hx hz with ⟨left,right,mid⟩|⟨eq,_⟩|⟨eq,_⟩
  · have bx := top x (mem_filter.mpr ⟨hx,left.trans re⟩)
    have bz := top z (mem_filter.mpr ⟨hz,right.trans re⟩)
    change b (reflect r x)≤b r at bz
    exact mem_filter.mpr ⟨hx,left,by linarith⟩
  · exact (bad x hx eq).elim
  · exact (bad z hz eq).elim

theorem density (S : Finset G) (a b : G→ℝ) (ne : S.Nonempty)
    (nz : ∀x∈S,a x≠0)
    (roles : ∀y∈S,∀x∈S,reflect y x∈S→Roles a b x y (reflect y x)) :
    ∃r∈S, (∀x∈S,|a r|≤|a x|) ∧ 2*S.card≤Fintype.card G+(family S a b r).card := by
  obtain ⟨r,hr,low,close⟩ := extreme S a b ne nz roles
  refine ⟨r,hr,low,?_⟩
  let C := family S a b r
  have sub : C⊆S := filter_subset _ _
  have bound := away (P:=univ) (U:=S) (V:=S\C) (r:=r) (subset_univ _) (by
    intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    exact ⟨mem_univ _,fun e=>hn (close x h e)⟩)
  rw [card_univ,card_sdiff_of_subset sub] at bound
  have := card_le_card sub
  change 2*S.card≤Fintype.card G+C.card
  omega

/-- If all lanes with the extreme formula occupy just one of two equal
parity classes, at most five eighths of the period is occupied. -/
theorem parity {S P : Finset G} {a b : G→ℝ} {r : G}
    (hr : r∈S) (nz : ∀x∈S,a x≠0)
    (roles : ∀y∈S,∀x∈S,reflect y x∈S→Roles a b x y (reflect y x))
    (close : ∀x∈S,reflect r x∈S→x∈family S a b r)
    (one : family S a b r⊆P) (halfSize : 2*P.card=Fintype.card G)
    (par : ∀y x,reflect y x∈P↔x∈P) : 8*S.card≤5*Fintype.card G := by
  let U := S∩P
  let V := S\P
  let C := family S a b r
  have cs : C⊆S := filter_subset _ _
  have cu : C⊆U := fun x hx=>mem_inter.mpr ⟨cs hx,one hx⟩
  have up : U⊆P := inter_subset_right
  have split : V.card+U.card=S.card := card_sdiff_add_card_inter S P
  have vSub : V⊆univ\P := fun x hx=>mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have vBound := away (r:=r) vSub (V:=V) (by
    intro x hx
    obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
    exact ⟨mem_sdiff.mpr ⟨mem_univ _,fun e=>xp ((par r x).mp e)⟩,
      fun e=>xp (one (close x xs (mem_sdiff.mp e).1))⟩)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at vBound
  have uBound := away (r:=r) up (V:=U\C) (by
    intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    obtain ⟨xs,xp⟩ := mem_inter.mp h
    exact ⟨(par r x).mpr xp,fun e=>hn (close x xs (mem_inter.mp e).1)⟩)
  rw [card_sdiff_of_subset cu] at uBound
  have := card_le_card cu
  by_cases no : V=∅
  · rw [no,card_empty,zero_add] at split
    have := card_le_card up
    omega
  · obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr no
    obtain ⟨ys,yp⟩ := mem_sdiff.mp hy
    have cb := away (r:=y) one (V:=C) (by
      intro x hx
      refine ⟨(par y x).mpr (one hx),?_⟩
      intro hz
      obtain ⟨xs,ax,bx⟩ := mem_filter.mp hx
      obtain ⟨zs,az,bz⟩ := mem_filter.mp hz
      have aro := nz r hr
      rcases roles y ys x xs zs with ⟨sl,_,mid⟩|⟨_,eq⟩|⟨_,eq⟩
      · have eq : a y=a r := sl.symm.trans ax
        exact yp (one (mem_filter.mpr ⟨ys,eq,by linarith⟩))
      · exact aro (by linarith)
      · exact aro (by linarith))
    change C.card+C.card≤P.card at cb
    omega

/-- A neighboring incompatible point gives a bound on the two occupied
lengths in each midpoint lane and its corresponding endpoint lane. -/
theorem run_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι→ι) (m : ι→ℝ) (H : ℝ)
    (fibers : ∀s, (univ.filter (fun r=>D r=s)).card≤2)
    (lanes : ∀r,2*m r+m (D r)≤2*H) : 3*(∑r,m r)≤2*Fintype.card ι*H := by
  let d (i : ι) := 3*m i-2*H
  let excess (i : ι) := max (d i) 0
  let slack (i : ι) := max (-d i) 0
  have site (i) : 2*excess i≤slack (D i) := by
    dsimp only [excess,slack,d]
    by_cases pos : 0≤3*m i-2*H
    · rw [max_eq_left pos]
      exact (by linarith [lanes i] : 2*(3*m i-2*H)≤ -(3*m (D i)-2*H)).trans (le_max_left ..)
    · rw [max_eq_right (le_of_not_ge pos),mul_zero]
      exact le_max_right .. 
  have group : (∑i,slack (D i))≤2*∑i,slack i := by
    rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=D) (fun _ _=>mem_univ _) (fun i=>slack (D i)),mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑_j∈univ.filter (fun r=>D r=i),slack i := by
        apply sum_congr rfl; intro j hj; rw [(mem_filter.mp hj).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (le_max_right ..)
        exact_mod_cast fibers i
  have point := sum_le_sum (s:=univ) (fun i _ => site i)
  rw [←mul_sum] at point
  have split (i) : d i=excess i-slack i := by
    dsimp only [excess,slack]; rcases le_total 0 (d i) with ge|le
    · rw [max_eq_left ge,max_eq_right (by linarith)]; ring
    · rw [max_eq_right le,max_eq_left (by linarith)]; ring
  have iden : (∑i,d i)=(∑i,excess i)-(∑i,slack i) := by
    simp only [←sum_sub_distrib]; exact sum_congr rfl (fun i _=>split i)
  simp only [d,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at iden
  linarith only [iden,point,group]

/-- Doubling on a cyclic group has at most two preimages, including after
translation by the residue of the neighboring point. -/
theorem doubling_fibers (M : ℕ) [NeZero M] (b s : ZMod M) :
    (univ.filter (fun r : ZMod M=>r+r-b=s)).card≤2 := by
  let F := univ.filter (fun r : ZMod M=>r+r-b=s)
  let tag (r : ZMod M) : Bool := decide (r.val+r.val<M)
  have inj : Set.InjOn tag F := by
    intro x hx y hy h
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    have e : x+x=y+y := sub_left_inj.mp (ex.trans ey.symm)
    have num := congrArg ZMod.val e
    rw [ZMod.val_add,ZMod.val_add] at num
    have lx := x.val_lt
    have ly := y.val_lt
    apply ZMod.val_injective
    by_cases ux : x.val+x.val<M
    · have uy : y.val+y.val<M := by
        change decide (x.val+x.val<M)=decide (y.val+y.val<M) at h
        simpa [ux] using h.symm
      rw [Nat.mod_eq_of_lt ux,Nat.mod_eq_of_lt uy] at num
      omega
    · have uy : ¬y.val+y.val<M := by
        change decide (x.val+x.val<M)=decide (y.val+y.val<M) at h
        simpa [ux] using h.symm
      rw [Nat.mod_eq_sub_mod (by omega : M≤x.val+x.val),Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega : M≤y.val+y.val),Nat.mod_eq_of_lt (by omega)] at num
      omega
  have lim := card_le_univ (F.image tag)
  rwa [card_image_of_injOn inj,Fintype.card_bool] at lim


end
end Erdos142LaneRigidity
