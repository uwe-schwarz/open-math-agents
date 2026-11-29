import Erdos142GuardRamsey

/-! Individually addable points to the right of a three-term progression-free
set have just one possible joint obstruction. -/
namespace Erdos142ExteriorSquare
open Finset Erdos142General Erdos142GuardRamsey
open scoped Classical
noncomputable section

private def edge (A : Finset ℕ) (x z : ℕ) : Prop :=
  ∃ y∈A, (x<z ∧ y+z=2*x) ∨ (z<x ∧ y+x=2*z)

private theorem flip {A : Finset ℕ} {x z : ℕ} (h : edge A x z) : edge A z x := by
  obtain ⟨y,hy,e⟩ := h
  exact ⟨y,hy,e.symm⟩

private theorem loop (A : Finset ℕ) (x : ℕ) : ¬edge A x x := by
  rintro ⟨y,_,h⟩
  omega

private theorem ordered {A : Finset ℕ} {x z : ℕ} (lt : x<z) : edge A x z ↔ ∃y∈A, y+z=2*x := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,by omega⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,Or.inl ⟨lt,h⟩⟩

/-- A hole is an exterior site with no one-site completion by two old sites. -/
def holes (A : Finset ℕ) (N h : ℕ) :=
  (Ico N (N+h)).filter (fun z=>∀x∈A,∀y∈A,x+z≠2*y)

private theorem independent {A S : Finset ℕ} {N h d : ℕ} (fit : A⊆range N)
    (cap : APFree 3 A) (sub : S⊆holes A N h) (free : APFree 3 S) (budget : r 3 (N+h)≤A.card+d)
    (U : Finset ℕ) (us : U⊆S) (clean : ∀x∈U,∀z∈U,¬edge A x z) : U.card≤d := by
  have info {u : ℕ} (hu : u∈U) := mem_filter.mp (sub (us hu))
  have interval {u : ℕ} (hu : u∈U) : N≤u ∧ u<N+h := mem_Ico.mp (info hu).1
  have old {x : ℕ} (hx : x∈A) : x<N := mem_range.mp (fit hx)
  have dis : Disjoint A U := disjoint_left.mpr (fun x hx hu=>by have := old hx;have := interval hu;omega)
  have fits : A∪U⊆range (N+h) := by
    intro x hx
    rcases mem_union.mp hx with ha|hu
    · exact mem_range.mpr (by have := old ha;omega)
    · exact mem_range.mpr (interval hu).2
  have af := (Erdos142BohrUpper.apFree_three_iff A).mp cap
  have sf := (Erdos142BohrUpper.apFree_three_iff S).mp free
  have joint : ThreeAPFree ((A∪U : Finset ℕ):Set ℕ) := by
    intro x hx y hy z hz eq
    rcases mem_union.mp hx with ax|ux <;> rcases mem_union.mp hy with ay|uy <;> rcases mem_union.mp hz with az|uz
    · exact af ax ay az eq
    · exact ((info uz).2 x ax y ay (by omega)).elim
    · have := old ax;have := interval uy;have := old az;omega
    · have := old ax;have yy := interval uy;have zz := interval uz
      exact (clean _ uy _ uz ⟨x,ax,Or.inl ⟨by omega,by omega⟩⟩).elim
    · exact ((info ux).2 z az y ay (by omega)).elim
    · have := interval ux;have := old ay;have := interval uz;omega
    · have := interval ux;have yy := interval uy;have zz := old az
      exact (clean _ uy _ ux ⟨z,az,Or.inl ⟨by omega,by omega⟩⟩).elim
    · exact sf (us ux) (us uy) (us uz) eq
  have b := le_r fits ((Erdos142BohrUpper.apFree_three_iff _).mpr joint)
  rw [card_union_of_disjoint dis] at b
  omega

private def starts (S : Finset ℕ) (y : ℕ) := S.filter (fun x=>∃z∈S,x<z ∧ y+z=2*x)

private theorem starts_bound {A S : Finset ℕ} {d y : ℕ} (cap : APFree 3 A) (ya : y∈A)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬edge A x z)→U.card≤d) :
    (starts S y).card≤2*((d+d).choose d) := by
  classical
  let F := starts S y
  let mate (x : ℕ) := 2*x-y
  let tag (x : ℕ) := (x-y).log2%2
  have spec {x : ℕ} (hx : x∈F) : y<x ∧ x < mate x ∧ mate x∈S ∧ y+mate x=2*x := by
    obtain ⟨z,hz,lt,eq⟩ := (mem_filter.mp hx).2
    have this : mate x=z := by dsimp [mate];omega
    rw [this]
    exact ⟨by omega,lt,hz,eq⟩
  have other {x : ℕ} (hx : x∈F) : tag (mate x)≠tag x := by
    have sp := spec hx
    dsimp [tag]
    rw [show mate x-y=2*(x-y) by omega,Nat.log2_two_mul (by omega)]
    omega
  have bucket (P : ℕ→Prop) [DecidablePred P]
      (same : ∀x∈F.filter P,∀w∈F.filter P,tag x=tag w) : (F.filter P).card≤(d+d).choose d := by
    by_contra! exceed
    rcases binary (edge A) d d (F.filter P) exceed.le with ⟨V,sub,large,all⟩|⟨V,sub,large,none⟩
    · have orig {x : ℕ} (hx : x∈V) : x∈F := (mem_filter.mp (sub hx)).1
      have imagefit : V.image mate⊆S := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (spec (orig hx)).2.2.1
      have inj : Set.InjOn mate ↑V := by
        intro x hx w hw eq
        have ex := (spec (orig hx)).2.2.2
        have ew := (spec (orig hw)).2.2.2
        rw [eq] at ex
        omega
      have avoid {x w : ℕ} (hx : x∈V) (hw : w∈V) (lt : x<w) : ¬edge A (mate x) (mate w) := by
        obtain ⟨v,hv,ev⟩ := (ordered lt).mp (all x hx w hw lt)
        have ex := (spec (orig hx)).2.2.2
        have ew := (spec (orig hw)).2.2.2
        intro h
        obtain ⟨u,hu,eu⟩ := (ordered (by omega : mate x < mate w)).mp h
        have eq := ((Erdos142BohrUpper.apFree_three_iff A).mp cap) ya hv hu (by omega)
        have coincide : mate x=w := by omega
        have conflict := other (orig hx)
        rw [coincide] at conflict
        exact conflict (same w (sub hw) x (sub hx))
      have b := small (V.image mate) imagefit (by
        intro a ha b hb
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
        rcases lt_trichotomy x z with lt|rfl|gt
        · exact avoid hx hz lt
        · exact loop _ _
        · exact fun e=>avoid hz hx gt (flip e))
      rw [card_image_of_injOn inj] at b
      omega
    · have b := small V (fun x hx=>(mem_filter.mp (mem_filter.mp (sub hx)).1).1) (by
        intro x hx z hz
        rcases lt_trichotomy x z with lt|rfl|gt
        · exact none x hx z hz lt
        · exact loop _ _
        · exact fun e=>none z hz x hx gt (flip e))
      omega
  have lo := bucket (fun x=>tag x=0) (fun x hx w hw=>(mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm)
  have hi := bucket (fun x=>¬tag x=0) (by
    intro x hx w hw
    have xx := (mem_filter.mp hx).2; have ww := (mem_filter.mp hw).2
    have bx : tag x<2 := Nat.mod_lt _ (by decide)
    have bw : tag w<2 := Nat.mod_lt _ (by decide)
    omega)
  have split := card_filter_add_card_filter_not (s:=F) (p:=fun x=>tag x=0)
  change F.card≤_
  omega

private theorem count {A S : Finset ℕ} {d : ℕ} (cap : APFree 3 A)
    (small : ∀U⊆S,(∀x∈U,∀z∈U,¬edge A x z)→U.card≤d) :
    ∑x∈S,(S.filter (edge A x)).card≤4*((d+d).choose d)*A.card := by
  classical
  let F (x z : ℕ) := x<z ∧ edge A x z
  let G (x : ℕ) := S.filter (F x)
  have one (x : ℕ) (hx : x∈S) : (G x).card≤(A.filter (fun y=>x∈starts S y)).card := by
    let f (z : ℕ) := if h : z∈G x then 2*x-z else 0
    have sp {z : ℕ} (hz : z∈G x) : f z∈A ∧ f z+z=2*x := by
      have h := (mem_filter.mp hz).2
      obtain ⟨y,hy,eq⟩ := (ordered h.1).mp h.2
      have same : f z=y := by simp only [f,dite_eq_left hz];omega
      exact same ▸ ⟨hy,eq⟩
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_filter.mpr ⟨(sp hz).1,mem_filter.mpr ⟨hx,z,(mem_filter.mp hz).1,(mem_filter.mp hz).2.1,(sp hz).2⟩⟩
    · intro z hz w hw e
      have zz := (sp hz).2;have ww := (sp hw).2
      rw [e] at zz
      omega
  have upper : (∑x∈S,(G x).card)≤2*((d+d).choose d)*A.card := by
    calc
      _ ≤ ∑x∈S,(A.filter (fun y=>x∈starts S y)).card := sum_le_sum one
      _ = ∑x∈S,∑y∈A,(if x∈starts S y then 1 else 0 : ℕ) := by simp
      _ = ∑y∈A,∑x∈S,(if x∈starts S y then 1 else 0 : ℕ) := sum_comm
      _ = ∑y∈A,(starts S y).card := by
        apply sum_congr rfl
        intro y _
        simp only [sum_boole,Nat.cast_id]
        rw [filter_mem_eq_inter,inter_eq_right.mpr (show starts S y⊆S from filter_subset _ _)]
      _ ≤ ∑_y∈A,2*((d+d).choose d) := sum_le_sum (fun _ hy=>starts_bound cap hy small)
      _ = _ := by simp [Nat.mul_comm]
  have split (x z : ℕ) : (if edge A x z then 1 else 0 : ℕ)=
      (if F x z then 1 else 0)+(if F z x then 1 else 0) := by
    by_cases e : edge A x z
    · have b := flip e
      rcases lt_trichotomy x z with lt|rfl|gt
      · simp [e,b,F,lt,lt.asymm]
      · exact (loop _ _ e).elim
      · simp [e,b,F,gt,gt.asymm]
    · have b : ¬edge A z x := fun h=>e (flip h)
      simp [F,e,b]
  calc
    _ = ∑x∈S,∑z∈S,(if edge A x z then 1 else 0 : ℕ) := by simp
    _ = ∑x∈S,∑z∈S,((if F x z then 1 else 0)+(if F z x then 1 else 0) : ℕ) := by
      simp_rw [←split]
    _ = (∑x∈S,(G x).card)+(∑z∈S,∑x∈S,(if F z x then 1 else 0 : ℕ)) := by
      simp only [sum_add_distrib]
      congr 1
      · simp [G]
      · exact sum_comm
    _ = 2*(∑x∈S,(G x).card) := by simp [G,two_mul]
    _ ≤ _ := by nlinarith only [upper]

/-- If a cap of exterior points can each be inserted separately, its
size is bounded by the square root of the old cardinality at fixed slack. -/
theorem exterior_square {A S : Finset ℕ} {N h d : ℕ} (fit : A⊆range N)
    (cap : APFree 3 A) (sub : S⊆holes A N h) (free : APFree 3 S) (budget : r 3 (N+h)≤A.card+d) :
    (S.card-4*(d+1))^2≤32*(d+1)*((d+d).choose d)*A.card := by
  classical
  have small := independent fit cap sub free budget
  have mass := count cap small
  have scalar (t : ℕ) : (t+1)*S.card≤(t+1)^2*d+4*((d+d).choose d)*A.card := by
    apply (Erdos142MidpointGuard.degree_bound_of_independent S (fun x=>S.filter (edge A x)) d t ?_ ?_ ?_).trans
      (Nat.add_le_add_left mass _)
    · exact fun x _ h=>loop _ x (mem_filter.mp h).2
    · exact fun {x z} hx h=>mem_filter.mpr ⟨hx,flip (mem_filter.mp h).2⟩
    · exact fun U us c=>small U us (fun x hx z hz e=>c x hx z hz (mem_filter.mpr ⟨us hz,e⟩))
  exact (optimize scalar).trans_eq (by ring)

/-- A cap translate samples any prescribed subset of a width-h interval. -/
theorem sample {k : ℕ} (hk : 0<k) {X : Finset ℕ} {N h : ℕ} (fit : X⊆Ico N (N+h)) (hh : 0<h) :
    ∃S⊆X,APFree k S ∧ X.card*r k h≤(2*h)*S.card := by
  classical
  obtain ⟨B,bs,bcap,bsize⟩ := r_spec hk h
  let accept (t x : ℕ) := ∃b∈B,b+t+N=x+h
  let slice (t : ℕ) := X.filter (accept t)
  have cnt (x : ℕ) (hx : x∈X) : B.card≤((range (2*h)).filter (fun t=>accept t x)).card := by
    have int := mem_Ico.mp (fit hx)
    apply card_le_card_of_injOn (fun b=>x+h-(b+N))
    · intro b hb
      have bb := mem_range.mp (bs hb)
      dsimp only
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),b,hb,by omega⟩
    · intro b hb c hc eq
      have bb := mem_range.mp (bs hb);have cc := mem_range.mp (bs hc)
      dsimp only at eq
      omega
  have sum : X.card*B.card≤∑t∈range (2*h),(slice t).card := by
    calc
      _ = ∑_x∈X,B.card := by simp
      _ ≤ ∑x∈X,((range (2*h)).filter (fun t=>accept t x)).card := sum_le_sum cnt
      _ = ∑x∈X,∑t∈range (2*h),(if accept t x then 1 else 0 : ℕ) := by simp
      _ = ∑t∈range (2*h),∑x∈X,(if accept t x then 1 else 0 : ℕ) := sum_comm
      _ = _ := by simp [slice]
  obtain ⟨t,_,best⟩ := (range (2*h)).exists_max_image (fun t=>(slice t).card)
    (nonempty_range_iff.mpr (by omega))
  have larger := sum_le_sum (s:=range (2*h)) best
  rw [sum_const,nsmul_eq_mul,card_range] at larger
  refine ⟨slice t,filter_subset _ _,?_,by simpa [bsize] using sum.trans larger⟩
  intro a diff all
  have site (i : ℕ) (hi : i<k) := (mem_filter.mp (all i hi)).2
  obtain ⟨start,_,first⟩ := site 0 hk
  simp only [Nat.zero_mul,Nat.add_zero] at first
  apply bcap start diff
  intro i hi
  obtain ⟨v,hv,eq⟩ := site i hi
  exact (show start+i*diff=v by omega) ▸ hv

/-- The complete exterior hole count, without any freeness hypothesis on
the holes, in terms of the ordinary interval extremum at width h. -/
theorem hole_count {A : Finset ℕ} {N h d : ℕ} (hh : 0<h) (fit : A⊆range N)
    (cap : APFree 3 A) (budget : r 3 (N+h)≤A.card+d) :
    ((holes A N h).card*r 3 h-(2*h)*(4*(d+1)))^2
      ≤ (2*h)^2*(32*(d+1)*((d+d).choose d)*A.card) := by
  obtain ⟨S,sub,free,size⟩ := sample (by decide : 0<3) (filter_subset _ _ : holes A N h⊆Ico N (N+h)) hh
  have bound := exterior_square fit cap sub free budget
  calc
    _ ≤ ((2*h)*(S.card-4*(d+1)))^2 := by
      apply Nat.pow_le_pow_left
      rw [Nat.mul_sub]
      exact Nat.sub_le_sub_right size _
    _ = (2*h)^2*(S.card-4*(d+1))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

/-- Exterior sites which can each be added individually for general k. -/
def eligible (k : ℕ) (A : Finset ℕ) (N h : ℕ) :=
  (Ico N (N+h)).filter (fun y=>APFree k (insert y A))

/-- A progression-free set in a band separated from the old interval
can be adjoined once each of its sites is individually admissible. -/
theorem band_union {k N u : ℕ} (hk : 0<k) {A S : Finset ℕ} (fit : A⊆range N)
    (cap : APFree k A) (band : S⊆Ico (N+u) ((N+u)+u)) (free : APFree k S)
    (safe : ∀x∈S,APFree k (insert x A)) : APFree k (A∪S) := by
  have pos {x : ℕ} (hx : x∈S) := mem_Ico.mp (band hx)
  have old {x : ℕ} (hx : x∈A) : x<N := mem_range.mp (fit hx)
  intro a diff all
  by_cases short : diff≤u
  · by_cases start : a∈A
    · apply cap a diff
      intro i hi
      induction i with
      | zero => simpa using start
      | succ i ih =>
        have prev := old (ih (by omega))
        rcases mem_union.mp (all (i+1) hi) with aa|ss
        · exact aa
        · have next := (pos ss).1
          rw [Nat.add_mul,Nat.one_mul] at next
          omega
    · apply free a diff
      intro i hi
      have init : a∈S := Or.resolve_left (by simpa only [Nat.zero_mul,Nat.add_zero] using mem_union.mp (all 0 hk)) start
      rcases mem_union.mp (all i hi) with aa|ss
      · have pre := (pos init).1;have now := old aa;omega
      · exact ss
  · by_cases any : ∃i<k,a+i*diff∈S
    · obtain ⟨i,hi,si⟩ := any
      apply safe _ si a diff
      intro j hj
      rcases mem_union.mp (all j hj) with aj|sj
      · exact mem_insert_of_mem aj
      · apply mem_insert.mpr
        apply Or.inl
        rcases lt_trichotomy i j with lt|rfl|gt
        · have step := Nat.mul_le_mul_right diff (show i+1≤j by omega)
          rw [Nat.add_mul,Nat.one_mul] at step
          have l := pos si;have r := pos sj;omega
        · rfl
        · have step := Nat.mul_le_mul_right diff (show j+1 ≤ i by omega)
          rw [Nat.add_mul,Nat.one_mul] at step
          have l := pos si;have r := pos sj;omega
    · exact cap a diff (fun j hj=>(mem_union.mp (all j hj)).resolve_right (fun e=>any ⟨j,hj,e⟩))

private theorem shell {k : ℕ} (hk : 0<k) {A X : Finset ℕ} {N h d u : ℕ} (hu : 0<u) (fit : A⊆range N)
    (cap : APFree k A) (budget : r k (N+h)≤A.card+d) (good : X⊆eligible k A N h)
    (shellfit : X⊆Ico (N+u) ((N+u)+u)) : X.card*r k u≤2*u*d := by
  obtain ⟨S,sub,free,size⟩ := sample hk shellfit hu
  have pos {x : ℕ} (hx : x∈S) := mem_Ico.mp (shellfit (sub hx))
  have old {x : ℕ} (hx : x∈A) : x<N := mem_range.mp (fit hx)
  have safe {x : ℕ} (hx : x∈S) := (mem_filter.mp (good (sub hx))).2
  have dis : Disjoint A S := disjoint_left.mpr (fun x a s=>by have := old a;have := pos s;omega)
  have within : A∪S⊆range (N+h) := by
    intro x hx
    rcases mem_union.mp hx with ax|sx
    · exact mem_range.mpr (by have := old ax;omega)
    · exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (good (sub sx))).1).2
  have joined := band_union hk fit cap (sub.trans shellfit) free (fun _ h=>safe h)
  have bound := le_r within joined
  rw [card_union_of_disjoint dis] at bound
  exact size.trans (Nat.mul_le_mul_left _ (by omega))

/-- Sum a band estimate across finitely many geometric scales. -/
theorem dyadic_count {k : ℕ} (hk : 0<k) {E : Finset ℕ} {N h D : ℕ}
    (fit : E⊆Ico N (N+h))
    (shell_cost : ∀w : ℕ,0<w→(E∩Ico (N+w) (N+w+w)).card*r k w≤2*w*D)
    (u J : ℕ) (hu : 0<u) (cover : h≤2^J*u) : (E.card-u)*r k h≤2*(2^J*u)*J*D := by
  let Y (w : ℕ) := E∩Ico N (N+w)
  have partial_bound (j : ℕ) : ((Y (2^j*u)).card-u)*r k (2^j*u)≤2*(2^j*u)*j*D := by
    induction j with
    | zero =>
      have small : (Y u).card≤u := by
        simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using
          (card_le_card (inter_subset_right : Y u⊆Ico N (N+u)))
      simp [Nat.sub_eq_zero_of_le small]
    | succ j ih =>
      let m := 2^j*u
      have hp : 0 < m := Nat.mul_pos (pow_pos (by decide) _) hu
      have prevbound : ((Y m).card-u)*r k m≤2*m*j*D := ih
      let X := E∩Ico (N+m) (N+m+m)
      have xb : X.card*r k m≤2*m*D := shell_cost m hp
      have incl : Y (2*m)⊆Y m∪X := by
        intro x hx
        obtain ⟨xe,int⟩ := mem_inter.mp hx
        obtain ⟨xl,xr⟩ := mem_Ico.mp int
        by_cases low : x<N+m
        · exact mem_union_left _ (mem_inter.mpr ⟨xe,mem_Ico.mpr ⟨xl,low⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨xe,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
      have counts := (card_le_card incl).trans (card_union_le _ _)
      have dc : (Y (2*m)).card-u≤((Y m).card-u)+X.card := by omega
      have growth : r k (2*m)≤2*r k m := by simpa only [two_mul] using r_add_le k m m hk
      rw [show 2^(j+1)*u=2*m by dsimp [m];ring]
      calc
        _ ≤ (((Y m).card-u)+X.card)*(2*r k m) := Nat.mul_le_mul dc growth
        _ = 2*(((Y m).card-u)*r k m)+2*(X.card*r k m) := by ring
        _ ≤ 2*(2*m*j*D)+2*(2*m*D) := Nat.add_le_add (Nat.mul_le_mul_left _ prevbound) (Nat.mul_le_mul_left _ xb)
        _ = _ := by ring
  have result := partial_bound J
  have within : E⊆Ico N (N+2^J*u) := by
    intro x hx
    obtain ⟨xl,xr⟩ := mem_Ico.mp (fit hx)
    exact mem_Ico.mpr ⟨xl,by omega⟩
  simp only [Y,inter_eq_left.mpr within] at result
  exact (Nat.mul_le_mul_left _ (r_mono k cover)).trans result

/-- Cutting off an initial tail of width u permits the remaining holes to
be charged across J geometric bands. This holds for every additive deficit. -/
theorem dyadic_holes {k : ℕ} (hk : 0<k) {A : Finset ℕ} {N h d : ℕ} (fit : A⊆range N) (cap : APFree k A)
    (budget : r k (N+h)≤A.card+d) (u J : ℕ) (hu : 0<u) (cover : h≤2^J*u) :
    ((eligible k A N h).card-u)*r k h≤2*(2^J*u)*J*d := by
  apply dyadic_count hk (filter_subset _ _) _ u J hu cover
  intro w hw
  exact shell hk hw fit cap budget inter_subset_left inter_subset_right

/-- Every relative plateau with d=o(r_k(h)) and h tending to infinity
has vanishing exterior addability density, uniformly in the source. -/
theorem exterior_proportion {k : ℕ} (hk : 2≤k) {A : Finset ℕ} {N h d : ℕ}
    (fit : A⊆range N) (cap : APFree k A) (budget : r k (N+h)≤A.card+d)
    (C J : ℕ) (coarse : 4*C≤2^J) (width : 2^J≤h) (slack : 8*C*J*d≤r k h) :
    C*(eligible k A N h).card≤h := by
  let m := 2^J
  let u := h/m+1
  have mp : 0 < m := pow_pos (by decide) _
  have up : 0<u := Nat.succ_pos _
  have base : m*(h/m)≤h := Nat.mul_div_le _ _
  have rem := Nat.mod_lt h mp
  have div := Nat.div_add_mod h m
  have lift : h ≤ m*u := by dsimp [u];rw [Nat.mul_add,Nat.mul_one];omega
  have small : m*u≤2*h := by dsimp [u];rw [Nat.mul_add,Nat.mul_one];change m≤h at width;omega
  have factor := dyadic_holes (by omega : 0<k) fit cap budget u J up lift
  change ((eligible k A N h).card-u)*r k h≤2*(m*u)*J*d at factor
  have bound : 2*C*((eligible k A N h).card-u)*r k h≤h*r k h := by
    calc
      _ = 2*C*(((eligible k A N h).card-u)*r k h) := by ring
      _ ≤ 2*C*(2*(m*u)*J*d) := Nat.mul_le_mul_left _ factor
      _ ≤ 2*C*(2*(2*h)*J*d) := by gcongr
      _ = h*(8*C*J*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left h slack
  have rpos := Erdos142General.Periodic.r_pos hk (show 0<h by change m≤h at width; omega)
  have tail := Nat.le_of_mul_le_mul_right bound rpos
  have start : 2*C*u≤h := by
    have a := Nat.mul_le_mul_right u coarse
    change 4*C*u ≤ m*u at a
    nlinarith only [a,small]
  have split : (eligible k A N h).card≤u+((eligible k A N h).card-u) := by omega
  have total := Nat.mul_le_mul_left (2*C) split
  rw [Nat.mul_add] at total
  nlinarith only [total,start,tail]

end
end Erdos142ExteriorSquare
