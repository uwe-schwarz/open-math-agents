import Erdos142PeriodicDensity

/-! # Finite periods suffice for the bounded-step density

Two equal binary histories split a periodic word into two shorter admissible
periods. At least one of the periods has the original density or more.
-/
namespace Erdos142FiniteCycles
open Finset Erdos142General Erdos142General.Periodic

private def sites (W : ℕ→Bool) (a q : ℕ) := (range q).filter (fun j=>W (a+j))

private def segment (W : ℕ→Bool) (a q : ℕ) : Finset (ZMod q) :=
  (sites W a q).image (fun j : ℕ=>(j:ZMod q))

private theorem segment_size (W : ℕ→Bool) (a q : ℕ) [NeZero q] :
    (segment W a q).card=(sites W a q).card := by
  apply card_image_of_injOn
  intro i hi j hj eqn
  have ii := mem_range.mp (mem_filter.mp hi).1
  have jj := mem_range.mp (mem_filter.mp hj).1
  simpa only [ZMod.val_natCast_of_lt ii,ZMod.val_natCast_of_lt jj] using congrArg ZMod.val eqn

private theorem in_segment (W : ℕ→Bool) (a q : ℕ) [NeZero q] (z : ZMod q) :
    z∈segment W a q ↔ W (a+z.val)=true := by
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)]
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨z.val,mem_filter.mpr ⟨mem_range.mpr z.val_lt,h⟩,ZMod.natCast_zmod_val _⟩

private theorem adjacent (W : ℕ→Bool) (a q t : ℕ) :
    (sites W a q).card+(sites W (a+q) t).card=(sites W a (q+t)).card := by
  simp only [sites,card_filter,sum_range_add,Nat.add_assoc]

private theorem turn (p : ℕ) [NeZero p] (A : Finset (ZMod p)) (t : ℕ) :
    (sites (fun x : ℕ=>decide ((x:ZMod p)∈A)) t p).card=A.card := by
  let W (x : ℕ) := decide ((x:ZMod p)∈A)
  rw [←segment_size]
  have eqn : segment W t p=univ.filter (fun z : ZMod p=>(t:ZMod p)+z∈A) := by
    ext z
    simp [in_segment,W]
  change (segment W t p).card=A.card
  rw [eqn,card_filter]
  have e := Equiv.sum_comp (Equiv.addLeft (t:ZMod p)) (fun z=>if z∈A then 1 else (0:ℕ))
  calc
    _ = ∑z : ZMod p, if z∈A then 1 else (0:ℕ) := e
    _ = _ := by simp

private theorem unwrap (W : ℕ→Bool) {t q M : ℕ} (qp : 0<q)
    (same : ∀j<M,W (t+j)=W (t+q+j)) (z : ℕ) (bound : z<q+M) :
    W (t+(z%q))=W (t+z) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases low : z<q
    · rw [Nat.mod_eq_of_lt low]
    · have last := same (z-q) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega : q≤z),ih (z-q) (by omega) (by omega)]
      convert last using 2; omega

private theorem splice {k D t q : ℕ} (hk : 2≤k) (qp : 0<q) (W : ℕ→Bool)
    (source : ∀a d : ℕ,d≤D → (∀j<k,W (a+j*d)=true) → d=0)
    (same : ∀j<(k-1)*D,W (t+j)=W (t+q+j)) :
    CyclicFree k D q (segment W t q) := by
  let _ : NeZero q := ⟨qp.ne'⟩
  intro a d hd prog
  apply source (t+a.val) d hd
  intro j hj
  have got := (in_segment W t q _).mp (prog j hj)
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod] at got
  have fit : j*d≤(k-1)*D := Nat.mul_le_mul (by omega) hd
  rw [unwrap W qp same (a.val+j*d) (by have := a.val_lt; omega)] at got
  simpa only [Nat.add_assoc] using got

/-- Histories entering the finite graph. Every test uses finite integer ranges. -/
def histories (k D : ℕ) : Finset (Finset ℕ) :=
  let M := (k-1)*D
  (range M).powerset.filter (fun A=>∀a∈range M,∀d∈range (D+1),
    (∀j∈range k,a+j*d∈A) → d=0)

def historyBound (k D : ℕ) := (histories k D).card

theorem historyBound_pos (k D : ℕ) : 0<historyBound k D := by
  apply card_pos.mpr
  refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
  intro a ha d hd seq
  by_cases zero : k=0
  · simp [zero] at ha
  · exact (notMem_empty _ (seq 0 (mem_range.mpr (by omega)))).elim

/-- At the history length the entire unrestricted condition is visible. -/
theorem mem_histories {k D : ℕ} (hk : 2≤k) (A : Finset ℕ) :
    A∈histories k D ↔ A⊆range ((k-1)*D) ∧ APFree k A := by
  constructor
  · intro h
    obtain ⟨fit,test⟩ := mem_filter.mp h
    have sub := mem_powerset.mp fit
    refine ⟨sub,?_⟩
    intro a d seq
    have start := mem_range.mp (sub (seq 0 (by omega)))
    have last := mem_range.mp (sub (seq (k-1) (by omega)))
    have small : d≤D := by
      by_contra! hi
      have big := Nat.mul_le_mul_left (k-1) hi.le
      omega
    exact test a (by simpa using start) d (mem_range.mpr (by omega))
      (fun j hj=>seq j (mem_range.mp hj))
  · rintro ⟨fit,af⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr fit,fun a _ d _ h=>af a d (fun j hj=>h j (mem_range.mpr hj))⟩

private theorem duplicate {p k D : ℕ} (large : historyBound k D<p) (W : ℕ→Bool)
    (old : ∀a d : ℕ,d≤D → (∀j<k,W (a+j*d)=true) → d=0) :
    ∃i h : ℕ, i<h ∧ h<p ∧ ∀j<(k-1)*D,W (i+j)=W (h+j) := by
  classical
  let M := (k-1)*D
  have entered (i : ℕ) : sites W i M∈histories k D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
    intro a ha d hd seq
    apply old (i+a) d (by have := mem_range.mp hd; omega)
    intro j hj
    simpa only [Nat.add_assoc] using (mem_filter.mp (seq j (mem_range.mpr hj))).2
  let f (i : Fin p) : histories k D := ⟨sites W i.val M,entered _⟩
  have noninj : ¬Function.Injective f := by
    intro inj
    have bound := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin,Fintype.card_coe] at bound
    unfold historyBound at large
    omega
  obtain ⟨a,b,e,neq⟩ := Function.not_injective_iff.mp noninj
  have sets : sites W a.val M=sites W b.val M := congrArg Subtype.val e
  have same (j : ℕ) (jm : j<M) : W (a.val+j)=W (b.val+j) := by
    have h := Finset.ext_iff.mp sets j
    simp only [sites,mem_filter,mem_range,jm,true_and] at h
    cases l : W (a.val+j) <;> cases r : W (b.val+j) <;> simp_all
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact ⟨a,b,lt,b.isLt,same⟩
  · exact ⟨b,a,gt,a.isLt,fun j h=>(same j h).symm⟩

/-- Every periodic word is dominated by an admissible word of period at
most the number of admissible histories of length (k−1)D. -/
theorem shorten {k D : ℕ} (hk : 2≤k) (p : ℕ) (hp : 0<p) (A : Finset (ZMod p))
    (free : CyclicFree k D p A) :
    ∃q : ℕ, 0<q ∧ q≤historyBound k D ∧ ∃B : Finset (ZMod q),
      CyclicFree k D q B ∧ (A.card:ℝ)/p≤(B.card:ℝ)/q := by
  classical
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases short : p≤historyBound k D
    · exact ⟨p,hp,short,A,free,le_rfl⟩
    let _ : NeZero p := ⟨hp.ne'⟩
    let W (x : ℕ) := decide ((x:ZMod p)∈A)
    have old (a d : ℕ) (hd : d≤D) (seq : ∀j<k,W (a+j*d)=true) : d=0 := by
      apply free (a:ZMod p) d hd
      intro j hj
      simpa [W,Nat.cast_add] using seq j hj
    obtain ⟨i,b,ib,bp,matchW⟩ := duplicate (Nat.lt_of_not_ge short) W old
    let q := b-i
    let s := p-q
    have qp : 0<q := Nat.sub_pos_of_lt ib
    have qsmall : q<p := by dsimp [q]; omega
    have sp : 0<s := Nat.sub_pos_of_lt qsmall
    have ssmall : s<p := by dsimp [s]; omega
    have iq : i+q=b := by dsimp [q]; omega
    have bs : b+s=i+p := by dsimp [s]; omega
    have total : q+s=p := by dsimp [s]; omega
    let _ : NeZero q := ⟨qp.ne'⟩
    let _ : NeZero s := ⟨sp.ne'⟩
    have periodic (x : ℕ) : W (x+p)=W x := by simp [W,Nat.cast_add]
    have left := splice (t:=i) hk qp W old (by simpa only [iq] using matchW)
    have right := splice (t:=b) hk sp W old (by
      intro j hj
      rw [bs,show i+p+j=i+j+p by omega,periodic]
      exact (matchW j hj).symm)
    let B := segment W i q
    let C := segment W b s
    have card : B.card+C.card=A.card := by
      dsimp only [B,C]
      rw [segment_size,segment_size,←iq,adjacent,total]
      exact turn p A i
    have both : (A.card:ℝ)/p≤(B.card:ℝ)/q ∨ (A.card:ℝ)/p≤(C.card:ℝ)/s := by
      have pp : 0<(p:ℝ) := by exact_mod_cast hp
      rw [div_le_div_iff₀ pp (by exact_mod_cast qp),div_le_div_iff₀ pp (by exact_mod_cast sp)]
      have rr : (B.card:ℝ)+C.card=A.card := by exact_mod_cast card
      have sum : (q:ℝ)+s=p := by exact_mod_cast total
      rcases le_or_gt ((A.card:ℝ)*q) (B.card*p) with lo|hi
      · exact Or.inl lo
      · right
        nlinarith only [hi,congrArg (·*(p:ℝ)) rr,congrArg ((A.card:ℝ)*·) sum]
    rcases both with win|win
    · obtain ⟨v,vp,lim,T,tf,score⟩ := ih q qsmall qp B left
      exact ⟨v,vp,lim,T,tf,win.trans score⟩
    · obtain ⟨v,vp,lim,T,tf,score⟩ := ih s ssmall sp C right
      exact ⟨v,vp,lim,T,tf,win.trans score⟩

/-- The supremum is a rational maximum with a bounded denominator. -/
theorem attained {k : ℕ} (hk : 2≤k) (D : ℕ) :
    ∃p : ℕ, 0<p ∧ p≤historyBound k D ∧ ∃A : Finset (ZMod p),
      CyclicFree k D p A ∧ rho k D=(A.card:ℝ)/p := by
  classical
  let C := historyBound k D
  have cp : 0<C := historyBound_pos k D
  let bucket (i : ℕ) := ((univ : Finset (ZMod (i+1))).powerset.filter
    (fun A=>CyclicFree k D (i+1) A)).image (fun A=>(A.card:ℝ)/(i+1))
  let pool := (range C).biUnion bucket
  have permit {p : ℕ} (hp : 0<p) (limit : p≤C) (A : Finset (ZMod p))
      (fr : CyclicFree k D p A) : (A.card:ℝ)/p∈pool := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    apply mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    apply mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),fr⟩,?_⟩
    push_cast
    rfl
  have emptyFree : CyclicFree k D 1 ∅ := by
    intro a d hd h
    exact (notMem_empty _ (h 0 (by omega))).elim
  have nonempty : pool.Nonempty := ⟨_,permit (by decide) cp ∅ emptyFree⟩
  obtain ⟨i,im,val⟩ := mem_biUnion.mp (max'_mem pool nonempty)
  obtain ⟨A,am,eqn⟩ := mem_image.mp val
  have free := (mem_filter.mp am).2
  refine ⟨i+1,by omega,by have := mem_range.mp im; omega,A,free,?_⟩
  apply le_antisymm _ (of_period (by omega) free)
  apply csSup_le
  · exact ⟨0,1,by decide,∅,emptyFree,by simp⟩
  · rintro _ ⟨q,qp,B,bf,rfl⟩
    obtain ⟨v,vp,small,T,tf,hi⟩ := shorten hk q qp B bf
    have bound := hi.trans (le_max' pool _ (permit vp small T tf))
    rw [←eqn] at bound
    simpa using bound

def trialLength (k D : ℕ) := D*(historyBound k D)^2+1

private def trialFraction (M L i : ℕ) : ℚ := (((i+1)*M/L:ℕ):ℚ)/(i+1)

/-- Reconstruct a bounded-denominator fraction from a single word maximum. -/
def reconstruct (C L M : ℕ) (positive : 0<C) : ℚ :=
  ((range C).image (trialFraction M L)).max'
    ⟨_,mem_image_of_mem _ (mem_range.mpr positive)⟩

/-- Exact rational reconstruction from a single bounded-step trial length. -/
def value (k D : ℕ) : ℚ :=
  let L := trialLength k D
  let C := historyBound k D
  let M := localMax k D L
  reconstruct C L M (historyBound_pos k D)

theorem value_eq {k : ℕ} (hk : 2≤k) (D : ℕ) :
    (value k D:ℝ)=rho k D := by
  let C := historyBound k D
  let L := trialLength k D
  let M := localMax k D L
  obtain ⟨p,hp,pc,A,free,rhoEq⟩ := attained hk D
  let a := A.card
  let _ : NeZero p := ⟨hp.ne'⟩
  have ap : a≤p := by simpa only [a,ZMod.card] using A.card_le_univ
  have lp : 0<L := by dsimp [L,trialLength]; omega
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have logap : M*p≤a*(L+D) := by
    have h := local_lower (k:=k) (D:=D) (L:=L) (by omega) (by omega)
    rw [rhoEq] at h
    have hh := (div_le_div_iff₀ (by exact_mod_cast (show 0<L+D by omega)) pp).mp h
    exact_mod_cast hh
  have hi : a*L≤M*p := by
    have h := local_upper (k:=k) (D:=D) (L:=L) (by omega) lp
    rw [rhoEq] at h
    exact_mod_cast (div_le_div_iff₀ pp (by exact_mod_cast lp)).mp h
  have floor_bound (q : ℕ) (qp : 0<q) (qc : q≤C) :
      (q*M/L)*p≤a*q := by
    by_contra! bad
    have lift := Nat.mul_le_mul_right L (show a*q+1≤q*M/L*p by omega)
    have fl := Nat.mul_le_mul_right p (Nat.div_mul_le_self (q*M) L)
    have cap := Nat.mul_le_mul_right q logap
    have long : D*C^2<L := by dsimp [L,trialLength,C]; omega
    have weight := Nat.mul_le_mul_right D (Nat.mul_le_mul (ap.trans pc) qc)
    nlinarith only [lift,fl,cap,long,weight]
  let pool := (range C).image (trialFraction M L)
  have poolNonempty : pool.Nonempty := ⟨_,mem_image_of_mem _ (mem_range.mpr (historyBound_pos k D))⟩
  have mem : value k D∈pool := max'_mem pool poolNonempty
  obtain ⟨i,im,eqv⟩ := mem_image.mp mem
  rw [rhoEq]
  change (value k D:ℝ)=(a:ℝ)/p
  apply le_antisymm
  · rw [←eqv]
    dsimp [trialFraction]
    push_cast
    apply (div_le_div_iff₀ (by positivity) pp).mpr
    exact_mod_cast floor_bound (i+1) (by omega) (by have := mem_range.mp im; omega)
  · obtain ⟨t,pt⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have tm : t∈range C := mem_range.mpr (by omega)
    have below : trialFraction M L t≤value k D := le_max' pool _ (mem_image_of_mem _ tm)
    have nfloor : a≤(t+1)*M/L := (Nat.le_div_iff_mul_le lp).mpr (by simpa [pt,Nat.mul_comm] using hi)
    calc
      (a:ℝ)/p ≤ (trialFraction M L t:ℝ) := by
        dsimp [trialFraction]
        rw [pt]
        push_cast
        apply div_le_div_of_nonneg_right (by exact_mod_cast nfloor) (by positivity)
      _ ≤ _ := by exact_mod_cast below

end Erdos142FiniteCycles
