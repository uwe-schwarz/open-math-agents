import Erdos142DigitLines
import Erdos142Summatory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.StdSimplex

/-! Deform the centers of two-site fibers with a bounded real correction.
A per-site budget can be spent on exceptional vertices before rounding. -/
noncomputable section
namespace Erdos142Deformation
open Finset Erdos142General
open scoped Classical

private def center (h : ℕ→ℝ) (x : ℕ) := 2*x+⌊h x⌋₊

/-- Two adjacent sites per integer center fit when any midpoint error of at
most two at the centers forces an exact midpoint in the original indices. -/
theorem embed_centers {A : Finset ℕ} {k T : ℕ} (hk : 3≤k) (cap : APFree k A)
    (f : ℕ→ℕ) (bound : ∀x∈A, f x+1<T)
    (far : ∀ {x y z : ℕ}, x∈A → y∈A → z∈A →
      f x+f z≤2*f y+2 → 2*f y≤f x+f z+2 → x+z=2*y) :
    2*A.card≤r k T := by
  classical
  let B := (A ×ˢ range 2).image (fun v : ℕ×ℕ => f v.1+v.2)
  have sz : B.card=2*A.card := by
    have inj : Set.InjOn (fun v : ℕ×ℕ => f v.1+v.2) (↑(A ×ˢ range 2)) := by
      rintro ⟨x,i⟩ hi ⟨y,j⟩ hj eq
      obtain ⟨hx,hi⟩ := mem_product.mp hi
      obtain ⟨hy,hj⟩ := mem_product.mp hj
      have il := mem_range.mp hi
      have jl := mem_range.mp hj
      change f x+i=f y+j at eq
      have ev := far (x:=x) (y:=y) (z:=y) hx hy hy (by omega) (by omega)
      have e : x=y := by omega
      exact Prod.ext e (by simpa [e] using eq)
    simp [B,card_image_of_injOn inj,Nat.mul_comm]
  have sub : B⊆range T := by
    intro u hu
    obtain ⟨⟨x,i⟩,m,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hi⟩ := mem_product.mp m
    have := bound x hx
    have := mem_range.mp hi
    apply mem_range.mpr
    change f x+i<T
    omega
  have fr : APFree k B := by
    intro a d terms
    have pick (j : ℕ) : ∃ x i : ℕ, j<k → x∈A ∧ i<2 ∧ f x+i=a+j*d := by
      by_cases hj : j<k
      · obtain ⟨⟨x,i⟩,m,eq⟩ := mem_image.mp (terms j hj)
        obtain ⟨hx,hi⟩ := mem_product.mp m
        exact ⟨x,i,fun _ => ⟨hx,mem_range.mp hi,eq⟩⟩
      · exact ⟨0,0,fun lt => (hj lt).elim⟩
    choose v i spec using pick
    have mid (j : ℕ) (hj : j+2<k) : v j+v (j+2)=2*v (j+1) := by
      obtain ⟨h₀,l₀,e₀⟩ := spec j (by omega)
      obtain ⟨h₁,l₁,e₁⟩ := spec (j+1) (by omega)
      obtain ⟨h₂,l₂,e₂⟩ := spec (j+2) hj
      simp only [Nat.add_mul,Nat.one_mul] at e₁ e₂
      exact far h₀ h₁ h₂ (by omega) (by omega)
    let slope := (v 1:ℤ)-(v 0:ℤ)
    have form (j : ℕ) (hj : j<k) : (v j:ℤ)=(v 0:ℤ)+(j:ℤ)*slope := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _|j
        · simp
        rcases j with _|j
        · simp [slope]
        have e : (v j:ℤ)+v (j+2)=2*v (j+1) := by exact_mod_cast mid j hj
        rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at e
        push_cast at e ⊢
        linarith
    have zero : slope=0 := by
      by_contra nz
      have contra := Erdos142DigitLines.affine_free (I:=range k) (by omega) cap v slope (v 0) nz
        (fun j hj => ⟨(spec j (mem_range.mp hj)).1,form j (mem_range.mp hj)⟩)
      exact Nat.one_ne_zero (contra 0 1 (by intro j hj; simpa using mem_range.mpr hj))
    have e : v 0=v 2 := by have := form 2 (by omega); rw [zero] at this; omega
    obtain ⟨_,h₀,e₀⟩ := spec 0 (by omega)
    obtain ⟨_,h₂,e₂⟩ := spec 2 (by omega)
    rw [←e] at e₂
    omega
  exact sz ▸ le_r sub fr

/-- Strict separation of the centers of distinct midpoint configurations
lets both neighboring sites be retained at every center. -/
theorem embed {A : Finset ℕ} {k N H : ℕ} (hk : 3≤k) (fit : A⊆range N) (cap : APFree k A)
    (h : ℕ→ℝ) (box : ∀x∈A, 0≤h x ∧ h x≤H)
    (separate : ∀x∈A,∀y∈A,∀z∈A,
      (x+z<2*y → 4≤2*((2*y:ℕ):ℝ)-2*((x+z:ℕ):ℝ)+2*h y-h x-h z) ∧
      (2*y<x+z → 4≤2*((x+z:ℕ):ℝ)-2*((2*y:ℕ):ℝ)+h x+h z-2*h y)) :
    2*A.card≤r k (2*N+H) := by
  classical
  let f := center h
  have far {x y z : ℕ} (hx : x∈A) (hy : y∈A) (hz : z∈A)
      (one : f x+f z≤2*f y+2) (two : 2*f y≤f x+f z+2) : x+z=2*y := by
    have info (a : ℕ) (ha : a∈A) :
        (f a:ℝ)≤2*a+h a ∧ 2*a+h a<f a+1 := by
      dsimp [f,center]
      push_cast
      exact ⟨by linarith [Nat.floor_le (box a ha).1],by linarith [Nat.lt_floor_add_one (h a)]⟩
    obtain ⟨xl,xu⟩ := info x hx
    obtain ⟨yl,yu⟩ := info y hy
    obtain ⟨zl,zu⟩ := info z hz
    have l : (f x:ℝ)+f z≤2*f y+2 := by exact_mod_cast one
    have r : 2*(f y:ℝ)≤f x+f z+2 := by exact_mod_cast two
    have eq : x+z=2*y := by
      rcases lt_trichotomy (x+z) (2*y) with lt|eq|gt
      · have bad := (separate x hx y hy z hz).1 lt
        push_cast at bad
        linarith
      · exact eq
      · have bad := (separate x hx y hy z hz).2 gt
        push_cast at bad
        linarith
    exact eq
  apply embed_centers hk cap f _ @far
  intro x hx
  have bound : ⌊h x⌋₊≤H := by simpa using Nat.floor_mono (box x hx).2
  have := mem_range.mp (fit hx)
  change 2*x+⌊h x⌋₊+1<2*N+H
  omega

/-- An infeasible finite set of inequalities on a compact convex set of
payoff vectors has a probability certificate with negative mean payoff. -/
theorem separate {T : Type*} [Fintype T] (R : Set (T→ℝ)) (nonempty : R.Nonempty)
    (compact : IsCompact R) (convex : Convex ℝ R)
    (miss : ∀v∈R, ∃t, v t<0) :
    ∃w : T→ℝ, (∀t, 0≤w t) ∧ ∑t,w t=1 ∧ ∀v∈R, ∑t,w t*v t<0 := by
  classical
  let C := ProperCone.positive ℝ (T→ℝ)
  have dis : Disjoint R (C:Set (T→ℝ)) := by
    apply Set.disjoint_left.mpr
    intro v hv hC
    obtain ⟨t,ht⟩ := miss _ hv
    exact ht.not_ge ((ProperCone.mem_positive.mp hC) t)
  obtain ⟨f,positive,negative⟩ := C.hyperplane_separation convex compact dis
  let a (t : T) := f (Pi.single t 1)
  have ap (t : T) : 0≤a t := positive _ (ProperCone.mem_positive.mpr (by
    classical
    intro i
    simp [Pi.single_apply]
    split_ifs <;> norm_num))
  have dual (v : T→ℝ) : f v=∑t,a t*v t := by
    have ident : v=∑t, (v t) • (Pi.single t (1:ℝ)) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
    nth_rw 1 [ident]
    simp [a,map_sum,mul_comm]
  let Z := ∑t,a t
  have zp : 0<Z := by
    have nz : 0≤Z := sum_nonneg (fun i _ => ap i)
    by_contra! zero
    have eq : (∑i,a i)=0 := le_antisymm zero nz
    have all := (sum_eq_zero_iff_of_nonneg (fun i _ => ap i)).mp eq
    obtain ⟨v,hv⟩ := nonempty
    have no := negative _ hv
    rw [dual] at no
    simp [fun i => all i (mem_univ i)] at no
  refine ⟨fun i => a i/Z,fun i => div_nonneg (ap i) zp.le,?_,?_⟩
  · rw [←sum_div]; exact div_self zp.ne'
  · intro v hv
    have fact := negative v hv
    rw [dual] at fact
    calc
      _ = (∑i,a i*v i)/Z := by rw [sum_div]; apply sum_congr rfl; intro i _; ring
      _ < 0 := div_neg_of_neg_of_pos fact zp

/-- A nonconstant ordered input triple, indexed by the nonzero signed
difference between the sum of the endpoints and twice the middle site. -/
abbrev Triples (A : Finset ℕ) :=
  {v : A × A × A // v.1.val+v.2.2.val≠2*v.2.1.val}

def defect {A : Finset ℕ} (v : Triples A) : ℝ :=
  (v.val.1.val:ℝ)+v.val.2.2.val-2*v.val.2.1.val

def orientation {A : Finset ℕ} (v : Triples A) : ℝ :=
  if v.val.1.val+v.val.2.2.val<2*v.val.2.1.val then -1 else 1

def payoff {A : Finset ℕ} (K σ : ℝ) (h u : A→ℝ) (v : Triples A) : ℝ :=
  2*|defect v|-(4+σ)+orientation v*(h v.val.1+h v.val.2.2-2*h v.val.2.1)+
    K*(u v.val.1+u v.val.2.1+u v.val.2.2)

/-- Discarding sites whose individual charge exceeds a third of the margin
costs at most three times the total budget divided by the margin. -/
theorem budget_trim {A : Finset ℕ} {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (u : A→ℝ) (prob : u∈stdSimplex ℝ A) :
    ∃ B : Finset ℕ, ∃ sub : B⊆A, (A.card:ℝ)≤B.card+3*K/σ ∧
      ∀x (hx : x∈B), K*u ⟨x,sub hx⟩≤σ/3 := by
  classical
  let Bad := (univ : Finset A).filter (fun x => σ/3<K*u x)
  let B := A.filter (fun x => ∀hx : x∈A, K*u ⟨x,hx⟩≤σ/3)
  have cost : (Bad.card:ℝ)*(σ/3)≤K := by
    calc
      _ = ∑ _x∈Bad,σ/3 := by simp
      _ ≤ ∑ x∈Bad,K*u x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ ∑ x:A,K*u x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg kn (prob.1 x))
      _ = _ := by rw [←mul_sum,prob.2,mul_one]
  have lost : A.card≤B.card+Bad.card := by
    have sub : A ⊆ B ∪ Bad.image Subtype.val := by
      intro x hx
      by_cases small : K*u ⟨x,hx⟩≤σ/3
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,fun _ => small⟩)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge small⟩ : (⟨x,hx⟩:A)∈Bad))
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have lost' : (A.card:ℝ)≤B.card+Bad.card := by exact_mod_cast lost
  have save : (Bad.card:ℝ)≤3*K/σ := (le_div_iff₀ sp).mpr (by linarith only [cost])
  exact ⟨B,filter_subset ..,by linarith only [lost',save],fun _ hx=>(mem_filter.mp hx).2 _⟩

/-- Discard vertices which spend more than one third of the slack, leaving
a uniform deterministic signed margin on every remaining triple. -/
theorem payoff_trim {A : Finset ℕ} {H : ℕ} {K σ τ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (h u : A→ℝ) (hb : h∈Set.Icc 0 (fun _ => (H:ℝ))) (prob : u∈stdSimplex ℝ A)
    (good : ∀v, 0≤payoff K τ h u v) :
    ∃ B ⊆ A, ∃ lift : ℕ→ℝ, (A.card:ℝ)≤B.card+3*K/σ ∧
      (∀x∈B, 0≤lift x ∧ lift x≤H) ∧
      ∀x∈B,∀y∈B,∀z∈B, x+z≠2*y →
        0≤2*|(x:ℝ)+z-2*y|-(4+τ)+(if x+z<2*y then -1 else 1)*
          (lift x+lift z-2*lift y)+σ := by
  classical
  obtain ⟨B,bsub,lost,individual⟩ := budget_trim kn sp u prob
  let lift (x : ℕ) := if hx : x∈A then h ⟨x,hx⟩ else 0
  have bounds (x : ℕ) (hx : x∈B) : 0≤lift x ∧ lift x≤H := by
    simp only [lift, dite_eq_left (bsub hx)]
    exact ⟨hb.1 ⟨x,bsub hx⟩,hb.2 ⟨x,bsub hx⟩⟩
  have margin (x : ℕ) (hx : x∈B) (y : ℕ) (hy : y∈B) (z : ℕ) (hz : z∈B)
      (ne : x+z≠2*y) :
      0≤2*|(x:ℝ)+z-2*y|-(4+τ)+(if x+z<2*y then -1 else 1)*
        (lift x+lift z-2*lift y)+σ := by
    let v : Triples A := ⟨(⟨x,bsub hx⟩,⟨y,bsub hy⟩,⟨z,bsub hz⟩),ne⟩
    have g := good v
    simp only [payoff,orientation,defect,v,mul_add] at g
    have xh := individual x hx
    have yh := individual y hy
    have zh := individual z hz
    simp only [lift,dite_eq_left (bsub hx),dite_eq_left (bsub hy),dite_eq_left (bsub hz)]
    linarith
  exact ⟨B,bsub,lift,lost,bounds,margin⟩

private theorem payoff_embed {A : Finset ℕ} {k N H : ℕ} (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (h u : A→ℝ) (hb : h∈Set.Icc 0 (fun _ => (H:ℝ))) (prob : u∈stdSimplex ℝ A)
    (good : ∀v, 0≤payoff K σ h u v) :
    2*(A.card:ℝ) ≤ r k (2*N+H) + 6*K/σ := by
  obtain ⟨B,bsub,lift,lost,bounds,margin⟩ := payoff_trim kn sp h u hb prob good
  have bcap : APFree k B := fun a d terms => cap a d (fun j hj => bsub (terms j hj))
  have pack := embed hk (bsub.trans fit) bcap lift bounds (fun x hx y hy z hz => by
    constructor
    · intro lt
      have m := margin x hx y hy z hz lt.ne
      have lr : (x:ℝ)+z<2*y := by exact_mod_cast lt
      rw [ite_eq_left lt,abs_of_neg (sub_neg.mpr lr)] at m
      push_cast; linarith
    · intro gt
      have m := margin x hx y hy z hz gt.ne'
      have lr : 2*(y:ℝ)<x+z := by exact_mod_cast gt
      rw [ite_eq_right gt.not_gt,abs_of_pos (sub_pos.mpr lr)] at m
      push_cast; linarith)
  have pack' : 2*(B.card:ℝ)≤r k (2*N+H) := by exact_mod_cast pack
  simp only [div_eq_mul_inv] at lost ⊢
  linarith only [lost,pack']

/-- The probability separation argument only needs failure of simultaneous
nonnegative payoffs, so it also applies after alternative rounding. -/
theorem bad_distribution_of_infeasible {A : Finset ℕ} {H : ℕ} (ne : A.Nonempty)
    {K σ : ℝ} (missed : ∀ h u : A→ℝ, h∈Set.Icc 0 (fun _ => (H:ℝ)) →
      u∈stdSimplex ℝ A → ¬∀v, 0≤payoff K σ h u v) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀h:A→ℝ, h∈Set.Icc 0 (fun _ => (H:ℝ)) →
      ∀u:A→ℝ, u∈stdSimplex ℝ A → ∑t,w t*payoff K σ h u t<0 := by
  classical
  let box := Set.Icc (0:A→ℝ) (fun _ => (H:ℝ))
  let domain := box ×ˢ stdSimplex ℝ A
  let f (p : (A→ℝ)×(A→ℝ)) := fun t : Triples A => payoff K σ p.1 p.2 t
  have dn : domain.Nonempty := by
    obtain ⟨a,ha⟩ := ne
    exact ⟨(0,Pi.single ⟨a,ha⟩ 1),⟨le_rfl,fun _ => Nat.cast_nonneg _⟩,single_mem_stdSimplex _ _⟩
  have dc : IsCompact domain := isCompact_Icc.prod (isCompact_stdSimplex ℝ A)
  have cv : Convex ℝ domain := (convex_Icc ..).prod (convex_stdSimplex ℝ A)
  have cont : Continuous f := by
    apply continuous_pi
    intro t
    dsimp only [f,payoff]
    fun_prop
  have fc : Convex ℝ (f '' domain) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨a•x+b•y,cv hx hy ha hb hab,?_⟩
    funext t
    simp only [f,payoff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(2*|defect t|-(4+σ))*hab
  have miss (v : Triples A→ℝ) (hv : v∈f '' domain) : ∃t,v t<0 := by
    obtain ⟨⟨h,u⟩,hu,rfl⟩ := hv
    by_contra! good
    exact missed h u hu.1 hu.2 good
  obtain ⟨w,wp,ws,wn⟩ := separate _ (dn.image f) (dc.image cont) fc miss
  exact ⟨w,wp,ws,fun h hh u hu => wn _ ⟨(h,u),⟨hh,hu⟩,rfl⟩⟩


/-- If the prescribed cardinality exceeds what doubling and padding can fit,
one probability measure simultaneously obstructs every admissible correction
and every allocation of the exceptional-site budget. -/
theorem bad_distribution {A : Finset ℕ} {k N H : ℕ} (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (bad : (r k (2*N+H):ℝ)+6*K/σ<2*A.card) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀h:A→ℝ, h∈Set.Icc 0 (fun _ => (H:ℝ)) →
      ∀u:A→ℝ, u∈stdSimplex ℝ A → ∑t,w t*payoff K σ h u t<0 := by
  apply bad_distribution_of_infeasible ne
  intro h u hb hu good
  exact bad.not_ge (payoff_embed hk fit cap kn sp h u hb hu good)

/-- Action of the signed endpoint-minus-midpoint measure on an observable. -/
def drift {A : Finset ℕ} (w : Triples A→ℝ) (g : A→ℝ) : ℝ :=
  ∑t, w t * (orientation t * (g t.val.1+g t.val.2.2-2*g t.val.2.1))

/-- Expected number of occurrences of a site, with multiplicities. -/
def load {A : Finset ℕ} (w : Triples A→ℝ) (a : A) : ℝ :=
  let u : A→ℝ := Pi.single a 1
  ∑t, w t * (u t.val.1+u t.val.2.1+u t.val.2.2)

def meanGap {A : Finset ℕ} (w : Triples A→ℝ) : ℝ := ∑t,w t*|defect t|

/-- Convert a probability certificate to a simultaneous absolute drift
and vertex load estimate for every bounded observable. -/
theorem witness_of_distribution {A : Finset ℕ} {H : ℕ} {K σ : ℝ}
    (dist : ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀h:A→ℝ, h∈Set.Icc 0 (fun _ => (H:ℝ)) →
      ∀u:A→ℝ, u∈stdSimplex ℝ A → ∑t,w t*payoff K σ h u t<0) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + H*|drift w g| + K*load w a < 4+σ := by
  classical
  obtain ⟨w,wp,ws,neg⟩ := dist
  refine ⟨w,wp,ws,?_⟩
  have test (g : A→ℝ) (gg : ∀x, g x∈Set.Icc 0 1) (a : A) :
      2*meanGap w+H*drift w g+K*load w a<4+σ := by
    let h := fun x => (H:ℝ)*g x
    have hb : h∈Set.Icc 0 (fun _ => (H:ℝ)) :=
      ⟨fun x => mul_nonneg (Nat.cast_nonneg _) (gg x).1,
       fun x => by simpa [h] using mul_le_mul_of_nonneg_left (gg x).2 (Nat.cast_nonneg H : (0:ℝ)≤H)⟩
    have b := neg _ hb _ (single_mem_stdSimplex ℝ a)
    have rewr : (∑t,w t*payoff K σ h (Pi.single a 1) t) =
        2*meanGap w+H*drift w g+K*load w a-(4+σ)*(∑t,w t) := by
      simp only [meanGap,drift,load,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      simp only [h,payoff]
      ring
    rw [rewr,ws,mul_one] at b
    linarith
  intro g gg a
  by_cases pos : 0≤drift w g
  · rw [abs_of_nonneg pos]
    exact test g gg a
  · let h := fun x => 1-g x
    have hb (x : A) : h x∈Set.Icc 0 1 := by
      obtain ⟨lo,hi⟩ := gg x
      exact ⟨sub_nonneg.mpr hi,sub_le_self _ lo⟩
    have flip : drift w h= -drift w g := by
      rw [drift,drift,←sum_neg_distrib]
      apply sum_congr rfl
      intro t _
      dsimp only [h]
      ring
    simpa only [abs_of_neg (lt_of_not_ge pos),flip] using test h hb a

/-- Every bounded observable and every single vertex obey a joint inequality
with the same probability measure. Complementing the observable makes the
signed drift appear in absolute value. -/
theorem witness {A : Finset ℕ} {k N H : ℕ} (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (bad : (r k (2*N+H):ℝ)+6*K/σ<2*A.card) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + H*|drift w g| + K*load w a < 4+σ := by
  exact witness_of_distribution (bad_distribution hk fit cap ne kn sp bad)

theorem signed_defect {A : Finset ℕ} (t : Triples A) :
    orientation t * defect t = |defect t| := by
  unfold orientation defect
  split_ifs with h
  · have hr : (t.val.1.val:ℝ)+t.val.2.2.val<2*t.val.2.1.val := by exact_mod_cast h
    rw [abs_of_neg (sub_neg.mpr hr)]
    ring
  · have hr : 2*(t.val.2.1.val:ℝ)≤t.val.1.val+t.val.2.2.val := by exact_mod_cast le_of_not_gt h
    rw [abs_of_nonneg (sub_nonneg.mpr hr),one_mul]

/-- The coordinate observable recovers the mean absolute midpoint defect. -/
theorem coordinate {A : Finset ℕ} (w : Triples A→ℝ) (n : ℝ) :
    drift w (fun x => (x.val:ℝ)/n)=meanGap w/n := by
  unfold drift meanGap
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  have hi := signed_defect t
  rw [←hi]
  unfold defect
  ring


/-- A fixed relative doubling loss forces a diffuse signed witness inside
*each* sufficiently large cap at the original length. The allowed displacement
is a fixed positive proportion of the interval at large lengths. -/
theorem near_max {A : Finset ℕ} {k N j : ℕ} (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) {ε σ : ℝ} (ep : 0<ε) (sp : 0<σ)
    (small : 2≤ε*(2:ℝ)^j)
    (large : (1-ε/4)*(r k N:ℝ)≤A.card)
    (loss : (r k (2*N):ℝ)≤2*(1-ε)*r k N) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + (N/3^j:ℕ)*|drift w g| +
          (σ*ε*r k N/12)*load w a < 4+σ := by
  let H := N/3^j
  let K := σ*ε*r k N/12
  have kn : 0≤K := by dsimp [K]; positivity
  have rp : 0<(r k N:ℝ) := by
    exact_mod_cast ne.card_pos.trans_le (le_r fit cap)
  have pack : (2:ℝ)^j*r k H≤r k N := by
    exact_mod_cast Erdos142Summatory.small_scale (N:=N) hk j
  have top : (r k (2*N+H):ℝ)≤r k (2*N)+r k H := by
    exact_mod_cast r_add_le k (2*N) H (by omega)
  have cost : 6*K/σ = ε*(r k N)/2 := by
    dsimp [K]; field_simp; ring
  apply witness hk fit cap ne kn sp
  rw [cost]
  nlinarith only [top,loss,large,rp,mul_pos ep rp,
    mul_le_mul_of_nonneg_left pack ep.le,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (r k H) : (0:ℝ)≤r k H)]

/-- Probability carried by triples whose midpoint defect has magnitude one. -/
def unitMass {A : Finset ℕ} (w : Triples A→ℝ) : ℝ :=
  ∑t, if |defect t|=1 then w t else 0

theorem integral_gap {A : Finset ℕ} (t : Triples A) :
    |defect t|=1 ∨ 2≤|defect t| := by
  have ne := t.property
  by_cases lt : t.val.1.val+t.val.2.2.val<2*t.val.2.1.val
  · have l : (t.val.1.val:ℝ)+t.val.2.2.val<2*t.val.2.1.val := by exact_mod_cast lt
    unfold defect
    rw [abs_of_neg (sub_neg.mpr l)]
    by_cases one : t.val.1.val+t.val.2.2.val+1=2*t.val.2.1.val
    · left
      have o : (t.val.1.val:ℝ)+t.val.2.2.val+1=2*t.val.2.1.val := by exact_mod_cast one
      linarith
    · right
      have z : t.val.1.val+t.val.2.2.val+2≤2*t.val.2.1.val := by omega
      have o : (t.val.1.val:ℝ)+t.val.2.2.val+2≤2*t.val.2.1.val := by exact_mod_cast z
      linarith
  · have h : 2*t.val.2.1.val<t.val.1.val+t.val.2.2.val := by omega
    have l : 2*(t.val.2.1.val:ℝ)<t.val.1.val+t.val.2.2.val := by exact_mod_cast h
    unfold defect
    rw [abs_of_pos (sub_pos.mpr l)]
    by_cases one : 2*t.val.2.1.val+1=t.val.1.val+t.val.2.2.val
    · left
      have o : 2*(t.val.2.1.val:ℝ)+1=t.val.1.val+t.val.2.2.val := by exact_mod_cast one
      linarith
    · right
      have z : 2*t.val.2.1.val+2≤t.val.1.val+t.val.2.2.val := by omega
      have o : 2*(t.val.2.1.val:ℝ)+2≤t.val.1.val+t.val.2.2.val := by exact_mod_cast z
      linarith

theorem unit_min {A : Finset ℕ} {w : Triples A→ℝ} (wp : ∀t,0≤w t) (ws : ∑t,w t=1) :
    2≤meanGap w+unitMass w := by
  classical
  unfold meanGap unitMass
  rw [←sum_add_distrib]
  calc
    _ = 2 * ∑t,w t := by rw [ws,mul_one]
    _ = ∑t,2*w t := mul_sum ..
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      split_ifs with eq
      · rw [eq,mul_one]; linarith
      · have z := (integral_gap t).resolve_left eq
        linarith only [mul_le_mul_of_nonneg_left z (wp t)]


/-- The linear drift on the original interval forces a definite fraction
of unit defects even when some larger defects occur. -/
theorem unit_obstruction {A : Finset ℕ} {N H : ℕ} (fit : A⊆range N)
    (ne : A.Nonempty) {K σ : ℝ} (kn : 0≤K) {w : Triples A→ℝ}
    (wp : ∀t,0≤w t) (ws : ∑t,w t=1)
    (test : ∀g:A→ℝ, (∀x, g x∈Set.Icc 0 1) → ∀a:A,
      2*meanGap w + H*|drift w g| + K*load w a < 4+σ) :
    2*(H:ℝ)/N-σ < (2+(H:ℝ)/N)*unitMass w := by
  classical
  obtain ⟨a,ha⟩ := ne
  have ap := mem_range.mp (fit ha)
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have g (x : A) : (x.val:ℝ)/N∈Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_one np).mpr
      (by exact_mod_cast (mem_range.mp (fit x.property)).le)⟩
  have z := test _ g ⟨a,ha⟩
  have p : 0≤meanGap w := sum_nonneg (fun t _ => mul_nonneg (wp t) (abs_nonneg _))
  rw [coordinate,abs_of_nonneg (div_nonneg p np.le)] at z
  have lp : 0≤load w ⟨a,ha⟩ := by
    apply sum_nonneg
    intro t _
    apply mul_nonneg (wp t)
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have h := mul_le_mul_of_nonneg_left (unit_min wp ws) (by positivity : 0≤2+(H:ℝ)/N)
  simp only [div_eq_mul_inv] at h z ⊢
  nlinarith only [h,z,mul_nonneg kn lp]

end Erdos142Deformation
