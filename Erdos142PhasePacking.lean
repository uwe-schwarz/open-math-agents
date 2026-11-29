import Erdos142GeneralPacking
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Packing translated parts of an extremal set using separated phase labels. -/

namespace Erdos142PhasePacking
open Erdos142General Finset Filter

/-- A phase in scaled coordinates lies close to label j, modulo 4m. -/
def Near (m : ℕ) (x : ℝ) (j : ℕ) (r : ℝ) : Prop :=
  ∃ z : ℤ, |x-(j:ℝ)-(4*m:ℝ)*z|<r

private theorem near_add {m j : ℕ} {x y : ℝ}
    (hx : Near m x 0 (1/10)) (hy : Near m y j (1/10)) :
    Near m (x+y) j (1/5) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [abs_lt] at ha hb ⊢
  push_cast
  norm_num at ha
  constructor <;> linarith

private theorem grid_eq {m a b : ℕ} (ha : a<4*m) (hb : b<4*m) {z : ℤ}
    (hz : |(a:ℝ)-b+(4*m:ℝ)*z|<1) : a=b := by
  have h : |(a:ℤ)-b+(4*m:ℤ)*z|<(1:ℤ) := by exact_mod_cast hz
  rw [abs_lt] at h
  have eq : (a:ℤ)+(4*m:ℤ)*z = b := by omega
  have e := congrArg (fun t : ℤ => t % (4*m:ℤ)) eq
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)] at e
  exact_mod_cast e

private theorem near_unique {m a b : ℕ} {x : ℝ} (ha : a<m) (hb : b<m)
    (hx : Near m x a (1/5)) (hy : Near m x b (1/5)) : a=b := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  apply grid_eq (m:=m) (by omega) (by omega) (z:=z-w)
  rw [abs_lt] at hz hw ⊢
  push_cast
  constructor <;> linarith

private theorem near_mid {m a b c : ℕ} {x y w : ℝ} (ha : a<m) (hb : b<m) (hc : c<m)
    (hx : Near m x a (1/5)) (hy : Near m y b (1/5)) (hw : Near m w c (1/5))
    (eq : x+w=y+y) : a+c=b+b := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨t,ht⟩ := hw
  apply grid_eq (m:=m) (by omega) (by omega) (z:=u+t-v-v)
  rw [abs_lt] at hu hv ht ⊢
  push_cast
  constructor <;> linarith

/-- Every coordinate of the label word lies on an ordinary affine line. -/
private theorem word_linear {k : ℕ} (w : ℕ → ℕ)
    (hw : ∀j, j+2<k → w j+w (j+2)=w (j+1)+w (j+1)) {j : ℕ} (hj : j<k) :
    (w j:ℤ)=w 0+(j:ℤ)*((w 1:ℤ)-w 0) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|j
    · simp
    · simp
    · have eq : (w j:ℤ)+w (j+2)=w (j+1)+w (j+1) := by exact_mod_cast hw j hj
      rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at eq
      push_cast at eq ⊢
      linarith

private theorem word_constant {k : ℕ} (hk : 2≤k) {J : Finset ℕ} (fr : APFree k J)
    (w : ℕ→ℕ) (inJ : ∀ j<k,w j∈J)
    (hw : ∀j, j+2<k → w j+w (j+2)=w (j+1)+w (j+1)) :
    ∀ j<k,w j=w 0 := by
  have lin := fun j (hj : j<k) => word_linear w hw hj
  have eq : w 1=w 0 := by
    by_cases inc : w 0≤w 1
    · have hd := fr (w 0) (w 1-w 0) (by
        intro j hj
        have h : w 0+j*(w 1-w 0)=w j := by
          zify [inc]
          exact (lin j hj).symm
        simpa only [h] using inJ j hj)
      omega
    · have dec : w 1≤w 0 := by omega
      have last := lin (k-1) (by omega)
      have hd := fr (w (k-1)) (w 0-w 1) (by
        intro j hj
        have hprev := lin (k-1-j) (by omega)
        have e : ((k-1-j:ℕ):ℤ)=(k-1:ℕ)- (j:ℤ) := by omega
        have h : w (k-1)+j*(w 0-w 1)=w (k-1-j) := by
          zify [dec]
          rw [e] at hprev
          linarith
        simpa only [h] using inJ (k-1-j) (by omega))
      omega
  intro j hj
  have h := lin j hj
  simp [eq] at h
  exact h

/-- A grid label set is admissible if every k-term affine word in it is
constant. Coordinates of a word satisfy the midpoint equations. -/
def Admissible (k : ℕ) {d : ℕ} (Q : Finset (Fin d → ℕ)) : Prop :=
  ∀ w : ℕ → Fin d → ℕ, (∀j<k,w j∈Q) →
    (∀j, j+2<k → ∀i, w j i+w (j+2) i=w (j+1) i+w (j+1) i) →
      ∀j<k,w j=w 0

/-- Pack translations of a small phase box indexed by any admissible
grid set. The phases and centers have been multiplied by 4m. -/
theorem phase_pack {k N H m d : ℕ} (hk : 3≤k) {A : Finset ℕ}
    (hA : A ⊆ range N) (freeA : APFree k A) (Q : Finset (Fin d→ℕ))
    (digit : ∀ z∈Q, ∀i, z i<m) (freeQ : Admissible k Q)
    (θ b : Fin d → ℝ) (core : ∀x∈A,∀ i, Near m (θ i*x-b i) 0 (1/10))
    (offset : (Fin d → ℕ) → ℕ) (bound : ∀ z∈Q,offset z≤H)
    (hits : ∀ z∈Q, ∀i, Near m (θ i*offset z) (z i) (1/10)) :
    Q.card*A.card ≤ r k (N+H) := by
  classical
  let pack (v : (Fin d → ℕ) × ℕ) := v.2+offset v.1
  let U := (Q ×ˢ A).image pack
  have loc {z x} (hz : z∈Q) (hx : x∈A) (i : Fin d) :
      Near m (θ i*(pack (z,x))-b i) (z i) (1/5) := by
    have h := near_add (core x hx i) (hits z hz i)
    convert h using 1
    simp only [pack,Nat.cast_add]
    ring
  have disjoint : Set.InjOn pack (↑(Q ×ˢ A) : Set _) := by
    rintro ⟨z,x⟩ hv ⟨w,y⟩ hw eq
    obtain ⟨hz,hx⟩ := mem_product.mp hv
    obtain ⟨hw,hy⟩ := mem_product.mp hw
    have same : z=w := funext fun i => near_unique (digit _ hz i) (digit _ hw i)
      (loc hz hx i) (by rw [eq]; exact loc hw hy i)
    subst w
    exact Prod.ext rfl (Nat.add_right_cancel eq)
  have sub : U ⊆ range (N+H) := by
    intro u hu
    obtain ⟨⟨z,x⟩,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hz,hx⟩ := mem_product.mp hv
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (mem_range.mp (hA hx)) (bound z hz))
  have free : APFree k U := by
    intro a h prog
    have wit (j : ℕ) : ∃ z : Fin d → ℕ, ∃ x : ℕ, j<k → z∈Q ∧ x∈A ∧ pack (z,x)=a+j*h := by
      by_cases hj : j<k
      · obtain ⟨⟨z,x⟩,hv,eq⟩ := mem_image.mp (prog j hj)
        exact ⟨z,x,fun _ => ⟨(mem_product.mp hv).1,(mem_product.mp hv).2,eq⟩⟩
      · exact ⟨0,0,fun hh => (hj hh).elim⟩
    choose z x hz using wit
    have label (j) (hj : j<k) (i : Fin d) : Near m (θ i*(a+j*h:ℕ)-b i) (z j i) (1/5) := by
      rw [←(hz j hj).2.2]
      exact loc (hz j hj).1 (hz j hj).2.1 i
    have same (j) (hj : j<k) : z j=z 0 := by
      apply freeQ z (fun l hl => (hz l hl).1) _ j hj
      intro l hl i
      apply near_mid (digit _ (hz l (by omega)).1 i) (digit _ (hz (l+1) (by omega)).1 i)
        (digit _ (hz (l+2) hl).1 i) (label l (by omega) i) (label (l+1) (by omega) i)
        (label (l+2) hl i)
      push_cast
      ring
    apply freeA (x 0) h
    intro j hj
    have h0 := (hz 0 (by omega)).2.2
    have h1 := (hz j hj).2.2
    simp only [pack,same j hj,Nat.zero_mul,add_zero] at h0 h1
    have ex : x 0+j*h=x j := by omega
    simpa only [ex] using (hz j hj).2.1
  have sz : U.card=Q.card*A.card := by
    rw [show U=(Q ×ˢ A).image pack from rfl,card_image_of_injOn disjoint,card_product]
  rw [←sz]
  exact le_r sub free

/-- An extremal one-dimensional set provides an admissible product of labels. -/
theorem product_admissible {k d : ℕ} (hk : 2≤k) {J : Finset ℕ} (hJ : APFree k J) :
    Admissible k (Fintype.piFinset (fun _ : Fin d => J)) := by
  intro w hw step j hj
  funext i
  exact word_constant hk hJ (fun l => w l i) (fun l hl => Fintype.mem_piFinset.mp (hw l hl) i)
    (fun l hl => step l hl i) j hj

/-- Original, unscaled phases within radius 1/(40m) of a given center. -/
noncomputable def phaseBox {d : ℕ} (A : Finset ℕ) (m : ℕ) (θ b : Fin d→ℝ) : Finset ℕ := by
  classical
  exact A.filter (fun x => ∀i, ‖((θ i*x-b i : ℝ) : UnitAddCircle)‖ < 1/(40*m))

private theorem scaled_near {m j : ℕ} (hm : 0<m) {x : ℝ}
    (h : ‖((x-j/(4*m):ℝ):UnitAddCircle)‖<1/(40*m)) : Near m (4*m*x) j (1/10) := by
  let v : ℝ := x-j/(4*m)
  refine ⟨round v,?_⟩
  have hM : 0<(4*m:ℝ) := by positivity
  have h40 : 0<(40*m:ℝ) := by positivity
  rw [UnitAddCircle.norm_eq] at h
  change |v-(round v:ℝ)| < _ at h
  have e : (4*m*x:ℝ)-j-4*m*(round v:ℝ) = (4*m:ℝ)*(v-(round v:ℝ)) := by
    dsimp only [v]
    field_simp
  rw [e,abs_mul,abs_of_pos hM]
  have hh := (lt_div_iff₀ h40).mp h
  linarith

/-- A dense torus orbit supplies a shift bound H depending only on the phases
and label set. It works for every interval length and every box center. -/
theorem dense_pack {k m d : ℕ} (hk : 3≤k) (hm : 0<m) (Q : Finset (Fin d→ℕ))
    (digit : ∀z∈Q,∀i,z i<m) (freeQ : Admissible k Q) (θ : Fin d→ℝ)
    (dense : DenseRange (fun n : ℕ => fun i : Fin d => n • (θ i : UnitAddCircle))) :
    ∃ H : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → APFree k A →
      ∀ b : Fin d→ℝ, Q.card*(phaseBox A m θ b).card ≤ r k N+r k H := by
  classical
  have hit (z : Fin d→ℕ) : ∃ n : ℕ, ∀i, Near m ((4*m*θ i)*n) (z i) (1/10) := by
    let target : Fin d → UnitAddCircle := fun i => (((z i:ℝ)/(4*m):ℝ):UnitAddCircle)
    have pos : 0<(1/(40*m):ℝ) := by positivity
    obtain ⟨n,close⟩ := dense.exists_dist_lt target pos
    refine ⟨n,fun i => ?_⟩
    have hi := (dist_le_pi_dist target _ i).trans_lt close
    rw [dist_comm,dist_eq_norm] at hi
    have cast : (n • (θ i : UnitAddCircle)) = ((θ i*n:ℝ):UnitAddCircle) := by
      rw [mul_comm,←nsmul_eq_mul,AddCircle.coe_nsmul]
    rw [cast] at hi
    change ‖((θ i*n:ℝ):UnitAddCircle)-(((z i:ℝ)/(4*m):ℝ):UnitAddCircle)‖ < _ at hi
    rw [←QuotientAddGroup.mk_sub] at hi
    simpa only [mul_assoc] using scaled_near hm hi
  choose offset hits using hit
  refine ⟨Q.sup offset,?_⟩
  intro N A sub free b
  let B := phaseBox A m θ b
  have setsub : B ⊆ A := filter_subset _ _
  have boxloc : ∀x∈B,∀i, Near m ((4*m*θ i)*x-4*m*b i) 0 (1/10) := by
    intro x hx i
    have h := (mem_filter.mp hx).2 i
    have hh := scaled_near (j:=0) hm (x:=θ i*x-b i) (by simpa using h)
    convert hh using 1; ring
  apply (phase_pack hk (setsub.trans sub) (fun a t ha => free a t (fun j hj => setsub (ha j hj)))
    Q digit freeQ (fun i => 4*m*θ i) (fun i => 4*m*b i) boxloc offset
    (fun z hz => le_sup (f:=offset) hz) (fun z _ => hits z)).trans
  exact r_add_le _ _ _ (by omega)

/-- Product phases with a dense orbit give a bound with denominator rₖ(m)^d
for every center simultaneously. -/
theorem dense_product {k m d : ℕ} (hk : 3≤k) (hm : 0<m) (θ : Fin d→ℝ)
    (dense : DenseRange (fun n : ℕ => fun i : Fin d => n • (θ i : UnitAddCircle))) :
    ∃ H : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → APFree k A →
      ∀ b : Fin d→ℝ, (r k m)^d*(phaseBox A m θ b).card ≤ r k N+r k H := by
  obtain ⟨J,sub,free,size⟩ := r_spec (by omega : 0<k) m
  have h := dense_pack hk hm (Fintype.piFinset (fun _ : Fin d => J))
    (fun z hz i => mem_range.mp (sub (Fintype.mem_piFinset.mp hz i)))
    (product_admissible (by omega) free) θ dense
  simpa only [Fintype.card_piFinset_const,size] using h

private theorem sphere_admissible {k d m t : ℕ} (hk : 3≤k) :
    Admissible k (Behrend.sphere d m t) := by
  intro w hw step
  have consecutive (j : ℕ) (hj : j+2<k) : w j=w (j+1) :=
    Behrend.threeAPFree_sphere (hw j (by omega)) (hw (j+1) (by omega)) (hw (j+2) hj)
      (funext (step j hj))
  intro j hj
  funext i
  let wi := fun t => w t i
  have l := word_linear wi (fun z hz => step z hz i) hj
  have e : wi 0=wi 1 := congrFun (consecutive 0 (by omega)) i
  change wi j=wi 0
  simpa [←e] using l

/-- A single high-dimensional sphere improves the label count to
m^d/(d(m−1)^2+1), avoiding an exponential loss in the label density. -/
theorem dense_sphere {k m d : ℕ} (hk : 3≤k) (hm : 0<m) (θ : Fin d→ℝ)
    (dense : DenseRange (fun n : ℕ => fun i : Fin d => n • (θ i : UnitAddCircle))) :
    ∃ H : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → APFree k A →
      ∀ b : Fin d→ℝ, (m^d:ℕ)*(phaseBox A m θ b).card ≤
        (d*(m-1)^2+1)*(r k N+r k H) := by
  obtain ⟨t,_,large⟩ := Behrend.exists_large_sphere_aux d m
  obtain ⟨H,h⟩ := dense_pack hk hm (Behrend.sphere d m t)
    (fun z hz => Behrend.mem_box.mp (Behrend.sphere_subset_box hz))
    (sphere_admissible hk) θ dense
  refine ⟨H,fun N A sub free b => ?_⟩
  have hn : m^d ≤ (d*(m-1)^2+1)*(Behrend.sphere d m t).card := by
    have e := (div_le_iff₀ (by positivity)).mp large
    rw [mul_comm] at e
    exact_mod_cast e
  calc
    _ ≤ ((d*(m-1)^2+1)*(Behrend.sphere d m t).card)*(phaseBox A m θ b).card :=
      Nat.mul_le_mul_right _ hn
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (h N A sub free b)

/-- A fixed irrational phase satisfies the dense-orbit condition on the
circle, so the finite bound applies uniformly to all centers and intervals. -/
theorem irrational_phase {k m : ℕ} (hk : 3≤k) (hm : 0<m) {θ : ℝ} (hθ : Irrational θ) :
    ∃ H : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → APFree k A →
      ∀ b : ℝ, r k m*(phaseBox A m (fun _ : Fin 1 => θ) (fun _ => b)).card ≤ r k N+r k H := by
  have hd : DenseRange (fun n : ℕ => n • (θ : UnitAddCircle)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hθ))
  have hd' : DenseRange (fun n : ℕ => fun _ : Fin 1 => n • (θ : UnitAddCircle)) := by
    apply Metric.denseRange_iff.mpr
    intro v e he
    obtain ⟨s,hs⟩ := hd.exists_dist_lt (v 0) he
    refine ⟨s,(dist_pi_lt_iff he).mpr ?_⟩
    intro i
    fin_cases i
    exact hs
  obtain ⟨H,h⟩ := dense_product hk hm (fun _ : Fin 1 => θ) hd'
  exact ⟨H,fun N A sub free b => by simpa using h N A sub free (fun _ => b)⟩

/-- At a fixed irrational phase, along every sequence of lengths the
fraction of an extremizer in the arc has limsup at most 1/rₖ(m). -/
theorem irrational_phase_eventually {k m : ℕ} (hk : 3≤k) (hm : 0<m) {θ : ℝ}
    (hθ : Irrational θ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A⊆range N → APFree k A → ∀ b : ℝ,
      (r k m:ℝ)*(phaseBox A m (fun _ : Fin 1 => θ) (fun _ => b)).card ≤ (1+ε)*r k N := by
  obtain ⟨H,h⟩ := irrational_phase hk hm hθ
  have grow : Tendsto (fun N => (r k N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (r_tendsto k hk)
  filter_upwards [grow.eventually_ge_atTop ((r k H:ℝ)/ε)] with N hN
  intro A sub free b
  have finite := h N A sub free b
  have realBound : (r k m:ℝ)*(phaseBox A m (fun _ : Fin 1 => θ) (fun _ => b)).card ≤
      (r k N:ℝ)+r k H := by exact_mod_cast finite
  have := (div_le_iff₀ he).mp hN
  linarith

/-- A union of geometric cells forbidding mixed k-term progressions occupies
at most the reciprocal size of any exponent-two subgroup on whose cosets
each cell is injective. Alternating between two points gives every length. -/
theorem two_torsion_limit {G ι : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk : 2≤k) (S : Finset G) (H : AddSubgroup G) [Fintype H]
    (two : ∀ v∈H,v+v=0) (label : G→ι)
    (thin : ∀ x∈S, ∀ y∈S, y-x∈H → label x=label y → x=y)
    (nomix : ∀ a b : G, (∀j<k,a+j • b∈S) → ∀j<k,label (a+j • b)=label a) :
    S.card*Fintype.card H ≤ Fintype.card G := by
  let add : S × H → G := fun v => v.1.val+v.2.val
  have inj : Function.Injective add := by
    rintro ⟨x,h⟩ ⟨y,t⟩ eq
    change (x.val:G)+h.val=y.val+t.val at eq
    let b := y.val-x.val
    have eb : b=h.val-t.val := by dsimp [b]; rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using eq.symm
    have hb : b∈H := eb ▸ H.sub_mem h.property t.property
    have ha : x.val+b=y.val := by dsimp [b]; abel
    have hr : y.val+b=x.val := by rw [←ha,add_assoc,two b hb,add_zero]
    have alt (j : ℕ) : x.val+j • b=x.val ∨ x.val+j • b=y.val := by
      induction j with
      | zero => simp
      | succ j ih =>
        rcases ih with left|right
        · exact Or.inr (by rw [succ_nsmul,←add_assoc,left,ha])
        · exact Or.inl (by rw [succ_nsmul,←add_assoc,right,hr])
    have allj (j : ℕ) (_ : j<k) : x.val+j • b∈S := by
      rcases alt j with e|e
      · rw [e]; exact x.property
      · rw [e]; exact y.property
    have labels := nomix x.val b allj 1 (by omega)
    simp only [one_smul,ha] at labels
    have e := thin _ x.property _ y.property hb labels.symm
    exact Prod.ext (Subtype.ext e) (Subtype.ext (add_left_cancel (e ▸ eq)))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective add inj

/-- Distance of the jth multiple of a real phase to the nearest integer. -/
noncomputable def phaseDistance (j : ℕ) (θ : ℝ) : ℝ := |(j:ℝ)*θ-round ((j:ℝ)*θ)|

private theorem positive_mesh {σ τ : ℝ} (hs : 0<σ) (ht : 0≤τ) (ht1 : τ≤1) :
    ∃ n : ℕ, (n:ℝ)*σ≤1 ∧ |(n:ℝ)*σ-τ|<σ := by
  let n := ⌊τ/σ⌋₊
  have le : (n:ℝ)*σ≤τ := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht hs.le))
  have lt := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (τ/σ))
  exact ⟨n,le.trans ht1,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- An effective Dirichlet net. This only queries the first 40m multiples
of a phase and hence also applies to a phase varying with the interval. -/
theorem mesh_hits {m H : ℕ} (hm : 0<m) (θ : ℝ)
    (separated : ∀j,0<j → j≤40*m → (40*m:ℝ)≤H*phaseDistance j θ)
    {l : ℕ} (hl : l<m) : ∃ s : ℕ, s≤H ∧ Near m ((4*m*θ)*s) l (1/10) := by
  obtain ⟨j,hj,hq,small⟩ := Real.exists_nat_abs_mul_sub_round_le θ
    (show 0<40*m by omega)
  let z : ℤ := round ((j:ℝ)*θ)
  let v : ℝ := (j:ℝ)*θ-z
  have sep := separated j hj hq
  change (40*m:ℝ)≤H*|v| at sep
  have δpos : 0 < |v| := by
    by_contra! h
    have eq : |v|=0 := le_antisymm h (abs_nonneg v)
    rw [eq,mul_zero] at sep
    have : (0:ℝ)<m := by exact_mod_cast hm
    linarith
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  have upper : |v| < 1/(40*m) := by
    have h₁ : (0:ℝ)<40*m := by positivity
    have h₂ : (0:ℝ)<40*m+1 := by positivity
    have bound : |v|≤1/(40*(m:ℝ)+1) := by simpa [v,z] using small
    exact bound.trans_lt ((one_div_lt_one_div_of_lt h₁ (by linarith)))
  let τ : ℝ := (l:ℝ)/(4*m)
  have τpos : 0≤τ := by dsimp [τ]; positivity
  have τone : τ≤1 := (div_le_one (by positivity)).mpr (by
    have h : (l:ℝ)<m := by exact_mod_cast hl
    linarith)
  have limit {n : ℕ} (w : (n:ℝ)*|v|≤1) : j*n≤H := by
    have h := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg j)
    have hj' : (j:ℝ)≤40*m := by exact_mod_cast hq
    have e : ((j*n:ℕ):ℝ)*|v| ≤ H*|v| := by push_cast; linarith
    exact_mod_cast (le_of_mul_le_mul_right e δpos)
  have scale {n s : ℕ} {w : ℤ} (es : s=j*n)
      (nearby : |θ*s-τ-w|<1/(40*m)) : Near m ((4*m*θ)*s) l (1/10) := by
    refine ⟨w,?_⟩
    have e : (4*m*θ:ℝ)*s-l-4*m*(w:ℝ)=(4*m:ℝ)*(θ*s-τ-w) := by
      dsimp [τ]; field_simp
    rw [e,abs_mul,abs_of_pos (by positivity)]
    have b := (lt_div_iff₀ (by positivity : (0:ℝ)<40*m)).mp nearby
    linarith
  by_cases sign : 0≤v
  · obtain ⟨n,w,hh⟩ := positive_mesh δpos τpos τone
    refine ⟨j*n,limit w,scale rfl (w:=(n:ℤ)*z) ?_⟩
    have e : θ*(j*n:ℕ)-τ-((n:ℤ)*z:ℤ)=(n:ℝ)*|v|-τ := by
      rw [abs_of_nonneg sign]; dsimp [v]; push_cast; ring
    rw [e]
    exact hh.trans upper
  · obtain ⟨n,w,hh⟩ := positive_mesh δpos (sub_nonneg.mpr τone) (show 1-τ≤1 by linarith)
    refine ⟨j*n,limit w,scale rfl (w:=(n:ℤ)*z-1) ?_⟩
    have e : θ*(j*n:ℕ)-τ-(((n:ℤ)*z-1):ℤ) = -((n:ℝ)*|v|-(1-τ)) := by
      rw [abs_of_neg (lt_of_not_ge sign)]; dsimp [v]; push_cast; ring
    rw [e,abs_neg]
    exact hh.trans upper

/-- Uniform finite comparison, without any irrationality assumption.
Violation of the inequality gives a resonance among the first 40m harmonics. -/
theorem effective_phase {k m H N : ℕ} (hk : 3≤k) (hm : 0<m) (θ b : ℝ)
    (separated : ∀j,0<j → j≤40*m → (40*m:ℝ)≤H*phaseDistance j θ)
    (A : Finset ℕ) (sub : A⊆range N) (free : APFree k A) :
    r k m*(phaseBox A m (fun _ : Fin 1 => θ) (fun _ => b)).card ≤ r k (N+H) := by
  classical
  obtain ⟨J,js,jf,sz⟩ := r_spec (by omega : 0<k) m
  let Q := Fintype.piFinset (fun _ : Fin 1 => J)
  let B := phaseBox A m (fun _ : Fin 1 => θ) (fun _ => b)
  have digit (z) (hz : z∈Q) (i : Fin 1) : z i<m := mem_range.mp (js (Fintype.mem_piFinset.mp hz i))
  have get (z : Fin 1→ℕ) : ∃s, z∈Q → s≤H ∧ ∀i,Near m ((4*m*θ)*s) (z i) (1/10) := by
    by_cases h : z∈Q
    · obtain ⟨s,hs,ha⟩ := mesh_hits hm θ separated (digit z h 0)
      exact ⟨s,fun _ => ⟨hs,fun i => by fin_cases i; exact ha⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose off ho using get
  have bs : B⊆A := filter_subset _ _
  have near (x) (hx : x∈B) (i : Fin 1) : Near m ((4*m*θ)*x-4*m*b) 0 (1/10) := by
    have h := (mem_filter.mp hx).2 i
    have hh := scaled_near (j:=0) hm (x:=θ*x-b) (by simpa using h)
    convert hh using 1; ring
  have h := phase_pack hk (bs.trans sub) (fun a d p => free a d (fun j hj => bs (p j hj)))
    Q digit (product_admissible (by omega) jf) (fun _ => 4*m*θ) (fun _ => 4*m*b)
    near off (fun z hz => (ho z hz).1) (fun z hz => (ho z hz).2)
  simpa [Q,sz,B] using h

end Erdos142PhasePacking
