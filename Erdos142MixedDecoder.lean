import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Erdos142FourierPairs
import Erdos142BipartiteTransport

/-! A short list of predictors can calibrate a bounded collection of observations,
including observations computed from the current predictor. The row identity
separates the remaining quadratic and cubic errors in three-site constraints. -/

noncomputable section
namespace Erdos142MixedDecoder
open Finset

variable {V E : Type*}

def energy (S : Finset V) (f g : V → ℝ) : ℝ :=
  ∑ x ∈ S, (f x - g x)^2

def correlation (S : Finset V) (f g h : V → ℝ) : ℝ :=
  ∑ x ∈ S, (f x - g x) * h x

def update (g h : V → ℝ) (η : ℝ) (x : V) : ℝ :=
  min 1 (max 0 (g x + η * h x))

private theorem clip_dist (f a : ℝ) (hf : 0 ≤ f ∧ f ≤ 1) :
    (f - min 1 (max 0 a))^2 ≤ (f-a)^2 := by
  by_cases lo : a ≤ 0
  · rw [max_eq_left lo, min_eq_right (by norm_num : (0:ℝ) ≤ 1), sub_zero]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hf.1 lo, sq_nonneg a]
  · rw [max_eq_right (by linarith)]
    by_cases hi : a ≤ 1
    · rw [min_eq_right hi]
    · rw [min_eq_left (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ a-1)
        (by linarith [hf.2] : 0 ≤ a+1-2*f)]

theorem energy_step (S : Finset V) (f g h : V → ℝ) (η : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1)
    (hh : ∀ x ∈ S, |h x| ≤ 1) :
    energy S f (update g h η) ≤ energy S f g - 2*η*correlation S f g h
      + η^2*S.card := by
  have point (x) (hx : x ∈ S) :
      (f x - update g h η x)^2 ≤ (f x-g x)^2 - 2*η*((f x-g x)*h x) + η^2 := by
    have sq : (h x)^2 ≤ 1 := by
      rcases abs_le.mp (hh x hx) with ⟨l,u⟩
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-h x) (by linarith : 0 ≤ 1+h x)]
    have c := clip_dist (f x) (g x+η*h x) (hf x hx)
    change (f x - min 1 (max 0 (g x+η*h x)))^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg η)]
  calc
    energy S f (update g h η) ≤ ∑ x ∈ S, ((f x-g x)^2 - 2*η*((f x-g x)*h x) + η^2) :=
      sum_le_sum point
    _ = _ := by
      simp only [energy,correlation,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,
        nsmul_eq_mul]
      ring

/-- Each path is specified by one observation from the public menu per update. -/
inductive Reach (menu : (V → ℝ) → Set (V → ℝ)) (η : ℝ) : ℕ → (V → ℝ) → Prop
  | start : Reach menu η 0 (fun _ => 0)
  | step {i g h} : Reach menu η i g → h ∈ menu g → Reach menu η (i+1) (update g h η)

/-- Include both signs of an observation in the menu to calibrate its absolute error.
The bound on the number of updates is independent of the menu and the site count. -/
theorem calibrate (S : Finset V) (nonempty : S.Nonempty) (f : V → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1)
    (menu : (V → ℝ) → Set (V → ℝ)) (bounded : ∀ g, ∀ h ∈ menu g, ∀ x ∈ S, |h x| ≤ 1)
    (η : ℝ) (pos : 0 < η) (T : ℕ) (time : 1 < (T:ℝ)*η^2) :
    ∃ i ≤ T, ∃ g, Reach menu η i g ∧
      ∀ h ∈ menu g, correlation S f g h ≤ η*S.card := by
  classical
  by_contra! no
  have start : energy S f (fun _ => 0) ≤ S.card := by
    calc
      energy S f (fun _ => 0) ≤ ∑ _x ∈ S, (1:ℝ) := by
        apply sum_le_sum
        intro x hx
        rcases hf x hx with ⟨lo,hi⟩
        simp only [sub_zero]
        nlinarith [mul_nonneg lo (by linarith : 0 ≤ 1-f x)]
      _ = _ := by simp
  have run (i : ℕ) (hi : i ≤ T) :
      ∃ g, Reach menu η i g ∧ energy S f g ≤ S.card-(i:ℝ)*η^2*S.card := by
    induction i with
    | zero => exact ⟨_,Reach.start,by simpa using start⟩
    | succ i ih =>
      obtain ⟨g,hg,budget⟩ := ih (by omega)
      obtain ⟨h,hm,hcorr⟩ := no i (by omega) g hg
      have drop := energy_step S f g h η hf (bounded g h hm)
      have cost := mul_le_mul_of_nonneg_left hcorr.le (by linarith : 0 ≤ 2*η)
      exact ⟨_,Reach.step hg hm,by push_cast; nlinarith⟩
  obtain ⟨g,_,last⟩ := run T le_rfl
  have en : 0 ≤ energy S f g := sum_nonneg (fun _x _ => sq_nonneg _)
  have sc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr nonempty
  nlinarith [mul_lt_mul_of_pos_right time sc]

section Block
variable {B Ω : Type*}

def mean (K : B → Finset Ω) (p h : B → Ω → ℝ) (b : B) : ℝ :=
  ∑ s ∈ K b, p b s * h b s

def Law (I : Finset B) (K : B → Finset Ω) (p : B → Ω → ℝ) : Prop :=
  ∀ b ∈ I, (∀ s ∈ K b, 0 < p b s) ∧ ∑ s ∈ K b, p b s = 1

def reweight (K : B → Finset Ω) (p h : B → Ω → ℝ) (η : ℝ) (b : B) (s : Ω) : ℝ :=
  p b s * (1+η*h b s) / (1+η*mean K p h b)

private theorem mean_bound (I : Finset B) (K : B → Finset Ω) (p h : B → Ω → ℝ)
    (prob : Law I K p) (bound : ∀ b ∈ I, ∀ s ∈ K b, |h b s| ≤ 1)
    (b : B) (hb : b ∈ I) : |mean K p h b| ≤ 1 := calc
  |mean K p h b| ≤ ∑ s ∈ K b, |p b s*h b s| := abs_sum_le_sum_abs ..
  _ ≤ ∑ s ∈ K b, p b s := by
    apply sum_le_sum
    intro s hs
    rw [abs_mul,abs_of_pos ((prob b hb).1 s hs)]
    exact mul_le_of_le_one_right ((prob b hb).1 s hs).le (bound b hb s hs)
  _ = 1 := (prob b hb).2

private theorem factor_pos {η u : ℝ} (hη : 0 ≤ η ∧ η ≤ 1/2) (hu : |u| ≤ 1) :
    0 < 1+η*u := by
  have := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hη.1
  linarith

theorem law_reweight (I : Finset B) (K : B → Finset Ω) (p h : B → Ω → ℝ)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1/2) (prob : Law I K p)
    (bound : ∀ b ∈ I, ∀ s ∈ K b, |h b s| ≤ 1) :
    Law I K (reweight K p h η) := by
  intro b hb
  have hp := prob b hb
  have den := factor_pos hη (mean_bound I K p h prob bound b hb)
  refine ⟨fun s hs => div_pos (mul_pos (hp.1 s hs) (factor_pos hη (bound b hb s hs))) den,?_⟩
  simp only [reweight,←sum_div]
  apply (div_eq_one_iff_eq den.ne').mpr
  calc
    ∑ s ∈ K b, p b s*(1+η*h b s) = ∑ s ∈ K b, (p b s+η*(p b s*h b s)) := by
      apply sum_congr rfl; intros; ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,hp.2]; rfl

private theorem log_score {η u : ℝ} (hη : 0 ≤ η ∧ η ≤ 1/2) (hu : |u| ≤ 1) :
    η*u-2*η^2 ≤ Real.log (1+η*u) := by
  have pos := factor_pos hη hu
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hη.1
  have usq : u^2 ≤ 1 := by
    rcases abs_le.mp hu with ⟨a,b⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by linarith : 0 ≤ 1+u)]
  have inv : (1+η*u)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ pos]
    linarith
  have approx : η*u-(η*u)^2*(1+η*u)⁻¹ = 1-(1+η*u)⁻¹ := by
    field_simp; ring
  have upper := mul_le_mul_of_nonneg_left inv (sq_nonneg (η*u))
  have usq' := mul_le_mul_of_nonneg_left usq (sq_nonneg η)
  have logbound := Real.one_sub_inv_le_log_of_pos pos
  rw [←approx] at logbound
  nlinarith

/-- Each block is a full joint state, such as a progression-free subset of
one edge in a matching. This update works for different state spaces per block. -/
theorem block_step (I : Finset B) (K : B → Finset Ω) (p h : B → Ω → ℝ)
    (target : B → Ω) (valid : ∀ b ∈ I, target b ∈ K b)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1/2) (prob : Law I K p)
    (bound : ∀ b ∈ I, ∀ s ∈ K b, |h b s| ≤ 1) :
    η*(∑ b ∈ I, (h b (target b)-mean K p h b)) - 2*η^2*I.card ≤
      (∑ b ∈ I, Real.log (reweight K p h η b (target b))) -
      ∑ b ∈ I, Real.log (p b (target b)) := by
  have point (b) (hb : b∈I) :
      η*(h b (target b)-mean K p h b)-2*η^2 ≤
        Real.log (reweight K p h η b (target b))-Real.log (p b (target b)) := by
    have hp := (prob b hb).1 _ (valid b hb)
    have pu := factor_pos hη (bound b hb _ (valid b hb))
    have pv := factor_pos hη (mean_bound I K p h prob bound b hb)
    rw [reweight,Real.log_div (mul_pos hp pu).ne' pv.ne',Real.log_mul hp.ne' pu.ne']
    linarith [log_score hη (bound b hb _ (valid b hb)), Real.log_le_sub_one_of_pos pv]
  have total := sum_le_sum point
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at total ⊢
  linarith

inductive BlockReach (K : B → Finset Ω) (menu : (B → Ω → ℝ) → Set (B → Ω → ℝ))
    (initial : B → Ω → ℝ) (η : ℝ) : ℕ → (B → Ω → ℝ) → Prop
  | start : BlockReach K menu initial η 0 initial
  | step {i p h} : BlockReach K menu initial η i p → h ∈ menu p →
      BlockReach K menu initial η (i+1) (reweight K p h η)

/-- The unknown block states can be calibrated by enumerating paths in a
public finite menu, starting from any positive product law. -/
theorem block_calibrate (I : Finset B) (K : B → Finset Ω) (initial : B → Ω → ℝ)
    (validLaw : Law I K initial) (target : B → Ω) (valid : ∀ b ∈ I, target b ∈ K b)
    (menu : (B → Ω → ℝ) → Set (B → Ω → ℝ))
    (bounded : ∀ p, ∀ h ∈ menu p, ∀ b ∈ I, ∀ s ∈ K b, |h b s| ≤ 1)
    (η : ℝ) (hp : 0 < η) (small : η ≤ 1/2) (T : ℕ)
    (time : -(∑ b ∈ I, Real.log (initial b (target b))) < (T:ℝ)*η^2*I.card) :
    ∃ i ≤ T, ∃ p, BlockReach K menu initial η i p ∧ Law I K p ∧
      ∀ h ∈ menu p, (∑ b ∈ I, (h b (target b)-mean K p h b)) ≤ 3*η*I.card := by
  classical
  by_contra! no
  let score (p : B → Ω → ℝ) := ∑ b ∈ I, Real.log (p b (target b))
  have path (i : ℕ) (hi : i ≤ T) :
      ∃ p, BlockReach K menu initial η i p ∧ Law I K p ∧
        score initial+(i:ℝ)*η^2*I.card ≤ score p := by
    induction i with
    | zero => exact ⟨initial,BlockReach.start,validLaw,by simp⟩
    | succ i ih =>
      obtain ⟨p,reach,law,old⟩ := ih (by omega)
      obtain ⟨h,hm,improve⟩ := no i (by omega) p reach law
      have gain := block_step I K p h target valid η ⟨hp.le,small⟩ law (bounded p h hm)
      have step := mul_le_mul_of_nonneg_left improve.le hp.le
      refine ⟨_,BlockReach.step reach hm,law_reweight I K p h η ⟨hp.le,small⟩ law
        (bounded p h hm),?_⟩
      change _ ≤ score _ - score _ at gain
      push_cast
      nlinarith
  obtain ⟨p,_,law,endScore⟩ := path T le_rfl
  have finalBound : score p ≤ 0 := by
    apply sum_nonpos
    intro b hb
    have hb' := valid b hb
    have upper := single_le_sum (s:=K b) (f:=p b) (fun s hs => ((law b hb).1 s hs).le) hb'
    rw [(law b hb).2] at upper
    exact Real.log_nonpos ((law b hb).1 _ hb').le upper
  change -(score initial) < _ at time
  linarith

end Block

/-- Each row has three slots. A row using just two distinct prediction blocks
can use a dummy third slot with predicted value one and error zero. -/
def rows (R : Finset E) (x y z : E → ℝ) : ℝ := ∑ e ∈ R, x e * y e * z e

def first (R : Finset E) (g h i d f j : E → ℝ) : ℝ :=
  rows R d h i + rows R g f i + rows R g h j

def second (R : Finset E) (g h i d f j : E → ℝ) : ℝ :=
  rows R d f i + rows R d h j + rows R g f j

theorem expand (R : Finset E) (g h i d f j : E → ℝ) :
    rows R (g+d) (h+f) (i+j) = rows R g h i + first R g h i d f j
      + second R g h i d f j + rows R d f j := by
  simp only [rows,first,second,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  ring

/-- A progression-free target and calibrated first-order error force the
remaining positive rounding cost into quadratic or cubic cross-block errors. -/
theorem nonlinear_witness (R : Finset E) (g h i d f j : E → ℝ) (err : ℝ)
    (target : rows R (g+d) (h+f) (i+j) = 0)
    (calibrated : |first R g h i d f j| ≤ err) :
    rows R g h i - err ≤ |second R g h i d f j| + |rows R d f j| := by
  have eq := expand R g h i d f j
  rw [target] at eq
  linarith [(abs_le.mp calibrated).1,neg_abs_le (second R g h i d f j),
    neg_abs_le (rows R d f j)]

section Transport
open Erdos142FourierPairs ZMod
variable {q : ℕ} [NeZero q]

/-- A Fourier difference controls its sum discrepancy after every common blur,
restricted to any target set. All measures use counting normalization. -/
theorem blurred_cut (A B H T : Finset (ZMod q)) {θ : ℝ}
    (close : ∀ k, ‖dft (indicator A-indicator B) k‖ ≤ θ) :
    ((∑ t ∈ T, (pairCount A H t:ℝ))-(∑ t ∈ T, (pairCount B H t:ℝ)))^2
      ≤ T.card * (θ^2 * H.card) := by
  classical
  let F := conv (indicator A-indicator B) (indicator H)
  have val (t) : F t=(pairCount A H t:ℂ)-(pairCount B H t:ℂ) := by
    trans conv (indicator A) (indicator H) t - conv (indicator B) (indicator H) t
    · simp only [F,conv,Pi.sub_apply,sub_mul,sum_sub_distrib]
    · rw [conv_indicator,conv_indicator]
  have sq (t) : ((pairCount A H t:ℝ)-(pairCount B H t:ℝ))^2=‖F t‖^2 := by
    rw [val]
    exact_mod_cast (sq_abs ((pairCount A H t:ℝ)-(pairCount B H t:ℝ))).symm
  have e := energy_conv_le (g:=indicator H) close
  rw [energy_indicator] at e
  have upper : (∑ t ∈ T, ‖F t‖^2) ≤ Erdos142FourierPairs.energy F :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun t _ _ => sq_nonneg _)
  rw [←sum_sub_distrib]
  exact (sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun t=>(pairCount A H t:ℝ)-(pairCount B H t:ℝ))).trans
    (mul_le_mul_of_nonneg_left (by simpa only [sq] using upper.trans e) (Nat.cast_nonneg _))

omit [NeZero q] in
private theorem sum_pairCount (A H T : Finset (ZMod q)) :
    (∑ t ∈ T, pairCount A H t) = ∑ a ∈ A, (H.filter fun h=>a+h∈T).card := by
  classical
  have bij (a : ZMod q) :
      (T.filter fun t=>t-a∈H).card=(H.filter fun h=>a+h∈T).card := by
    apply card_bij (fun t _=>t-a)
    · intro t ht
      obtain ⟨ht,hh⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hh,by simpa [add_comm] using ht⟩
    · intro x _ y _ eq
      exact sub_left_injective eq
    · intro h hh
      obtain ⟨hh,ht⟩ := mem_filter.mp hh
      exact ⟨h+a,mem_filter.mpr ⟨by simpa [add_comm] using ht,by simpa using hh⟩,by simp⟩
  simp only [pairCount,Finset.card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simpa only [Finset.card_eq_sum_ones,sum_filter] using bij a

/-- Fourier-flat disjoint populations admit almost complete matchings after
any common difference-set blur. The two populations can have unequal size. -/
theorem offset_matching (A B H : Finset (ZMod q)) (nonempty : H.Nonempty) {θ : ℝ}
    (close : ∀ k, ‖dft (indicator A-indicator B) k‖ ≤ θ)
    (m : ℕ) (budget : (q:ℝ)*θ^2 ≤ (m:ℝ)^2*H.card) :
    ∃ C : Finset A, ∃ f : C ↪ B, A.card ≤ C.card+m ∧
      ∀ x:C, ∃ h∈H, ∃ j∈H, (x.val.val:ZMod q)+h=(f x).val+j := by
  classical
  let allowed (x:A) : Finset B := univ.filter fun y=>∃ h∈H, ∃ j∈H, x.val+h=y.val+j
  have hall (W : Finset A) : W.card ≤ (W.biUnion allowed).card+m := by
    let U : Finset (ZMod q) := W.image Subtype.val
    let T := (U ×ˢ H).image (fun p=>p.1+p.2)
    let Y := W.biUnion allowed
    let Z : Finset (ZMod q) := Y.image Subtype.val
    have cu : U.card=W.card := card_image_of_injective _ Subtype.val_injective
    have cz : Z.card=Y.card := card_image_of_injective _ Subtype.val_injective
    have incl : U ⊆ A := by
      intro u hu; obtain ⟨x,_,rfl⟩ := mem_image.mp hu; exact x.property
    have full (u) (hu : u∈U) : (H.filter (fun h=>u+h∈T))=H := by
      apply filter_true_of_mem
      exact fun h hh=>mem_image.mpr ⟨(u,h),mem_product.mpr ⟨hu,hh⟩,rfl⟩
    have lower : W.card*H.card ≤ ∑ t∈T, pairCount A H t := by
      rw [sum_pairCount,←cu]
      calc
        U.card*H.card = ∑ u∈U,(H.filter (fun h=>u+h∈T)).card := by
          rw [sum_congr rfl (fun u hu=>congrArg Finset.card (full u hu))]
          simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (by simp)
    have iz : Z⊆B := by
      intro z hz; obtain ⟨x,_,rfl⟩ := mem_image.mp hz; exact x.property
    have support (b) (hb : b∈B) (hz : b∉Z) : (H.filter (fun h=>b+h∈T)).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,ht⟩ := mem_filter.mp hj
      obtain ⟨⟨u,h⟩,huh,eq⟩ := mem_image.mp ht
      obtain ⟨hu,hh⟩ := mem_product.mp huh
      obtain ⟨x,hx,eqx⟩ := mem_image.mp hu
      apply hz
      refine mem_image.mpr ⟨⟨b,hb⟩,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
        ⟨mem_univ _,h,hh,j,hj,?_⟩⟩,rfl⟩
      simpa [eqx] using eq
    have upper : (∑ t∈T,pairCount B H t) ≤ Y.card*H.card := by
      rw [sum_pairCount,←cz,←sum_subset iz (fun b hb hz=>support b hb hz)]
      simpa using sum_le_sum (s:=Z) (fun b _=>card_filter_le H (fun h=>b+h∈T))
    have lo : (W.card:ℝ)*H.card ≤ ∑ t∈T,(pairCount A H t:ℝ) := by exact_mod_cast lower
    have hi : (∑ t∈T,(pairCount B H t:ℝ)) ≤ (Y.card:ℝ)*H.card := by exact_mod_cast upper
    have cut := blurred_cut A B H T close
    have tcard : (T.card:ℝ)≤q := by exact_mod_cast (card_le_univ T).trans_eq (by simp)
    have pos : (0:ℝ)<H.card := by exact_mod_cast card_pos.mpr nonempty
    have cap := mul_le_mul_of_nonneg_right tcard (mul_nonneg (sq_nonneg θ) pos.le)
    have cap' := mul_le_mul_of_nonneg_right budget pos.le
    have absolute : (∑ t∈T,(pairCount A H t:ℝ))-(∑ t∈T,(pairCount B H t:ℝ)) ≤ (m:ℝ)*H.card := by
      have sqb : ((∑ t∈T,(pairCount A H t:ℝ))-(∑ t∈T,(pairCount B H t:ℝ)))^2 ≤ ((m:ℝ)*H.card)^2 := by
        nlinarith only [cut,cap,cap']
      exact le_of_sq_le_sq sqb (mul_nonneg (Nat.cast_nonneg _) pos.le)
    have ans : (W.card:ℝ) ≤ Y.card+m :=
      (le_of_mul_le_mul_right · pos) (by nlinarith only [lo,hi,absolute])
    exact_mod_cast ans
  obtain ⟨C,f,size,hit⟩ := Erdos142BipartiteTransport.hall_deficit allowed m (fun W=>by
    convert hall W using 1
    congr 2
    ext y
    simp only [mem_biUnion])
  exact ⟨C,f,by simpa using size,fun x=>(mem_filter.mp (hit x)).2⟩

end Transport

end Erdos142MixedDecoder
