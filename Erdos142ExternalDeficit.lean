import Erdos142BohrSpectral
import Erdos142FoldTransfer
import Erdos142AffineComparison

/-! Signed Fourier mass outside any prescribed pool of modes for which a
sampled cyclic cap matches distinct endpoint and midpoint references. -/
noncomputable section
namespace Erdos142ExternalDeficit
open Finset ZMod Erdos142FourierPairs Erdos142BohrSpectral Erdos142General
open scoped Classical
variable {p : ℕ} [NeZero p]

def coeff (A : Finset (ZMod p)) (ξ : ZMod p) := dft (indicator A) ξ

def mass (A D : Finset (ZMod p)) : ℕ := ∑v∈D,pairCount A A (2*v)

def score (A D : Finset (ZMod p)) (ξ : ZMod p) : ℝ :=
  ((coeff A ξ)^2*coeff D (-(2*ξ))).re

theorem signed_identity (A D : Finset (ZMod p)) :
    (∑ξ,score A D ξ)=(p:ℝ)*mass A D := by
  have f := sample_formula D (conv (indicator A) (indicator A))
  have s : sample D (conv (indicator A) (indicator A))=(mass A D:ℂ) := by
    simp only [sample,mass,conv_indicator,Nat.cast_sum]
  rw [s] at f
  have r := congrArg Complex.re f.symm
  simpa only [score,coeff,sq,dft_conv,Complex.re_sum,←Complex.ofReal_natCast,
    ←Complex.ofReal_mul,Complex.ofReal_re] using r

omit [NeZero p] in
theorem mass_cap (A D : Finset (ZMod p)) (sub : D⊆A) (free : Folds.Free 3 A) : mass A D≤D.card := by
  apply (sum_le_sum (s:=D) (f:=fun v=>pairCount A A (2*v)) (g:=fun _ => 1) ?_).trans_eq (by simp)
  intro v hv
  apply (card_le_card (t:={v}) ?_).trans (by simp)
  intro x hx
  obtain ⟨left,right⟩ := mem_filter.mp hx
  have z := free x (v-x) (fun j h => by
    interval_cases j
    · simpa using left
    · simpa using sub hv
    · simpa [show x+2*(v-x)=2*v-x by ring] using right)
  exact mem_singleton.mpr (sub_eq_zero.mp z).symm

def pool (K : Finset (ZMod p)) (D : Finset (ZMod p)) (u : ℝ) : Finset (ZMod p) :=
  K∪univ.filter (fun ξ=>u<‖coeff D (-(2*ξ))‖)

theorem energy_coeff (A : Finset (ZMod p)) : (∑ξ,‖coeff A ξ‖^2)=(p:ℝ)*A.card := by
  exact (energy_dft (indicator A)).trans (congrArg ((p:ℝ)*·) (energy_indicator A))

/-- The contribution of the reference outside the enlarged pool has absolute
sum at most u p |T₀|, regardless of the number or shape of its tags. -/
theorem tail (K T₀ T₁ : Finset (ZMod p)) {u : ℝ} (hu : 0≤u) :
    (∑ξ∈univ\pool K T₁ u,|score T₀ T₁ ξ|)≤u*p*T₀.card := by
  let B := univ\pool K T₁ u
  have bound (ξ) (h : ξ∈B) : |score T₀ T₁ ξ|≤u*‖coeff T₀ ξ‖^2 := by
    have low : ‖coeff T₁ (-(2*ξ))‖≤u := le_of_not_gt (fun hi=>(mem_sdiff.mp h).2
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_pow,mul_comm]; exact mul_le_mul_of_nonneg_right low (sq_nonneg _)
  apply (sum_le_sum bound).trans
  rw [←mul_sum,mul_assoc,←energy_coeff]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _=>sq_nonneg _)) hu

private theorem cubic_error {a b c d : ℂ} {E U V : ℝ} (en : 0≤E) (au : ‖a‖≤U) (bu : ‖b‖≤U)
    (cv : ‖c‖≤V) (ab : ‖a-b‖≤E) (cd : ‖c-d‖≤E) :
    ‖a^2*c-b^2*d‖≤E*(2*U*V+U^2) := by
  have ur := (norm_nonneg _).trans au
  have vr := (norm_nonneg _).trans cv
  rw [show a^2*c-b^2*d=(a-b)*(a+b)*c+b^2*(c-d) by ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_pow]
  have plus := (norm_add_le a b).trans (add_le_add au bu)
  have p1 := mul_le_mul (mul_le_mul ab plus (norm_nonneg _) en) cv (norm_nonneg _) (mul_nonneg en (by linarith))
  have p2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) bu 2) cd (norm_nonneg _) (sq_nonneg U)
  linarith only [p1,p2]

/-- A two-mask comparison. The exact term p ρ³ mass(T₀,T₁) retains the
full benefit of a narrow midpoint reference; geometric losses are explicit.
The residual is the signed cubic contribution of the sampled endpoint and
midpoint sets on all frequencies outside the reference pool. -/
theorem signed_external (A D T₀ T₁ K : Finset (ZMod p)) {ρ E U V u : ℝ}
    (ρn : 0≤ρ) (hn : 0≤E) (un : 0≤u) (sub : D⊆A) (cap : Folds.Free 3 A)
    (a0 : ∀ξ,‖coeff A ξ‖≤U) (t0 : ∀ξ,‖(ρ:ℂ)*coeff T₀ ξ‖≤U) (a1 : ∀ξ,‖coeff D ξ‖≤V)
    (x0 : ∀ξ∈pool K T₁ u,‖coeff A ξ-(ρ:ℂ)*coeff T₀ ξ‖≤E)
    (x1 : ∀ξ∈pool K T₁ u,‖coeff D (-(2*ξ))-(ρ:ℂ)*coeff T₁ (-(2*ξ))‖≤E) :
    (∑ξ∈univ\pool K T₁ u,score A D ξ)≤(p:ℝ)*D.card-
      ρ^3*((p:ℝ)*mass T₀ T₁-u*p*T₀.card)+(pool K T₁ u).card*E*(2*U*V+U^2) := by
  let P := pool K T₁ u
  have er (ξ) (hξ : ξ∈P) : ρ^3*score T₀ T₁ ξ-score A D ξ≤ E*(2*U*V+U^2) := by
    have b := cubic_error hn (a0 ξ) (t0 ξ) (a1 (-(2*ξ))) (x0 ξ hξ) (x1 ξ hξ)
    rw [norm_sub_rev] at b
    have r := (Complex.re_le_norm _).trans b
    have form : ((ρ:ℂ)*coeff T₀ ξ)^2*((ρ:ℂ)*coeff T₁ (-(2*ξ)))=
      ((ρ^3:ℝ):ℂ)*(coeff T₀ ξ^2*coeff T₁ (-(2*ξ))) := by push_cast; ring
    simpa only [form,Complex.sub_re,Complex.re_ofReal_mul,score] using r
  have all := sum_sdiff (subset_univ P) (f:=score A D)
  have ref := sum_sdiff (subset_univ P) (f:=score T₀ T₁)
  rw [signed_identity] at all ref
  have residual := (sum_le_sum (s:=univ\P) (fun ξ _=>le_abs_self (score T₀ T₁ ξ))).trans (tail K T₀ T₁ un)
  have error := sum_le_sum er
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at error
  have size := mul_le_mul_of_nonneg_left (show (mass A D:ℝ)≤D.card by exact_mod_cast mass_cap A D sub cap)
    (Nat.cast_nonneg p : (0:ℝ)≤p)
  have cut := mul_le_mul_of_nonneg_left (show (p:ℝ)*mass T₀ T₁-u*p*T₀.card≤∑ξ∈P,score T₀ T₁ ξ by linarith)
    (pow_nonneg ρn 3)
  change (∑ξ∈univ\P,score A D ξ)≤_+P.card*E*(2*U*V+U^2)
  linarith only [all,error,cut,size]

/-- An exterior midpoint cutoff is paid against endpoint energy p |A|. -/
theorem external_cost (A D P : Finset (ZMod p)) {s : ℝ} (sn : 0≤ s)
    (cut : ∀ξ∉P,‖coeff D (-(2*ξ))‖≤ s) :
    -(s*p*A.card)≤∑ξ∈univ\P,score A D ξ := by
  have hb (ξ) (h : ξ∈univ\P) : -(s*‖coeff A ξ‖^2)≤ score A D ξ := by
    have hh := cut ξ (mem_sdiff.mp h).2
    have b := Complex.abs_re_le_norm (coeff A ξ^2*coeff D (-(2*ξ)))
    rw [norm_mul,norm_pow] at b
    have n := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖coeff A ξ‖)
    dsimp [score]; nlinarith [neg_abs_le (coeff A ξ^2*coeff D (-(2*ξ))).re]
  have small := sum_le_sum hb
  rw [sum_neg_distrib,←mul_sum] at small
  have u := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ (univ\P))
    (f:=fun ξ=>‖coeff A ξ‖^2) (fun _ _ _=>sq_nonneg _)) sn
  rw [energy_coeff] at u
  linarith


/-- A finite tail-support budget for the enlarged pool. -/
theorem pool_added_cost (K D : Finset (ZMod p)) {u : ℝ} (hu : 0≤u)
    (inj : Function.Injective (fun ξ : ZMod p=> -(2*ξ))) :
    ((pool K D u\K).card:ℝ)*u^2≤p*D.card := by
  let C := pool K D u\K
  have each (ξ) (inC : ξ∈C) : u^2≤‖coeff D (-(2*ξ))‖^2 := by
    obtain ⟨hit,no⟩ := mem_sdiff.mp inC
    exact pow_le_pow_left₀ hu ((mem_filter.mp ((mem_union.mp hit).resolve_left no)).2.le) _
  have small := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at small
  have im := sum_image (s:=C) (f:=fun η=>‖coeff D η‖^2) inj.injOn
  rw [←im] at small
  rw [←energy_coeff]
  exact small.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _))

omit [NeZero p] in
/-- A matched-tag rectangle in the reference. In each tag the broad endpoint
core V is reflected into U₀ about every narrow midpoint in U₁. Distinct tags
may have arbitrary additional cross-progressions. -/
theorem tag_rectangle {ι : Type*} (J : Finset ι) (U₀ U₁ V : Finset (ZMod p))
    (f : ι→ZMod p→ZMod p) (sub : V⊆U₀)
    (inj₀ : Set.InjOn (fun z : ι×ZMod p=>f z.1 z.2) ↑(J ×ˢ U₀))
    (inj₁ : Set.InjOn (fun z : ι×ZMod p=>f z.1 z.2) ↑(J ×ˢ U₁))
    (affine : ∀i∈J,∀y∈U₁,∀x∈V,2*f i y-f i x=f i (2*y-x))
    (reflected : ∀y∈U₁,∀x∈V,2*y-x∈U₀) :
    J.card*U₁.card*V.card ≤ mass (Erdos142AffineComparison.tagged J f U₀)
      (Erdos142AffineComparison.tagged J f U₁) := by
  let T := Erdos142AffineComparison.tagged J f U₀
  have incl (i) (hi : i∈J) (x) (hx : x∈U₀) : f i x∈T :=
    mem_image.mpr ⟨(i,x),mem_product.mpr ⟨hi,hx⟩,rfl⟩
  have each (i) (hi : i∈J) (y) (hy : y∈U₁) : V.card≤pairCount T T (2*f i y) := by
    apply card_le_card_of_injOn (f i)
    · intro x hx
      exact mem_filter.mpr ⟨incl _ hi _ (sub hx),affine i hi y hy x hx ▸ incl _ hi _ (reflected y hy x hx)⟩
    · intro a ha b hb same
      have e : (i,a)=(i,b) := inj₀ (mem_product.mpr ⟨hi,sub ha⟩) (mem_product.mpr ⟨hi,sub hb⟩) same
      exact congrArg Prod.snd e
  change _≤ mass T _
  rw [mass,Erdos142AffineComparison.tagged,sum_image (fun _ ha _ hb eq=>inj₁ ha hb eq),sum_product]
  have count := sum_le_sum (s:=J) (fun i hi=>sum_le_sum (s:=U₁) (fun y hy=>each i hi y hy))
  simpa [Nat.mul_assoc] using count

/-- A reference containing a c-fraction of all endpoint/midpoint pairs forces
an exterior bias of order c times the original source density after midpoint
normalization. The endpoint and midpoint guard volumes cancel. -/
theorem fresh (A D T₀ T₁ K : Finset (ZMod p)) {ρ E U V u c : ℝ}
    (ρn : 0≤ρ) (hn : 0≤E) (un : 0≤u) (cn : 0≤c) (sub : D⊆A) (cap : Folds.Free 3 A)
    (a0 : ∀ξ,‖coeff A ξ‖≤U) (t0 : ∀ξ,‖(ρ:ℂ)*coeff T₀ ξ‖≤U) (a1 : ∀ξ,‖coeff D ξ‖≤V)
    (x0 : ∀ξ∈pool K T₁ u,‖coeff A ξ-(ρ:ℂ)*coeff T₀ ξ‖≤E)
    (x1 : ∀ξ∈pool K T₁ u,‖coeff D (-(2*ξ))-(ρ:ℂ)*coeff T₁ (-(2*ξ))‖≤E)
    (size : (A.card:ℝ)≤2*ρ*T₀.card) (reference : c*T₀.card*T₁.card≤ mass T₀ T₁)
    (budget : (p:ℝ)*D.card+ρ^3*u*p*T₀.card+(pool K T₁ u).card*E*(2*U*V+U^2)<
      3/4*(p:ℝ)*ρ^3*c*T₀.card*T₁.card) :
    ∃ξ∉pool K T₁ u,c*ρ^2*T₁.card/8<‖coeff D (-(2*ξ))‖ := by
  by_contra! no
  let s := c*ρ^2*T₁.card/8
  have s0 : 0≤ s := by dsimp [s]; positivity
  have low := external_cost A D (pool K T₁ u) s0 no
  have upper := signed_external A D T₀ T₁ K ρn hn un sub cap a0 t0 a1 x0 x1
  have baseline := mul_le_mul_of_nonneg_left reference (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg ρn 3))
  have lower := mul_le_mul_of_nonneg_left size (mul_nonneg s0 (Nat.cast_nonneg p))
  dsimp only [s] at lower low
  nlinarith only [upper,low,budget,baseline,lower]

end Erdos142ExternalDeficit
