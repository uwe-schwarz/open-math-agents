import Erdos142HolderLift

/-! # Density normalization and the midpoint deficit on finite neighborhoods -/

noncomputable section
namespace Erdos142LocalUnbalancing
open Finset Erdos142Unbalancing Erdos142Bohr Erdos142HolderLift
variable {q : ℕ} [NeZero q]

def balanced (A B : Finset (ZMod q)) (α : ℝ) (x : ZMod q) : ℝ := ind A x/α-ind B x

private theorem ind_pair (A B : Finset (ZMod q)) (φ : ZMod q → ZMod q) :
    ∑y,ind A y*ind B (φ y) = ((A.filter fun y => φ y∈B).card:ℝ) := by
  classical
  calc
    _ = ∑ y : ZMod q, if y∈A ∧ φ y∈B then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases ha : y∈A <;> by_cases hb : φ y∈B <;> simp [ind,ha,hb]
    _ = _ := by rw [sum_boole]; congr 2; ext; simp

theorem corr_ind (A B : Finset (ZMod q)) (t : ZMod q) :
    corr (ind A) (ind B) t = ((A.filter fun y => y-t∈B).card:ℝ) := ind_pair A B _

theorem conv_ind (A B : Finset (ZMod q)) (t : ZMod q) :
    rconv (ind A) (ind B) t = ((A.filter fun y => t-y∈B).card:ℝ) := ind_pair A B _

omit [NeZero q] in
private theorem overlap (S B E : Finset (ZMod q)) (φ : ZMod q → ZMod q)
    (hinj : Function.Injective φ) (h : ∀x∈S,φ x∈E) :
    (S.card:ℝ) - (E \ B).card ≤ ((S.filter (fun y => φ y∈B)).card:ℝ) := by
  classical
  let H := S.filter fun x => φ x∉B
  have Hsub : H.image φ ⊆ E \ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xs,hn⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨h x xs,hn⟩
  have bound := card_le_card Hsub
  rw [card_image_of_injective _ hinj] at bound
  have part := card_filter_add_card_filter_not (s:=S) (fun x => φ x∈B)
  have hh : (H.card:ℝ)≤(E \ B).card := by exact_mod_cast bound
  have hp : ((S.filter fun x => φ x∈B).card:ℝ) + H.card = S.card := by exact_mod_cast part
  linarith

private theorem corr_flip (f g : ZMod q → ℝ) (x : ZMod q) : corr g f x = corr f g (-x) := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y : ZMod q => g y*f (y-x))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,sub_neg_eq_add]
  simp_rw [mul_comm]

private theorem conv_comm_real (f g : ZMod q → ℝ) (t : ZMod q) : rconv f g t = rconv g f t := by
  unfold rconv
  rw [← Equiv.sum_comp (Equiv.subLeft t) (fun y : ZMod q => f y*g (t-y))]
  simp only [Equiv.subLeft_apply,sub_sub_cancel]
  simp_rw [mul_comm]

theorem corr_bal (A B : Finset (ZMod q)) (α : ℝ) (t : ZMod q) :
    corr (balanced A B α) (balanced A B α) t =
      corr (ind A) (ind A) t/α^2 - corr (ind A) (ind B) t/α -
        corr (ind A) (ind B) (-t)/α + corr (ind B) (ind B) t := by
  rw [← corr_flip (ind A) (ind B) t]
  simp only [balanced,corr,sum_div,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

theorem conv_bal (A B : Finset (ZMod q)) (α : ℝ) (t : ZMod q) :
    rconv (balanced A B α) (balanced A B α) t =
      rconv (ind A) (ind A) t/α^2 - 2*(rconv (ind A) (ind B) t/α) +
        rconv (ind B) (ind B) t := by
  rw [two_mul,sub_add_eq_sub_sub,conv_comm_real (ind A) (ind B) t]
  have he := conv_comm_real (ind B) (ind A) t
  nth_rw 1 [he]
  simp only [balanced,rconv,sum_div,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

/-- On the support of the localized weight the ambient cross terms differ from
their values at zero by at most the collar mass. -/
theorem point_offset {A B E : Finset (ZMod q)} {α ε : ℝ} (hAB : A⊆B)
    (hB : B.Nonempty) (hα : 0<α) (hα1 : α≤1) (_hε : 0≤ε)
    (hd : α*(B.card:ℝ)=A.card) (hleak : ((E \ B).card:ℝ)≤(ε*α/8)*B.card)
    (x : ZMod q) (hs : ∀b∈B,b-x∈E ∧ b+x∈E) :
    |(1+corr (balanced A B α) (balanced A B α) x/B.card) -
      corr (ind A) (ind A) x/(α^2*(B.card:ℝ))| ≤ ε/4 := by
  have npos : 0<(B.card:ℝ) := by exact_mod_cast hB.card_pos
  have lo (S : Finset (ZMod q)) (hS : S⊆B) (t : ZMod q) (ht : ∀b∈B,b-t∈E) :
      (S.card:ℝ) - (E \ B).card ≤ corr (ind S) (ind B) t := by
    rw [corr_ind]
    exact overlap S B E _ (sub_left_injective) (fun u hu => ht _ (hS hu))
  have hi (S : Finset (ZMod q)) (t : ZMod q) : corr (ind S) (ind B) t ≤ (S.card:ℝ) := by
    rw [corr_ind]
    exact_mod_cast card_filter_le _ _
  have xlo := lo A hAB x (fun b hb => (hs b hb).1)
  have ylo := lo A hAB (-x) (fun b hb => by simpa using (hs b hb).2)
  have blo := lo B Subset.rfl x (fun b hb => (hs b hb).1)
  have hX : |(1+corr (balanced A B α) (balanced A B α) x/B.card) -
      corr (ind A) (ind A) x/(α^2*(B.card:ℝ))| =
      |α*(B.card:ℝ)-corr (ind A) (ind B) x-corr (ind A) (ind B) (-x)+α*corr (ind B) (ind B) x| /
      (α*B.card) := by
    rw [corr_bal,← abs_of_pos (mul_pos hα npos),← abs_div]
    congr 1
    rw [abs_of_pos (mul_pos hα npos)]
    field_simp
    ring
  rw [hX,div_le_iff₀ (mul_pos hα npos),abs_le]
  constructor
  · have hL := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg (α:=ℝ) (E \ B).card)
    nlinarith only [mul_le_mul_of_nonneg_left blo hα.le,hi A x,hi A (-x),hd,hleak,hL,
      mul_nonneg (mul_nonneg _hε hα.le) npos.le]
  · nlinarith only [xlo,ylo,hd,hleak,mul_le_mul_of_nonneg_left (hi B x) hα.le]

/-- Trivial midpoint representations give a signed convolution deficit at
each admissible center of the small neighborhood. -/
theorem midpoint_deficit {A B E D : Finset (ZMod q)} {α : ℝ} (hα : 0<α)
    (hd : α*(B.card:ℝ)=A.card) (hleak : ((E \ B).card:ℝ)≤(α/32)*B.card)
    (hbig : 8 ≤ α^2*(B.card:ℝ)) (hs : ∀v∈D,∀u∈A,2*v-u∈E)
    (hfree : ∀u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v) {v : ZMod q} (hv : v∈D) :
    rconv (balanced A B α) (balanced A B α) (2*v) ≤ -(B.card:ℝ)/2 := by
  have small : ((A.filter fun u => 2*v-u∈A).card:ℝ) ≤ 1 := by
    have hsub : (A.filter fun u => 2*v-u∈A) ⊆ {v} := by
      intro u hu
      obtain ⟨ua,uw⟩ := mem_filter.mp hu
      exact mem_singleton.mpr (hfree u ua v hv (2*v-u) uw (by ring))
    exact_mod_cast (card_le_card hsub).trans (by simp)
  have hcross := overlap A B E (fun u => 2*v-u) (fun _ _ h => sub_right_inj.mp h) (hs v hv)
  have hb : ((B.filter fun u => 2*v-u∈B).card:ℝ) ≤ B.card := by exact_mod_cast card_filter_le _ _
  rw [conv_bal,conv_ind,conv_ind,conv_ind]
  field_simp
  nlinarith only [small,hbig,congrArg (fun w : ℝ => α*w) hd,
    mul_le_mul_of_nonneg_left hcross hα.le,mul_le_mul_of_nonneg_left hleak hα.le,
    mul_le_mul_of_nonneg_left hb (sq_nonneg α)]


/-- A signed convolution deficit and a uniform offset bound imply a
large local moment, independently of the choice of the balancing function. -/
theorem moment_of_deficit {A B D W : Finset (ZMod q)} {ν f : ZMod q → ℝ} {α : ℝ}
    (hB : B.Nonempty) (hD : D.Nonempty)
    (deficit : ∀v∈D, rconv f f (2*v) ≤ -(B.card:ℝ)/2)
    (offset : ∀x,0<ν x → |(1+corr f f x/B.card)-
      corr (ind A) (ind A) x/(α^2*(B.card:ℝ))| ≤ (1/4:ℝ)/4)
    (hinj : Function.Injective (fun v : ZMod q => 2*v))
    (hν : Spectral ν) (hn : ∀x,0≤ν x) (ht : ∑x,ν x=1)
    (hwindow : ∀v∈D,∀z,0<ν z→2*v-z∈W) {p : ℕ} (hp : Even p)
    (hsize : (W.card:ℝ) ≤ (2:ℝ)^p*D.card) :
    (17/16:ℝ)^(64*p) ≤ ∑x,ν x*(corr (ind A) (ind A) x/(α^2*(B.card:ℝ)))^(64*p) := by
  let b : ℝ := B.card
  have hb : 0<b := by dsimp [b]; exact_mod_cast hB.card_pos
  have hdpos : 0<(D.card:ℝ) := by exact_mod_cast hD.card_pos
  let m := moment ν (corr f f) p
  have hm : 0≤ m := moments_nonneg hν (spectral_autocorr f) p
  have sm (v : ZMod q) (hv : v∈D) : (b/2)^p ≤ (rconv f f (2*v))^p := by
    have hf := deficit v hv
    rw [← hp.pow_abs (rconv f f (2*v))]
    apply pow_le_pow_left₀ (by positivity) _ p
    exact (show b/2 ≤ -(rconv f f (2*v)) by dsimp [b]; linarith only [hf]).trans (neg_le_abs _)
  have lift := local_lift (B:=D.image (fun v => 2*v)) (Bplus:=W) (f:=f) p hp hν hn ht
    (by intro u hu; obtain ⟨v,hv,rfl⟩ := mem_image.mp hu; exact hwindow v hv)
  rw [sum_image hinj.injOn] at lift
  have sm' := sum_le_sum (s:=D) sm
  simp only [sum_const,nsmul_eq_mul] at sm'
  have bm : (b/2)^p ≤ (2:ℝ)^p*m := by
    apply (mul_le_mul_iff_right₀ hdpos).mp
    calc
      (D.card:ℝ)*(b/2)^p ≤ _ := sm'.trans lift
      _ ≤ ((2:ℝ)^p*D.card)*m := mul_le_mul_of_nonneg_right hsize hm
      _ = _ := by ring
  let F := fun x : ZMod q => corr (ind A) (ind A) x/(α^2*b)
  let v := fun x : ZMod q => (1/b)*corr f f x
  have good : (1/4:ℝ)^p ≤ ∑x, ν x*|v x|^p := by
    have he : ∑x,ν x*|v x|^p = m/b^p := by
      unfold v m moment
      simp only [hp.pow_abs,div_eq_mul_inv,one_mul,mul_pow,inv_pow,sum_mul]
      apply sum_congr rfl
      intro _ _
      ring
    rw [he,le_div_iff₀ (pow_pos hb _)]
    apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : 0<(2:ℝ)) p)).mp
    convert bm using 1
    rw [←mul_assoc,←mul_pow,←mul_pow]
    ring_nf
  have h := localized hν (spectral_scale (spectral_autocorr f) (by positivity : 0≤1/b))
    hn ht (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤1) hp good
    (F:=F) (by intro x; dsimp [F]; rw [corr_ind]; positivity)
    (by
      intro x hx
      simpa only [v,F,b,div_eq_inv_mul,mul_one] using offset x hx)
  norm_num [moment,F,b] at h
  exact h

/-- A midpoint-free pair of local masks has a large autocorrelation moment.
The ratio between the enlarged sampling window and the number of midpoints
is at most two to the initial moment order. -/
theorem cap_moment {A B E D W : Finset (ZMod q)} {ν : ZMod q → ℝ} {α : ℝ}
    (hAB : A⊆B) (hB : B.Nonempty) (hD : D.Nonempty)
    (hα : 0<α) (hα1 : α≤1) (hd : α*(B.card:ℝ)=A.card)
    (hleak : ((E \ B).card:ℝ) ≤ (α/32)*B.card) (hbig : 8≤α^2*(B.card:ℝ))
    (hs : ∀v∈D,∀u∈A,2*v-u∈E)
    (hfree : ∀u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v)
    (hinj : Function.Injective (fun v : ZMod q => 2*v))
    (hν : Spectral ν) (hn : ∀x,0≤ν x) (ht : ∑x,ν x=1)
    (hsupp : ∀x,0<ν x → ∀b∈B,b-x∈E ∧ b+x∈E)
    (hwindow : ∀v∈D,∀z,0<ν z→2*v-z∈W) {p : ℕ} (hp : Even p)
    (hsize : (W.card:ℝ) ≤ (2:ℝ)^p*D.card) :
    (17/16:ℝ)^(64*p) ≤ ∑x,ν x*(corr (ind A) (ind A) x/(α^2*(B.card:ℝ)))^(64*p) := by
  apply moment_of_deficit (f:=balanced A B α) hB hD _ _ hinj hν hn ht hwindow hp hsize
  · exact fun v hv => midpoint_deficit hα hd hleak hbig hs hfree hv
  · exact fun x hx => point_offset (ε:=1/4) hAB hB hα hα1 (by norm_num) hd
      (by convert hleak using 1; ring) x (hsupp x hx)

end Erdos142LocalUnbalancing
