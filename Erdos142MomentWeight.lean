import Erdos142LocalUnbalancing
import Erdos142SiftShift
import Erdos142BohrGeometry

/-! # The normalized product of two difference weights -/

noncomputable section
namespace Erdos142MomentWeight

open Finset Erdos142Unbalancing Erdos142HolderLift Erdos142LocalUnbalancing Erdos142SiftShift
open Erdos142Bohr Erdos142BohrGeometry Erdos142Sifting
variable {q : ℕ} [NeZero q]

def weight (C J : Finset (ZMod q)) : ZMod q → ℝ :=
  rconv (corr (uniform C) (uniform C)) (corr (uniform J) (uniform J))

theorem spectral (C J : Finset (ZMod q)) : Spectral (weight C J) :=
  spectral_rconv (spectral_autocorr _) (spectral_autocorr _)

omit [NeZero q] in
private theorem unif_pos (C : Finset (ZMod q)) (x : ZMod q) : 0≤uniform C x := by
  classical
  by_cases hx : x∈C <;> simp [uniform,ind,hx]

private theorem corr_nonneg (C : Finset (ZMod q)) (x : ZMod q) : 0≤corr (uniform C) (uniform C) x :=
  sum_nonneg (fun _ _ => mul_nonneg (unif_pos _ _) (unif_pos _ _))

theorem nonneg (C J : Finset (ZMod q)) (x : ZMod q) : 0≤weight C J x :=
  sum_nonneg (fun _ _ => mul_nonneg (corr_nonneg _ _) (corr_nonneg _ _))

theorem total {C J : Finset (ZMod q)} (hC : C.Nonempty) (hJ : J.Nonempty) :
    ∑x,weight C J x = 1 := by
  classical
  have h := convolution_box_average C J (fun _ => 1)
  have c : (C.card:ℝ)≠0 := by exact_mod_cast hC.card_pos.ne'
  have j : (J.card:ℝ)≠0 := by exact_mod_cast hJ.card_pos.ne'
  simp only [mul_one,pairs_one] at h
  change ∑x,(∑z, corr (uniform C) (uniform C) z*corr (uniform J) (uniform J) (x-z))=1
  rw [h]
  simp only [pairs,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  field_simp

private theorem corr_support {C : Finset (ZMod q)} {x : ZMod q}
    (h : 0<corr (uniform C) (uniform C) x) : ∃u∈C,∃v∈C,x=u-v := by
  by_contra! hx
  have hz : corr (uniform C) (uniform C) x = 0 := by
    apply sum_eq_zero
    intro u _
    by_cases hu : u∈C
    · have h' : u-x∉C := fun hv => hx u hu (u-x) hv (by abel)
      simp [uniform,ind,h']
    · simp [uniform,ind,hu]
  linarith

/-- The support is contained in the sum of the two difference sets. -/
theorem support {C J : Finset (ZMod q)} {x : ZMod q} (h : 0<weight C J x) :
    ∃a∈C,∃b∈C,∃u∈J,∃v∈J,x=(a-b)+(u-v) := by
  by_contra! hn
  have hz : weight C J x=0 := by
    apply sum_eq_zero
    intro z _
    by_cases ha : 0<corr (uniform C) (uniform C) z
    · obtain ⟨a,h₁,b,h₂,e⟩ := corr_support ha
      have h' : ¬0<corr (uniform J) (uniform J) (x-z) := by
        intro hb
        obtain ⟨u,h₃,v,h₄,d⟩ := corr_support hb
        exact hn a h₁ b h₂ u h₃ v h₄ (by linear_combination e+d)
      rw [le_antisymm (not_lt.mp h') (corr_nonneg J _),mul_zero]
    · rw [le_antisymm (not_lt.mp ha) (corr_nonneg C _),zero_mul]
  linarith

theorem support_bohr (Γ : Finset (ZMod q)) {r s : ℝ} {x : ZMod q}
    (h : 0<weight (bohr Γ r) (bohr Γ s) x) : x∈bohr Γ ((r+r)+(s+s)) := by
  obtain ⟨a,ha,b,hb,u,hu,v,hv,rfl⟩ := support h
  exact add_mem (sub_mem ha hb) (sub_mem hu hv)


/-- Even sample order for the lifting step, chosen from a cardinality ratio. -/
def order (α : ℝ) : ℕ := 2*⌈Real.log (4/α)/(2*Real.log 2)⌉₊

theorem order_even (α : ℝ) : Even (order α) := even_two_mul _

theorem order_bounds {α : ℝ} (hα : 0<α) (hα1 : α≤1) :
    0<order α ∧ (4/α) ≤ (2:ℝ)^(order α) ∧
    (order α : ℝ) ≤ 2 + Real.log (4/α)/Real.log 2 := by
  have l₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h : 1<4/α := (one_lt_div hα).mpr (by linarith)
  have hl := Real.log_pos h
  let u := Real.log (4/α)/(2*Real.log 2)
  have hu : 0<u := div_pos hl (by linarith)
  have ce := Nat.le_ceil u
  have hi := Nat.ceil_lt_add_one hu.le
  have hc : 0<⌈u⌉₊ := by
    by_contra! e
    have en : ⌈u⌉₊=0 := by omega
    rw [en,Nat.cast_zero] at ce
    linarith
  have nm : (order α:ℝ)=2*(⌈u⌉₊:ℝ) := by unfold order u; push_cast; rfl
  refine ⟨by change 0<2*⌈u⌉₊; omega,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,nm]
    have t := (div_le_iff₀ (by linarith : 0<2*Real.log 2)).mp ce
    linarith
  · rw [nm]
    dsimp [u] at hi
    have e : Real.log (4/α)/(2*Real.log 2)*2 = Real.log (4/α)/Real.log 2 := by ring
    linarith only [hi,e]

/-- From a finite midpoint-free configuration to two dense sifted sets and
a small proportion of bad pairs. The window ratio controls the sample order. -/
theorem cap_sift {A B E D W C J : Finset (ZMod q)} {α : ℝ}
    (hAB : A⊆B) (hB : B.Nonempty) (hD : D.Nonempty)
    (hC : C.Nonempty) (hJ : J.Nonempty)
    (hα : 0<α) (hα1 : α≤1) (hd : α*(B.card:ℝ)=A.card)
    (hleak : ((E \ B).card:ℝ) ≤ (α/32)*B.card) (hbig : 8≤α^2*(B.card:ℝ))
    (hs : ∀v∈D,∀u∈A,2*v-u∈E)
    (hfree : ∀u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v)
    (hinj : Function.Injective (fun v : ZMod q => 2*v))
    (hsupp : ∀ x,0<weight C J x → ∀b∈B,b-x∈E ∧ b+x∈E)
    (hw : ∀v∈D,∀x,0<weight C J x → 2*v-x∈W)
    (hsize : (W.card:ℝ)≤(4/α)*D.card)
    {ε δ : ℝ} (he : 0<ε) (he1 : ε<1) (hδ : 0<δ) :
    let n := max (64*order α) (extraShifts ε δ)
    ∃ (u : ZMod q) (s : Fin n → ZMod q),
      let X := sift A C s
      let Y := sift A (J.image (fun b => b+u)) s
      (C.card:ℝ)*((17/16)*α)^n/4 ≤ X.card ∧
      (J.card:ℝ)*((17/16)*α)^n/4 ≤ Y.card ∧
      pairs X Y (fun d => if (diffCount A d:ℝ) ≤ (1-ε)*((17/16)*(α^2*(B.card:ℝ))) then 1 else 0) ≤
        δ*(X.card:ℝ)*Y.card := by
  have hBpos : (0:ℝ)<B.card := by exact_mod_cast hB.card_pos
  have hAp : (0:ℝ)<A.card := hd ▸ mul_pos hα hBpos
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast hAp)
  obtain ⟨hp,hr,_⟩ := order_bounds hα hα1
  have big := cap_moment hAB hB hD hα hα1 hd hleak hbig hs hfree hinj (spectral C J)
    (nonneg C J) (total hC hJ) hsupp hw (order_even α)
    (hsize.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
  have out := localized_sift A C J hA hC hJ (K:=α^2*(B.card:ℝ)) (T:=17/16)
    (by positivity) (by norm_num) he he1 hδ (by positivity : 0<64*order α) big
  have eq : (17/16)*(α^2*(B.card:ℝ))/A.card=(17/16)*α := by
    rw [←hd]
    field_simp
  simpa only [eq] using out

end Erdos142MomentWeight
