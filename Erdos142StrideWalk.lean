import Erdos142StrideSpectrum
import Erdos142AffineComparison

/-! # Independent walk on the genuine progression strides -/
noncomputable section
namespace Erdos142StrideWalk
open Finset Erdos142StrideSpectrum Erdos142FourierPairs ZMod
open scoped Classical ComplexConjugate

variable {p : ℕ} [NeZero p]

def atom (t x : ZMod p) : ℂ := if x=t then 1 else 0

/-- Half the mass holds still; the other half takes a uniform signed stride. -/
def kernel (E : Finset (ℕ×ℕ)) (x : ZMod p) : ℂ :=
  (∑w∈E,(2*atom 0 x+atom (w.2:ZMod p) x+atom (-(w.2:ZMod p)) x))/(4*E.card)

def coeff (E : Finset (ℕ×ℕ)) (ξ : ZMod p) : ℝ :=
  (∑w∈E, (1+(stdAddChar (ξ*(w.2:ZMod p))).re))/(2*E.card)

private theorem dft_atom (t ξ : ZMod p) :
    dft (atom t) ξ=stdAddChar (-(t*ξ)) := by
  simp [dft_apply,atom,mul_ite]

theorem dft_kernel (E : Finset (ℕ×ℕ)) (ξ : ZMod p) :
    dft (kernel E) ξ=(coeff E ξ:ℂ) := by
  simp only [dft_apply,smul_eq_mul,kernel,coeff,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simp_rw [←mul_div_assoc,mul_sum]
  rw [←sum_div,sum_comm]
  have piece (w : ℕ×ℕ) : (∑x : ZMod p, stdAddChar (-(x*ξ))*
      (2*atom 0 x+atom (w.2:ZMod p) x+atom (-(w.2:ZMod p)) x))=
      2*(1+((stdAddChar (ξ*(w.2:ZMod p))).re:ℂ)) := by
    simp only [mul_add,sum_add_distrib]
    have conv (t : ZMod p) := dft_atom t ξ
    simp only [dft_apply,smul_eq_mul] at conv
    simp_rw [mul_left_comm (stdAddChar _) 2,←mul_sum,conv]
    simp only [zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,neg_mul,neg_neg]
    rw [mul_comm (w.2:ZMod p) ξ,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
    have e := Complex.add_conj (stdAddChar (ξ*(w.2:ZMod p)))
    push_cast at e
    linear_combination e
  simp_rw [piece,←mul_sum]
  by_cases z : E.card=0
  · simp [z]
  · have ne : (E.card:ℂ)≠0 := by exact_mod_cast z
    field_simp
    ring

private theorem phase_re (z : ZMod p) :
    (stdAddChar z).re=Real.cos (2*Real.pi*(dist z:ℝ)/p) := by
  have coe : (((z.val:ℕ):ℤ):ZMod p)=z := by simp
  have expr := stdAddChar_coe (N:=p) (z.val:ℤ)
  rw [coe] at expr
  have form : stdAddChar z=Complex.exp (((2*Real.pi*z.val/p:ℝ):ℂ)*Complex.I) := by
    rw [expr]
    congr 1
    push_cast
    ring
  rw [form,Complex.exp_mul_I,Complex.add_re,Complex.mul_re]
  simp only [Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,mul_one,sub_zero,add_zero]
  unfold Erdos142StrideSpectrum.dist
  rcases le_total z.val (p-z.val) with le|le
  · simp [min_eq_left le]
  · rw [min_eq_right le,Nat.cast_sub (ZMod.val_le ..)]
    have pn : (p:ℝ)≠0 := by exact_mod_cast (NeZero.ne p)
    rw [show 2*Real.pi*((p:ℝ)-z.val)/p=2*Real.pi-2*Real.pi*z.val/p by field_simp,
      Real.cos_two_pi_sub]

theorem coeff_nonneg (E : Finset (ℕ×ℕ)) (ξ : ZMod p) : 0≤coeff E ξ := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun w _ => by rw [phase_re]; linarith [Real.neg_one_le_cos (2*Real.pi*(dist (ξ*(w.2:ZMod p)):ℝ)/p)]

/-- A lower tail in circular distance forces a strict Fourier contraction. -/
theorem contraction (E : Finset (ℕ×ℕ)) (ePos : 0<E.card) (ξ : ZMod p) (L : ℕ) :
    coeff E ξ ≤ 1 -
      (((E.filter (fun w => L<dist (ξ*(w.2:ZMod p)))).card:ℝ)/(2*E.card)) *
      (1-Real.cos (2*Real.pi*L/p)) := by
  let good (w : ℕ×ℕ) := L<dist (ξ*(w.2:ZMod p))
  let c := Real.cos (2*Real.pi*L/p)
  have pp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have pos : 0<(E.card:ℝ) := by exact_mod_cast ePos
  have pt (w : ℕ×ℕ) : 1+(stdAddChar (ξ*(w.2:ZMod p))).re ≤ 2-(if good w then 1-c else 0) := by
    rw [phase_re]
    split_ifs with far
    · let z := ξ*(w.2:ZMod p)
      have a : 2*dist z≤p := by unfold Erdos142StrideSpectrum.dist; have := ZMod.val_lt z; omega
      have sm : 2*Real.pi*(dist z:ℝ)/p≤Real.pi := by
        apply (div_le_iff₀ pp).mpr
        have sz : 2*(dist z:ℝ)≤p := by exact_mod_cast a
        nlinarith only [mul_le_mul_of_nonneg_right sz Real.pi_pos.le]
      have lb : 2*Real.pi*(L:ℝ)/p≤2*Real.pi*(dist z:ℝ)/p := by
        apply div_le_div_of_nonneg_right _ pp.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast Nat.le_of_lt far
      have co := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤2*Real.pi*(L:ℝ)/p) sm lb
      dsimp [z] at co
      dsimp [c]; linarith
    · linarith [Real.cos_le_one (2*Real.pi*(dist (ξ*(w.2:ZMod p)):ℝ)/p)]
  have upper := sum_le_sum (s:=E) (fun w _ => pt w)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at upper
  unfold coeff
  change _≤1-(_/(2*(E.card:ℝ)))*(1-c)
  apply (div_le_iff₀ (by positivity : 0<2*(E.card:ℝ))).mpr
  field_simp at ⊢
  dsimp [good] at upper
  nlinarith only [upper,pos]

/-- Explicit contraction from the actual expansion and sparse-edge budget. -/
theorem gap {k N h Q m K L : ℕ} (hk : 3≤k) (hm : 0 < m) (hK : 0<K) (hh : 0<h)
    (hp : h≤p) (room : 2*N≤p*Q) (ξ : ZMod p) (inj : Function.Injective (fun x => ξ*x))
    (B : Finset ℕ) (fit : B⊆range N)
    (budget : (Erdos142DirectionSupport.progressions k N B).card ≤ m*B.card)
    (cutoff : 1024*m*Erdos142General.r k (64*Q*h)<7*B.card*Erdos142General.r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card)
    (short : 4*K*(k-1)*m*L≤h)
    (nonempty : (Erdos142DirectionSupport.progressions k N B).Nonempty) :
    ‖dft (kernel (Erdos142DirectionSupport.progressions k N B)) ξ‖ ≤
      1-(1-Real.cos (2*Real.pi*L/p))/(4*K*k*m) := by
  let E := Erdos142DirectionSupport.progressions k N B
  let F := E.filter (fun w => L<dist (ξ*(w.2:ZMod p)))
  have nfar := far_steps hk hm hh hp room ξ inj B fit budget cutoff expand short
  change B.card ≤ 2*K*k*F.card at nfar
  have count : E.card≤2*K*k*m*F.card := calc
    _ ≤ m*B.card := budget
    _ ≤ m*(2*K*k*F.card) := Nat.mul_le_mul_left _ nfar
    _ = _ := by ring
  have pos : 0<(E.card:ℝ) := by exact_mod_cast card_pos.mpr nonempty
  have hKr : 0<(K:ℝ) := by exact_mod_cast hK
  have hkr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have frac : 1/(4*(K:ℝ)*k*m)≤(F.card:ℝ)/(2*E.card) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have raw : (E.card:ℝ)≤2*K*k*m*F.card := by exact_mod_cast count
    nlinarith only [raw]
  have e := contraction E (card_pos.mpr nonempty) ξ L
  change coeff E ξ≤1-((F.card:ℝ)/(2*E.card))*(1-Real.cos (2*Real.pi*L/p)) at e
  rw [dft_kernel,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg E ξ)]
  have co := mul_le_mul_of_nonneg_right frac (sub_nonneg.mpr (Real.cos_le_one (2*Real.pi*L/p)))
  calc
    coeff E ξ ≤ _ := e
    _ ≤ 1 - (1/(4*(K:ℝ)*k*m))*(1-Real.cos (2*Real.pi*L/p)) := sub_le_sub_left co _
    _ = _ := by ring

/-- Apply the independent lazy signed-stride step t times. -/
def walk (E : Finset (ℕ×ℕ)) : ℕ→(ZMod p→ℂ)→(ZMod p→ℂ)
  | 0, f => f
  | t+1, f => conv (kernel E) (walk E t f)

theorem dft_walk (E : Finset (ℕ×ℕ)) (f : ZMod p→ℂ) (t : ℕ) (ξ : ZMod p) :
    dft (walk E t f) ξ=(dft (kernel E) ξ)^t*dft f ξ := by
  induction t with
  | zero => simp [walk]
  | succ t ih => rw [walk,dft_conv,ih,pow_succ]; ring

theorem mixing (E : Finset (ℕ×ℕ)) (f : ZMod p→ℂ) (zero : ∑x,f x=0) (t : ℕ)
    {U : ℝ} (_hU : 0≤U) (small : ∀ξ : ZMod p, ξ≠0 → ‖dft (kernel E) ξ‖≤U) :
    energy (walk E t f)≤(U^t)^2*energy f := by
  have bound : energy (dft (walk E t f))≤(U^t)^2*energy (dft f) := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro ξ _
    rw [dft_walk,norm_mul,mul_pow,norm_pow]
    by_cases ez : ξ=0
    · simp [ez,dft_apply_zero,zero]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) _ 2
      exact pow_le_pow_left₀ (norm_nonneg _) (small ξ ez) t
  rw [energy_dft,energy_dft,mul_left_comm ((U^t)^2)] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast NeZero.pos p : 0<(p:ℝ))

/-- From a uniform source the squared deviation from ambient density drops
geometrically on the independent walk. -/
theorem source_mixing [Fact p.Prime] (E : Finset (ℕ×ℕ)) (S : Finset (ZMod p))
    (t : ℕ) {U : ℝ} (hU : 0≤U)
    (small : ∀ξ : ZMod p, ξ≠0 → ‖dft (kernel E) ξ‖≤U) :
    energy (walk E t (Erdos142AffineComparison.centered S))≤(U^t)^2*S.card :=
  (mixing E _ (Erdos142AffineComparison.centered_sum S) t hU small).trans
    (mul_le_mul_of_nonneg_left (Erdos142AffineComparison.centered_energy S) (sq_nonneg _))

end Erdos142StrideWalk
