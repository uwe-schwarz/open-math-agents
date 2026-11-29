import Mathlib

/-! A large Fourier coefficient gives a density increment on a full subprogression. -/

open Finset
namespace Erdos142FourierIncrement

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*(2*Real.pi*Complex.I))

@[simp] theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := by
  unfold phase
  have he : (u:ℂ)*(2*Real.pi*Complex.I) = Complex.I*((u*(2*Real.pi):ℝ):ℂ) := by push_cast; ring
  rw [he,Complex.norm_exp_I_mul_ofReal]

private theorem phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] private theorem phase_int (z : ℤ) : phase z = 1 := by
  simp [phase]

private theorem phase_close (x : ℝ) : ‖phase x-1‖ ≤ 2*Real.pi*|x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x*(2*Real.pi))
  have he : phase x = Complex.exp (Complex.I*((x*(2*Real.pi):ℝ):ℂ)) := by
    unfold phase; push_cast; ring_nf
  rw [he]; simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,mul_comm] using h

private theorem phase_step {Q t : ℕ} {η : ℝ} (hQ : 0<Q) (hη : 0≤η)
    (ht : 100*(t:ℝ) ≤ η*Q) (θ : ℝ) :
    ∃ q : ℕ, 0<q ∧ q≤Q ∧ ∀ j<t, ∀ x : ℕ,
      ‖phase (((x+j*q:ℕ):ℝ)*θ)-phase (x*θ)‖ ≤ η/8 := by
  obtain ⟨q,hq,hqQ,happrox⟩ := Real.exists_nat_abs_mul_sub_round_le θ hQ
  refine ⟨q,hq,hqQ,?_⟩
  intro j hj x
  let z := round ((q:ℝ)*θ)
  let err := (q:ℝ)*θ-z
  have hex : (((x+j*q:ℕ):ℝ)*θ) = x*θ+((j:ℝ)*err+((j:ℤ)*z:ℤ)) := by
    dsimp [err]; push_cast; ring
  rw [hex,phase_add,phase_add,phase_int,mul_one,← mul_sub_one, norm_mul,norm_phase,one_mul]
  have he : |err| *((Q:ℝ)+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp happrox
  have hj' : (j:ℝ) ≤ t := by exact_mod_cast hj.le
  have hq' : (0:ℝ) < Q+1 := by positivity
  have hx := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  calc
    _ ≤ 2*Real.pi*|(j:ℝ)*err| := phase_close _
    _ ≤ 8*((j:ℝ)*|err|) := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.pi_lt_four]
    _ ≤ η/8 := by
      apply (le_of_mul_le_mul_right · hq')
      nlinarith only [ht,hj',hx,hη]

private theorem trim_sum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    {s p L : ℕ} (hsize : s+p≤L) (hf : ∀ x<L, ‖f x‖≤1) :
    ‖(∑ x ∈ range L, f x) - ∑ x ∈ range p, f (s+x)‖ ≤ (L:ℝ)-p := by
  let U := Ico s (s+p)
  have hsub : U ⊆ range L := by intro x hx; exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le hsize)
  have he : (∑ x ∈ U, f x) = ∑ x ∈ range p, f (s+x) := by
    simpa [U] using sum_Ico_eq_sum_range f s (s+p)
  rw [← he,← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ x ∈ range L \ U, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ range L \ U, (1:ℝ) := sum_le_sum (fun x hx => hf x (mem_range.mp (mem_sdiff.mp hx).1))
    _ = _ := by
      simp [card_sdiff_of_subset hsub,U,Nat.cast_sub (show p ≤ L by omega)]

/-- Unnormalized Fourier coefficient of a real function on an interval. -/
noncomputable def coefficient (f : ℕ → ℝ) (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ x ∈ range L, (f x:ℂ)*phase (x*θ)

private theorem real_weight (f : ℕ → ℝ) (L : ℕ) (θ : ℝ) (hc : 0 < ‖coefficient f L θ‖) :
    ∃ U : ℂ, ‖U‖ = 1 ∧
      ‖coefficient f L θ‖ = ∑ x ∈ range L, f x * (phase (x*θ)*U).re := by
  let C := coefficient f L θ
  let U := (starRingEnd ℂ C) / (‖C‖ : ℝ)
  have hC : 0 < ‖C‖ := hc
  have he : C*U = (‖C‖ : ℝ) := by
    dsimp only [U]
    rw [mul_div_assoc', Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  refine ⟨U,?_,?_⟩
  · simp [U,hC.ne']
  · change ‖C‖ = _
    rw [← Complex.ofReal_re ‖C‖,← he]
    dsimp only [C,coefficient]
    rw [sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc]
    simp

private theorem sliding_increment (f b : ℕ → ℝ) {L q t : ℕ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (ht : 0<t) (hL : 0<L)
    (hw : (q*t:ℕ) ≤ η*L/100)
    (hf : ∀ x<L, |f x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hsum : ∑ x ∈ range L, f x = 0)
    (hfour : η*L ≤ ∑ x ∈ range L, f x*b x)
    (hslow : ∀ j<t, ∀ x, |b (x+j*q)-b x| ≤ η/8) :
    ∃ a : ℕ, a+q*t ≤ L ∧ η*t/4 ≤ ∑ j ∈ range t, f (a+j*q) := by
  let w := q*t
  let p := L-w
  have hw' : (w:ℝ) ≤ η*L/100 := hw
  have hwL : w ≤ L := by
    have h : (w:ℝ) ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg L)]
    exact_mod_cast h
  have hp : p+w=L := Nat.sub_add_cancel hwL
  have hp' : (p:ℝ)+(w:ℝ)=L := by exact_mod_cast hp
  have hshift (j : ℕ) (hj : j<t) : j*q+p≤L := by
    have := Nat.mul_le_mul_right q hj.le
    dsimp [w] at hp; rw [Nat.mul_comm q t] at hp; omega
  let F (x : ℕ) := ∑ j ∈ range t, f (x+j*q)
  have col (j : ℕ) (hj : j<t) : η*L-w-p*(η/8) ≤ ∑ x ∈ range p, f (x+j*q)*b x := by
    have htrim := trim_sum (fun x => f x*b x) (hshift j hj) (by
      intro x hx; rw [Real.norm_eq_abs,abs_mul]; exact (mul_le_mul (hf x hx) (hb x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    simp only [Real.norm_eq_abs] at htrim
    have hdiff : (∑ x ∈ range p, f (j*q+x)*b (j*q+x)) -
        ∑ x ∈ range p, f (x+j*q)*b x ≤ p*(η/8) := by
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ _x ∈ range p, η/8 := by
          apply sum_le_sum
          intro x hx
          rw [Nat.add_comm (j*q) x,← mul_sub]
          apply (le_abs_self _).trans
          rw [abs_mul]
          have hxl : x+j*q<L := by have := hshift j hj; have := mem_range.mp hx; omega
          exact (mul_le_mul (hf _ hxl) (hslow j hj x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = _ := by simp
    linarith [le_abs_self ((∑ x ∈ range L, f x*b x)-(∑ x ∈ range p, f (j*q+x)*b (j*q+x)))]
  have total : t*(η*L-w-p*(η/8)) ≤ ∑ x ∈ range p, F x*b x := by
    have h := sum_le_sum (fun j (hj : j∈range t) => col j (mem_range.mp hj))
    rw [sum_comm] at h
    simpa only [F,sum_mul,sum_const,card_range,nsmul_eq_mul] using h
  have zerocol (j : ℕ) (hj : j<t) : -(w:ℝ) ≤ ∑ x ∈ range p, f (x+j*q) := by
    have h := trim_sum f (hshift j hj) (fun x hx => by simpa [Real.norm_eq_abs] using hf x hx)
    rw [Real.norm_eq_abs,hsum,zero_sub,abs_neg] at h
    simp only [Nat.add_comm (j*q)] at h
    linarith [(abs_le.mp h).1]
  have zerototal : -(t:ℝ)*w ≤ ∑ x ∈ range p, F x := by
    have h := sum_le_sum (fun j (hj : j∈range t) => zerocol j (mem_range.mp hj))
    rw [sum_comm] at h
    simpa [F] using h
  by_contra! hno
  have upper : ∑ x ∈ range p, F x*b x ≤ p*(η*t/2)-∑ x ∈ range p, F x := by
    have pt (x : ℕ) (hx : x∈range p) : F x*b x ≤ η*t/2-F x := by
      have hx' := mem_range.mp hx
      have hF : F x < η*t/4 := hno x (by change x+w≤L; omega)
      have h1 := (le_abs_self (F x*b x)).trans_eq (abs_mul _ _)
      have h2 := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg (F x))
      rw [mul_one] at h2
      rcases le_total 0 (F x) with h | h
      · rw [abs_of_nonneg h] at h1 h2; linarith
      · rw [abs_of_nonpos h] at h1 h2; nlinarith [mul_nonneg hη.le (Nat.cast_nonneg t)]
    simpa [sum_sub_distrib] using sum_le_sum pt
  have hfinal : (t:ℝ)*(η*L-w-p*(η/8)) ≤ t*(p*(η/2)+w) := by linarith only [total,upper,zerototal]
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hlast := (mul_le_mul_iff_right₀ ht').mp hfinal
  have hpη := mul_le_mul_of_nonneg_left (show (p:ℝ)≤L by exact_mod_cast (by omega : p≤L)) hη.le
  nlinarith only [hlast,hw',hpη,mul_pos hη (show (0:ℝ)<L by exact_mod_cast hL)]

/-- A unit-bounded, balanced real function with a large coefficient has a positive
average on a complete arithmetic progression of the chosen length `t`. -/
theorem coefficient_increment (f : ℕ → ℝ) {L Q t : ℕ} {η θ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hQ : 0 < Q) (hQL : Q*Q≤L)
    (ht : 0<t) (htQ : 100*(t:ℝ)≤η*Q) (hf : ∀ x<L, |f x|≤1)
    (hz : ∑ x ∈ range L, f x = 0) (hc : η*L≤‖coefficient f L θ‖) :
    ∃ a q : ℕ, 0<q ∧ q≤Q ∧ a+q*t≤L ∧ η*t/4≤∑ j∈range t, f (a+j*q) := by
  have hL : 0<L := (Nat.mul_pos hQ hQ).trans_le hQL
  have hc' := (mul_pos hη (show (0:ℝ)<L by exact_mod_cast hL)).trans_le hc
  obtain ⟨U,hU,hu⟩ := real_weight f L θ hc'
  let b (x : ℕ) := (phase (x*θ)*U).re
  have hb (x : ℕ) : |b x|≤1 := (Complex.abs_re_le_norm _).trans_eq (by simp [hU])
  obtain ⟨q,hq,hqQ,hs⟩ := phase_step hQ hη.le htQ θ
  have hw₁ := mul_le_mul_of_nonneg_right (show (q:ℝ)≤Q by exact_mod_cast hqQ) (Nat.cast_nonneg t)
  have hw₂ := mul_le_mul_of_nonneg_right htQ (Nat.cast_nonneg Q)
  have hw₃ := mul_le_mul_of_nonneg_left (show (Q:ℝ)*Q≤L by exact_mod_cast hQL) hη.le
  have hw : ((q*t:ℕ):ℝ)≤η*L/100 := by push_cast; nlinarith only [hw₁,hw₂,hw₃]
  have hbslow (j : ℕ) (hj : j<t) (x : ℕ) : |b (x+j*q)-b x|≤η/8 := by
    dsimp only [b]
    rw [← Complex.sub_re,← sub_mul]
    exact (Complex.abs_re_le_norm _).trans (by simpa [hU] using hs j hj x)
  rw [hu] at hc
  obtain ⟨a,ha,ha'⟩ := sliding_increment f b hη hη1 ht hL hw hf hb hz hc hbslow
  exact ⟨a,q,hq,hqQ,ha,ha'⟩

/-- Indicator of the set minus its mean on the original interval. -/
noncomputable def balanced (S : Finset ℕ) (ρ : ℝ) (x : ℕ) : ℝ :=
  (if x∈S then 1 else 0)-ρ

/-- A density gain on an actual arithmetic subprogression. The first point is `a`
and the spacing is `q`. The convention `a+q*t≤L` keeps its last point below `L`. -/
theorem density_increment (S : Finset ℕ) {L Q t : ℕ} {η θ ρ : ℝ}
    (hS : S⊆range L) (hη : 0 < η) (hη1 : η ≤ 1) (hQ : 0 < Q) (hQL : Q*Q≤L)
    (ht : 0<t) (htQ : 100*(t:ℝ)≤η*Q) (hρ : ρ*L=S.card)
    (hc : η*L≤‖coefficient (balanced S ρ) L θ‖) :
    ∃ a q : ℕ, 0<q ∧ q≤Q ∧ a+q*t≤L ∧
      (ρ+η/4)*t ≤ ((range t).filter (fun j => a+j*q∈S)).card := by
  have hL := (Nat.mul_pos hQ hQ).trans_le hQL
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hcard : (S.card:ℝ)≤L := by exact_mod_cast ((card_le_card hS).trans_eq (card_range _))
  have hρ₀ : 0≤ρ := by nlinarith [(Nat.cast_nonneg S.card : (0:ℝ)≤S.card)]
  have hρ₁ : ρ≤1 := by nlinarith
  have hf (x : ℕ) (_ : x<L) : |balanced S ρ x|≤1 := by
    unfold balanced
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hz : ∑ x ∈ range L, balanced S ρ x = 0 := by
    simp [balanced,sum_sub_distrib,hρ,mul_comm,hS]
  obtain ⟨a,q,hq,hqQ,ha,hinc⟩ := coefficient_increment _ hη hη1 hQ hQL ht htQ hf hz hc
  refine ⟨a,q,hq,hqQ,ha,?_⟩
  simp only [balanced,sum_sub_distrib,← sum_filter,sum_const,card_range,nsmul_eq_mul,mul_one] at hinc
  linarith

/-- The complete square-root-length conclusion at any sufficiently large `L`. -/
theorem density_increment_sqrt (S : Finset ℕ) {L : ℕ} {η θ ρ : ℝ}
    (hS : S⊆range L) (hη : 0 < η) (hη1 : η ≤ 1) (hsize : 200 ≤ η*L.sqrt)
    (hρ : ρ*L=S.card) (hc : η*L≤‖coefficient (balanced S ρ) L θ‖) :
    ∃ a q t : ℕ, 0<q ∧ q≤L.sqrt ∧ 0<t ∧ η*L.sqrt/200≤t ∧ a+q*t≤L ∧
      (ρ+η/4)*t ≤ ((range t).filter (fun j => a+j*q∈S)).card := by
  have hQ : 0 < L.sqrt := by
    by_contra! h
    have hh := Nat.eq_zero_of_le_zero h
    norm_num [hh] at hsize
  let t := ⌊η*L.sqrt/100⌋₊
  have hpos : 0 ≤ η*L.sqrt/100 := by positivity
  have hup : (t:ℝ) ≤ η*L.sqrt/100 := Nat.floor_le hpos
  have hdown : η*L.sqrt/100 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : 0 < t := by
    by_contra! h
    have hh : t=0 := Nat.eq_zero_of_le_zero h
    rw [hh,Nat.cast_zero] at hdown
    linarith
  obtain ⟨a,q,hq,hqQ,ha,hinc⟩ := density_increment S hS hη hη1 hQ (Nat.sqrt_le L) ht (by linarith) hρ hc
  exact ⟨a,q,t,hq,hqQ,ht,by linarith,ha,hinc⟩

/-- Zero-extension from the interval to a cyclic group, using canonical representatives. -/
noncomputable def extend {M : ℕ} (f : ℕ → ℝ) (L : ℕ) (x : ZMod M) : ℂ :=
  if x.val<L then (f x.val:ℂ) else 0

/-- Mathlib's unnormalized negative DFT agrees with the interval coefficient. -/
theorem dft_extend {M : ℕ} [NeZero M] (f : ℕ → ℝ) {L : ℕ} (hLM : L≤M) (k : ZMod M) :
    ZMod.dft (extend f L : ZMod M → ℂ) k = coefficient f L (-(k.val:ℝ)/M) := by
  let term (n : ℕ) := (f n:ℂ)*phase ((n:ℝ)*(-(k.val:ℝ)/M))
  have hchar (x : ZMod M) : ZMod.stdAddChar (-(x*k)) = phase ((x.val:ℝ)*(-(k.val:ℝ)/M)) := by
    have hcast : ((-((x.val:ℤ)*(k.val:ℤ)) : ℤ):ZMod M) = -(x*k) := by simp
    rw [←hcast,ZMod.stdAddChar_coe]
    unfold phase
    push_cast
    congr 1
    ring
  calc
    _ = ∑ x : ZMod M, (if x.val<L then term x.val else 0) := by
      rw [ZMod.dft_apply]
      apply sum_congr rfl
      intro x _
      rw [smul_eq_mul,hchar]
      by_cases hx : x.val<L
      · simp only [extend,hx,ite_true,term]; ring
      · simp only [extend,hx,ite_false,mul_zero]
    _ = ∑ n ∈ range M, (if n<L then term n else 0) := by
      apply sum_bij (fun x _ => x.val)
      · intro x _; exact mem_range.mpr x.val_lt
      · intro _ _ _ _ h; exact ZMod.val_injective _ h
      · intro n hn; exact ⟨(n:ZMod M), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
      · intro x _; rfl
    _ = _ := by
      rw [←sum_filter]
      have hh : (range M).filter (fun n => n<L) = range L := by ext n; simp; omega
      rw [hh]; rfl

end Erdos142FourierIncrement
