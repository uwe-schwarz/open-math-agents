import Erdos142FourierPairs

/-! The elementary p^(3/4) estimate for complete Kloosterman sums. -/
noncomputable section
namespace Erdos142Kloosterman
open Finset ZMod Erdos142FourierPairs
open scoped Classical ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

def nz (p : ℕ) [NeZero p] : Finset (ZMod p) := univ.erase 0

@[simp] private theorem mem_nz {x : ZMod p} : x∈nz p ↔ x≠0 := by simp [nz]

def kernel (b x : ZMod p) : ℂ := if x=0 then 0 else stdAddChar (b/x)

def K (a b : ZMod p) : ℂ := ∑x∈nz p,stdAddChar (a*x+b/x)

def bound (p : ℕ) : ℝ := Real.sqrt ((p:ℝ)+Real.sqrt (2*p^3))

/-- The elementary bound has fourth power at most 9p³. -/
theorem bound_fourth (p : ℕ) : (bound p)^4≤9*(p:ℝ)^3 := by
  by_cases zero : p=0
  · simp [zero,bound]
  have pos : (1:ℝ)≤p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have le : (p:ℝ)^2≤p^3 := by nlinarith only [mul_le_mul_of_nonneg_left pos (sq_nonneg (p:ℝ))]
  have r := Real.sq_sqrt (show 0≤2*(p:ℝ)^3 by positivity)
  have u := sq_nonneg ((p:ℝ)-Real.sqrt (2*p^3))
  unfold bound
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  nlinarith only [r,u,le,pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) 3]

private theorem k_dft (a b : ZMod p) : K a b=dft (kernel b) (-a) := by
  rw [dft_apply]
  simp only [kernel,smul_eq_mul,mul_ite,mul_zero]
  rw [←sum_subset (subset_univ (nz p)) (fun x _ hx=>by simp only [mem_nz,not_not] at hx; simp [hx])]
  apply sum_congr rfl
  intro x hx
  simp [mem_nz.mp hx,AddChar.map_add_eq_mul,mul_comm]

private theorem energy_k (b : ZMod p) : (∑a:ZMod p,‖K a b‖^2)≤(p:ℝ)^2 := by
  simp_rw [k_dft]
  rw [show (∑x:ZMod p,‖dft (kernel b) (-x)‖^2)=∑x:ZMod p,‖dft (kernel b) x‖^2 from
    by simpa only [Equiv.neg_apply] using Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x=>‖dft (kernel b) x‖^2)]
  change energy (dft (kernel b))≤_
  rw [energy_dft,pow_two]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  calc
    _ ≤ ∑_x : ZMod p,(1:ℝ) := sum_le_sum (fun x _=>by by_cases z : x=0 <;> simp [kernel,z,AddChar.norm_apply])
    _ = _ := by simp [ZMod.card]

private theorem permute_nz {α : Type*} [AddCommMonoid α] (e : ZMod p≃ZMod p)
    (ez : e 0=0) (f : ZMod p→α) : (∑x∈nz p,f (e x))=∑x∈nz p,f x := by
  apply sum_bij' (fun x _=>e x) (fun x _=>e.symm x)
  · intro x hx; exact mem_nz.mpr (fun h=>mem_nz.mp hx (e.injective (h.trans ez.symm)))
  · intro x hx; apply mem_nz.mpr; intro h; apply mem_nz.mp hx
    simpa [ez] using congrArg e h
  · simp
  · simp
  · simp

private theorem normalize {b : ZMod p} (hb : b≠0) (a : ZMod p) : K a b=K (a*b) 1 := by
  rw [K,←permute_nz (Equiv.mulLeft₀ b hb) (by simp) (fun x=>stdAddChar (a*x+b/x)),K]
  apply sum_congr rfl
  intro x hx
  have xn := mem_nz.mp hx
  simp only [Equiv.mulLeft₀_apply]
  congr 1
  field_simp

private theorem expansion (a b : ZMod p) :
    ((‖K a b‖^2:ℝ):ℂ)=∑t∈nz p,K (a*(t-1)) (b*(t⁻¹-1)) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',K,map_sum,mul_sum]
  simp only [K]
  rw [sum_comm (s:=nz p) (t:=nz p) (f:=fun t y=>stdAddChar (a*(t-1)*y+b*(t⁻¹-1)/y))]
  apply sum_congr rfl
  intro y hy
  have yn := mem_nz.mp hy
  rw [sum_mul,←permute_nz (Equiv.mulLeft₀ y yn) (by simp)
    (fun x=>stdAddChar (a*x+b/x)*conj (stdAddChar (a*y+b/y)))]
  apply sum_congr rfl
  intro t ht
  have tn := mem_nz.mp ht
  simp only [Equiv.mulLeft₀_apply,←AddChar.inv_apply_eq_conj,←AddChar.map_neg_eq_inv,←AddChar.map_add_eq_mul]
  congr 1
  field_simp; ring

private theorem fiber {a b : ZMod p} (an : a≠0) (bn : b≠0) (z : ZMod p) :
    (((nz p).erase 1).filter (fun t=>a*(t-1)*(b*(t⁻¹-1))=z)).card≤2 := by
  let F := ((nz p).erase 1).filter (fun t=>a*(t-1)*(b*(t⁻¹-1))=z)
  by_cases empty : F=∅
  · change F.card≤_; simp [empty]
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr empty
  have prop {u} (hu : u∈F) : u≠0 ∧ a*(u-1)*(b*(u⁻¹-1))=z :=
    ⟨mem_nz.mp (mem_erase.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
  have t0 := (prop ht).1
  have sub : F⊆{t,t⁻¹} := by
    intro u hu
    have u0 := (prop hu).1
    have eq := (prop hu).2.trans (prop ht).2.symm
    field_simp at eq
    have zero : (u-t)*(u*t-1)=0 := by linear_combination -eq
    have fac := mul_eq_zero.mp zero
    rcases fac with same|inv
    · simp [sub_eq_zero.mp same]
    · apply mem_insert_of_mem; apply mem_singleton.mpr; field_simp; exact sub_eq_zero.mp inv
  exact (card_le_card sub).trans (card_le_two ..)

set_option maxHeartbeats 800000 in
private theorem uniform' {a b : ZMod p} (an : a≠0) (bn : b≠0) : ‖K a b‖≤bound p := by
  let J := (nz p).erase 1
  let ℓ (t : ZMod p) := a*(t-1)*(b*(t⁻¹-1))
  have join (t : ZMod p) (ht : t∈J) : K (a*(t-1)) (b*(t⁻¹-1))=K (ℓ t) 1 := by
    apply normalize
    apply mul_ne_zero bn (sub_ne_zero.mpr ?_)
    exact fun e=>(mem_erase.mp ht).1 (inv_eq_one.mp e)
  have piece := sum_erase_add (nz p) (fun t=>K (a*(t-1)) (b*(t⁻¹-1))) (mem_nz.mpr one_ne_zero)
  have exc : ((‖K a b‖^2:ℝ):ℂ)=(∑t∈J,K (ℓ t) 1)+(nz p).card := by
    rw [expansion,←piece]
    rw [show a*(1-1)=0 by ring,show b*((1:ZMod p)⁻¹-1)=0 by simp,show K (0:ZMod p) 0=(nz p).card by simp [K]]
    exact congrArg (fun z:ℂ=>z+(nz p).card) (sum_congr rfl join)
  have total : (∑t∈J,‖K (ℓ t) 1‖^2)≤2*(p:ℝ)^2 := calc
    _ = ∑z:ZMod p,((J.filter (fun t=>ℓ t=z)).card:ℝ)*‖K z 1‖^2 := by
      rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=ℓ) (fun _ _=>mem_univ _) (fun t=>‖K (ℓ t) 1‖^2)]
      apply sum_congr rfl
      intro z _
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl (fun t ht=>by rw [(mem_filter.mp ht).2])
    _ ≤ 2*∑z:ZMod p,‖K z 1‖^2 := by
      rw [mul_sum]
      exact sum_le_sum (fun z _=>mul_le_mul_of_nonneg_right (by exact_mod_cast fiber an bn z) (sq_nonneg _))
    _ ≤ _ := by gcongr; exact energy_k 1
  have jc : (J.card:ℝ)≤p := by exact_mod_cast (card_le_univ J).trans_eq (ZMod.card p)
  have nc : ((nz p).card:ℝ)≤p := by exact_mod_cast (card_le_univ (nz p)).trans_eq (ZMod.card p)
  have S := sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun t=>‖K (ℓ t) 1‖)
  have CS : (∑t∈J,‖K (ℓ t) 1‖)^2≤2*p^3 := by
    have e := mul_le_mul jc total (sum_nonneg (fun _ _=>sq_nonneg _)) (Nat.cast_nonneg p)
    nlinarith only [S,e]
  have diag := norm_add_le (∑t∈J,K (ℓ t) 1) (((nz p).card:ℕ):ℂ)
  rw [←exc,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Complex.norm_natCast] at diag
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  linarith only [diag,nc,norm_sum_le J (fun t=>K (ℓ t) 1),(Real.le_sqrt (by positivity) (by positivity)).mpr CS]

/-- Elementary Fourier bound for the reciprocal kernel. -/
theorem norm_transform {b : ZMod p} (bn : b≠0) (k : ZMod p) : ‖dft (kernel b) k‖≤bound p := by
  rw [←neg_neg k,←k_dft (-k) b]
  by_cases kz : k=0
  · subst k
    have ex : K 0 b= -1 := by
      rw [normalize bn 0,zero_mul,K]
      simp only [zero_mul,zero_add,one_div]
      rw [show (∑x∈nz p,stdAddChar x⁻¹)=∑x∈nz p,stdAddChar x by simpa using permute_nz (Equiv.inv (ZMod p)) (by simp) stdAddChar]
      have all : ∑x:ZMod p,stdAddChar x=0 := by
        simpa using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1:ZMod p)≠0))
      have drop := sum_erase_add univ stdAddChar (mem_univ (0:ZMod p))
      change _= -1
      dsimp [nz]; rw [all,AddChar.map_zero_eq_one] at drop; linear_combination drop
    simp only [neg_zero,ex,norm_neg,norm_one]
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have pos : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
    linarith [Real.sqrt_nonneg (2*(p:ℝ)^3)]
  · exact uniform' (neg_ne_zero.mpr kz) bn

end Erdos142Kloosterman
