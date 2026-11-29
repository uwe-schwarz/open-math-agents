import Erdos142Kloosterman
import Erdos142Unbalancing

/-! Parallelogram shape variance for arbitrary signed real weights.
All sums use counting measure. -/
noncomputable section
namespace Erdos142WeightedParallelograms
open Finset ZMod Erdos142FourierPairs Erdos142Kloosterman Erdos142Unbalancing
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def ens (f : ZMod p→ℝ) := ∑x,f x^2
def row (f : ZMod p→ℝ) (d x : ZMod p) := f x*f (x-d)
def shape (f : ZMod p→ℝ) (r : ZMod p) := ∑d∈nz p,corr (row f d) (row f d) (r*d)
def avg (f : ZMod p→ℝ) := (∑r,shape f r)/(p:ℝ)
def freq (f : ZMod p→ℝ) (k : ZMod p) := ∑d∈nz p,‖dft (fun x=>(row f d x:ℂ)) (k/d)‖^2

private theorem real_energy (f : ZMod p→ℝ) : energy (fun x=>(f x:ℂ))=ens f := by
  simp [energy,ens,Real.norm_eq_abs]

private theorem row_swap (f : ZMod p→ℝ) (d t : ZMod p) :
    corr (row f d) (row f d) t=corr (row f t) (row f t) d := by
  apply sum_congr rfl
  intro x _
  simp only [row]
  rw [show x-t-d=x-d-t by abel]
  ring

private theorem sum_rows (f : ZMod p→ℝ) : (∑t,ens (row f t))=(ens f)^2 := by
  unfold ens row
  rw [sum_comm,pow_two]
  simp_rw [mul_pow,←mul_sum]
  have sites (x:ZMod p) : (∑t:ZMod p,f (x-t)^2)=∑t,f t^2 := by
    simpa only [Equiv.subLeft_apply] using (Equiv.subLeft x).sum_comp (fun t=>f t^2)
  simp_rw [sites,←sum_mul]

private theorem autocorr_zero (f : ZMod p→ℝ) : corr f f 0=ens f := by simp [corr,ens,pow_two]

private theorem zero_shape (f : ZMod p→ℝ) : shape f 0≤(ens f)^2 := by
  simp only [shape,zero_mul,autocorr_zero,←sum_rows f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sum_nonneg (fun _ _=>sq_nonneg _))

theorem dft_shape (f : ZMod p→ℝ) (k : ZMod p) :
    dft (fun r=>(shape f r:ℂ)) k=(freq f k:ℂ) := by
  rw [dft_apply]
  simp only [shape,freq,Complex.ofReal_sum,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have dn : d≠0 := (mem_erase.mp hd).1
  rw [←dft_autocorr,dft_apply]
  have e := Equiv.sum_comp (Equiv.mulRight₀ d dn)
    (fun l=>stdAddChar (-(l*(k/d)))*(corr (row f d) (row f d) l:ℂ))
  apply Eq.trans _ e
  exact sum_congr rfl (fun l _=>by simp only [Equiv.mulRight₀_apply]; congr 2; field_simp)

private theorem pair_bound (f : ZMod p→ℝ) {b : ZMod p} (bn : b≠0) :
    ‖∑d:ZMod p,kernel b d*(corr f f d:ℂ)‖≤bound p*ens f := by
  let g (d:ZMod p) : ℂ := (corr f f d:ℂ)
  have eq : (p:ℂ)*(∑x,kernel b x*g x)=∑k,dft (kernel b) (-k)*dft g k := by
    simp only [dft_apply (kernel b),smul_eq_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have inv := congrFun (dft_dft g) (-x)
    rw [dft_apply,neg_neg] at inv
    simp only [smul_eq_mul] at inv
    rw [mul_left_comm,←inv,mul_sum]
    exact sum_congr rfl (fun k _=>by rw [show -(k* -x)= -(x* -k) by ring]; ring)
  have w : ‖(p:ℂ)*(∑x,kernel b x*g x)‖≤bound p*energy (dft (fun x=>(f x:ℂ))) := by
    rw [eq,energy,mul_sum]
    apply (norm_sum_le ..).trans (sum_le_sum (fun k _=>?_))
    simp only [g,norm_mul,dft_autocorr,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm]
    exact mul_le_mul_of_nonneg_right (norm_transform bn _) (sq_nonneg _)
  rw [norm_mul,Complex.norm_natCast,energy_dft,real_energy,mul_left_comm] at w
  exact (mul_le_mul_iff_right₀ (show 0<(p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).mp w

theorem nonzero_bound (f : ZMod p→ℝ) {k : ZMod p} (kn : k≠0) :
    freq f k≤(1+bound p)*(ens f)^2 := by
  let F (t:ZMod p) := ∑d:ZMod p,kernel (-(k*t)) d*(corr (row f t) (row f t) d:ℂ)
  have z0 (t : ZMod p) : (∑d∈nz p,kernel (-(k*t)) d*(corr (row f t) (row f t) d:ℂ))=F t := by
    apply sum_subset (subset_univ _); intro d _ out
    have dz : d=0 := by by_contra n; exact out (mem_erase.mpr ⟨n,mem_univ _⟩)
    simp [dz,kernel]
  have swap : (freq f k:ℂ)=∑t:ZMod p,F t := by
    simp only [freq,Complex.ofReal_sum]
    have ex (d : ZMod p) : ((‖dft (fun x=>(row f d x:ℂ)) (k/d)‖^2:ℝ):ℂ)=
        ∑t:ZMod p,stdAddChar (-(t*(k/d)))*(corr (row f d) (row f d) t:ℂ) := by
      rw [←dft_autocorr,dft_apply]; rfl
    simp_rw [ex]; rw [sum_comm (s:=nz p)]; apply sum_congr rfl
    intro t _
    rw [←z0]
    apply sum_congr rfl
    intro d hd
    simp only [kernel,ite_eq_right (mem_erase.mp hd).1,row_swap f d t]
    congr 2; ring
  have first : ‖F 0‖≤(ens f)^2 := calc
    _ ≤ ∑d:ZMod p,ens (row f d) := by
      apply (norm_sum_le ..).trans (sum_le_sum (fun d _=>?_))
      rw [←row_swap,autocorr_zero]
      have nn : 0≤ens (row f d) := sum_nonneg (fun _ _=>sq_nonneg _)
      simp only [kernel,mul_zero,neg_zero,zero_div,AddChar.map_zero_eq_one,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
      split_ifs <;> simp [nn]
    _ = _ := sum_rows f
  have others : ∀t∈nz p,‖F t‖≤bound p*ens (row f t) := fun t ht=>
    pair_bound _ (neg_ne_zero.mpr (mul_ne_zero kn (mem_erase.mp ht).1))
  have total : (∑t∈nz p,ens (row f t))≤(ens f)^2 := by
    rw [←sum_rows]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
  have nn : 0≤freq f k := sum_nonneg (fun _ _=>sq_nonneg _)
  have tr := norm_add_le (∑t∈nz p,F t) (F 0)
  have add := sum_erase_add univ F (mem_univ (0:ZMod p))
  change (∑t∈nz p,F t)+F 0=_ at add
  rw [add,←swap,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn] at tr
  have ww := (norm_sum_le (nz p) F).trans (sum_le_sum others)
  rw [←mul_sum] at ww
  have bp : 0≤bound p := Real.sqrt_nonneg _
  linarith only [tr,ww,first,mul_le_mul_of_nonneg_left total bp]

theorem variance (f : ZMod p→ℝ) :
    (∑l:ZMod p,(shape f l-avg f)^2)≤(1+bound p)*(ens f)^4 := by
  have nn (k) : 0≤freq f k := sum_nonneg (fun _ _=>sq_nonneg _)
  have all : (∑k:ZMod p,freq f k)=(p:ℝ)*shape f 0 := by
    have eq := congrFun (dft_dft (fun x=>(shape f x:ℂ))) 0
    rw [dft_apply_zero] at eq
    simp only [dft_shape,neg_zero,smul_eq_mul] at eq
    exact_mod_cast eq
  have sq : (∑k:ZMod p,(freq f k)^2)=(p:ℝ)*∑l:ZMod p,(shape f l)^2 := by
    have eq := energy_dft (fun l=>(shape f l:ℂ))
    simpa [energy,dft_shape,Real.norm_eq_abs,sq_abs] using eq
  have est : (∑k∈nz p,(freq f k)^2)≤((1+bound p)*(ens f)^2)*((p:ℝ)*shape f 0) := calc
    _ ≤ ∑k∈nz p,((1+bound p)*(ens f)^2)*freq f k := by
      apply sum_le_sum
      intro k hk
      rw [pow_two (freq f k)]; exact mul_le_mul_of_nonneg_right (nonzero_bound f (mem_erase.mp hk).1) (nn _)
    _ ≤ _ := by
      rw [←mul_sum,←all]
      apply mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _=>nn x))
      exact mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (sq_nonneg _)
  have split := sum_erase_add univ (fun k=>(freq f k)^2) (mem_univ (0:ZMod p))
  have summed : (∑l:ZMod p,shape f l)=p*avg f := by dsimp [avg]; field_simp [show (p:ℝ)≠0 by exact_mod_cast (Fact.out:p.Prime).ne_zero]
  have f0 : freq f 0=(p:ℝ)*avg f := by
    have h := congrArg Complex.re (dft_shape f 0); simp [dft_apply_zero] at h; linarith only [h,summed]
  rw [sq,f0] at split
  change (∑k∈nz p,(freq f k)^2)+_= _ at split
  have id : (∑l:ZMod p,(shape f l-avg f)^2) =
     (∑l:ZMod p,(shape f l)^2)-p*(avg f)^2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,summed]
    simp [ZMod.card]; ring
  rw [id]
  apply (mul_le_mul_iff_right₀ (show 0<(p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).mp
  have bp : 0≤bound p := Real.sqrt_nonneg _
  have cost := mul_le_mul_of_nonneg_left (zero_shape f)
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one bp) (sq_nonneg (ens f))) (Nat.cast_nonneg p))
  nlinarith only [est,split,cost]

/-- Exact zeroth Fourier mode, including the omitted zero-difference
term. This identity also applies when the real weight changes sign. -/
theorem fourth_mean (f : ZMod p→ℝ) :
    (∑k:ZMod p,‖dft (fun x=>(f x:ℂ)) k‖^4)=(p:ℝ)*(p*avg f+(ens f)^2) := by
  have pn : (p:ℝ)≠0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have mass (g:ZMod p→ℝ) : (∑t,corr g g t)=(∑z,g z)^2 := by
    dsimp [corr]
    rw [sum_comm]
    simp_rw [←mul_sum]
    have shift (z:ZMod p) : (∑t,g (z-t))=∑t,g t := by
      simpa only [Equiv.subLeft_apply] using (Equiv.subLeft z).sum_comp g
    simp_rw [shift,←sum_mul,pow_two]
  have all : (p:ℝ)*avg f=∑d∈nz p,(corr f f d)^2 := by
    rw [avg,mul_div_cancel₀ _ pn]
    unfold shape
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    have e := Equiv.sum_comp (Equiv.mulRight₀ d (mem_erase.mp hd).1)
      (corr (row f d) (row f d))
    simpa only [Equiv.mulRight₀_apply,row,corr] using e.trans (mass (row f d))
  have base := sum_erase_add univ (fun d:ZMod p=>(corr f f d)^2) (mem_univ 0)
  change (∑d∈nz p,(corr f f d)^2)+_= _ at base
  rw [←all,autocorr_zero] at base
  rw [base]
  have e := energy_dft (fun x=>(corr f f x:ℂ))
  simpa only [energy,dft_autocorr,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm,sq_abs,
    ←pow_mul,show 2*2=4 by decide] using e

end Erdos142WeightedParallelograms
