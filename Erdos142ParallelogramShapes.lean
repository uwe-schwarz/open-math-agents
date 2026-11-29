import Erdos142Kloosterman
import Erdos142SiftShift

/-! For all but O(p^(3/4)) shapes, a dense subset of a prime field has at
least its random-density count of affine copies of that parallelogram.
The constants below retain the dependence on the density. -/
noncomputable section
namespace Erdos142ParallelogramShapes
open Finset ZMod Erdos142FourierPairs Erdos142Sifting Erdos142Kloosterman
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def fiber (S : Finset (ZMod p)) (d : ZMod p) := S.filter (fun x=>x+d∈S)

/-- Count the placements (x,d), d≠0, of (0,1,l,l+1) in S. -/
def count (S : Finset (ZMod p)) (l : ZMod p) : ℕ :=
  ∑d∈nz p,diffCount (fiber S d) (l*d)

def avg (S : Finset (ZMod p)) : ℝ := (∑l:ZMod p,(count S l:ℝ))/p

private def freq (S : Finset (ZMod p)) (k : ZMod p) : ℝ :=
  ∑d∈nz p,‖dft (indicator (fiber S d)) (k/d)‖^2

/-- Explicit affine interpretation in terms of ordered placements (d,x).
The same parametrization covers shapes with repeated entries. -/
theorem placements (S : Finset (ZMod p)) (l : ZMod p) :
    count S l=(((nz p) ×ˢ (univ : Finset (ZMod p))).filter
      (fun z=>z.2∈S ∧ z.2+z.1∈S ∧ z.2+l*z.1∈S ∧ z.2+(l+1)*z.1∈S)).card := by
  rw [card_eq_sum_ones,sum_filter,sum_product]
  apply sum_congr rfl
  intro d _
  unfold diffCount
  rw [sum_boole]
  congr 1
  ext x
  simp [fiber,add_mul,add_assoc,and_assoc]

private theorem both (S : Finset (ZMod p)) (d t : ZMod p) :
    diffCount (fiber S d) t=diffCount (fiber S t) d := by
  unfold diffCount; congr 1; ext x
  simp [fiber,add_assoc,add_comm t d,and_assoc,and_left_comm]

private theorem sum_fiber (S : Finset (ZMod p)) : ∑d:ZMod p,(fiber S d).card=S.card^2 := by
  have b := pairs_by_difference S S (fun _=>(1:ℝ))
  simp [Erdos142Sifting.pairs,←pow_two] at b
  exact_mod_cast b.symm

theorem dft_diff (U : Finset (ZMod p)) (k : ZMod p) :
    dft (fun t=>(diffCount U t:ℂ)) k=(‖dft (indicator U) k‖^2:ℝ) := by
  have h := Erdos142Unbalancing.dft_autocorr (Erdos142Bohr.ind U) k
  have co : (fun x=>(Erdos142Bohr.ind U x:ℂ))=indicator U := by
    funext x; by_cases m : x∈U <;> simp [Erdos142Bohr.ind,indicator,m]
  simpa only [Erdos142SiftShift.autocorr_indicator,Complex.ofReal_natCast,co] using h

private theorem dft_count (S : Finset (ZMod p)) (k : ZMod p) :
    dft (fun l=>(count S l:ℂ)) k=(freq S k:ℂ) := by
  rw [dft_apply]
  simp only [count,freq,
    Nat.cast_sum,smul_eq_mul,mul_sum,Complex.ofReal_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have dn : d≠0 := (mem_erase.mp hd).1
  rw [←dft_diff,dft_apply]
  have e := Equiv.sum_comp (Equiv.mulRight₀ d dn)
    (fun x=>stdAddChar (-(x*(k/d)))*(diffCount (fiber S d) x:ℂ))
  apply Eq.trans _ e
  exact sum_congr rfl (fun l _=>by simp only [Equiv.mulRight₀_apply]; congr 2; field_simp)

private theorem parseval_pair (f g : ZMod p→ℂ) :
    (p:ℂ)*(∑x,f x*g x)=∑k,dft f (-k)*dft g k := by
  simp only [dft_apply f,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have inv := congrFun (dft_dft g) (-x)
  simp only [neg_neg,smul_eq_mul] at inv
  rw [mul_left_comm,←inv,dft_apply,mul_sum]
  exact sum_congr rfl (fun k _=>by rw [show -(k* -x)= -(x* -k) by ring]; ring)

private theorem pair_bound (B : Finset (ZMod p)) {b : ZMod p} (bn : b≠0) :
    ‖∑d:ZMod p,kernel b d*(diffCount B d:ℂ)‖≤bound p*B.card := by
  have r := parseval_pair (kernel b) (fun d=>(diffCount B d:ℂ))
  have size : ‖(p:ℂ)*(∑d:ZMod p,kernel b d*(diffCount B d:ℂ))‖≤bound p*energy (dft (indicator B)) := by
    rw [r,energy,mul_sum]
    apply (norm_sum_le ..).trans (sum_le_sum (fun k _=>?_))
    rw [norm_mul,dft_diff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    gcongr; exact norm_transform bn _
  rw [norm_mul,Complex.norm_natCast,energy_dft,energy_indicator,mul_left_comm] at size
  exact (mul_le_mul_iff_right₀ (show 0<(p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).mp size

/-- The Fourier spectrum of the unnormalized shape count is nonnegative.
Away from zero it is bounded by (1+K(p))|S|², where K(p)=O(p^(3/4)). -/
theorem nonzero_bound (S : Finset (ZMod p)) {k : ZMod p} (kn : k≠0) :
    ‖dft (fun l=>(count S l:ℂ)) k‖≤(1+bound p)*S.card^2 := by
  have z0 (t : ZMod p) : (∑d∈nz p,kernel (-(k*t)) d*(diffCount (fiber S t) d:ℂ))=
      ∑d:ZMod p,kernel (-(k*t)) d*(diffCount (fiber S t) d:ℂ) := by
    apply sum_subset (subset_univ _); intro d _ out
    have dz : d=0 := by by_contra n; exact out (mem_erase.mpr ⟨n,mem_univ _⟩)
    simp [dz,kernel]
  have swap : (freq S k:ℂ)=∑t:ZMod p,∑d:ZMod p,kernel (-(k*t)) d*(diffCount (fiber S t) d:ℂ) := by
    simp only [freq,Complex.ofReal_sum]
    have ex (d : ZMod p) : ((‖dft (indicator (fiber S d)) (k/d)‖^2:ℝ):ℂ)=
        ∑t:ZMod p,stdAddChar (-(t*(k/d)))*(diffCount (fiber S d) t:ℂ) := by
      rw [←dft_diff,dft_apply]; rfl
    simp_rw [ex]; rw [sum_comm (s:=nz p)]; apply sum_congr rfl
    intro t _
    rw [←z0]
    apply sum_congr rfl
    intro d hd
    simp only [kernel,ite_eq_right (mem_erase.mp hd).1,both S d t]
    congr 2; ring
  let F (t : ZMod p) := ∑d:ZMod p,kernel (-(k*t)) d*(diffCount (fiber S t) d:ℂ)
  have first : ‖F 0‖≤(S.card:ℝ)^2 := calc
    _ ≤ ∑d:ZMod p,((fiber S d).card:ℝ) := by
      apply (norm_sum_le ..).trans (sum_le_sum (fun d _=>?_))
      simp only [kernel,mul_zero,neg_zero,zero_div,AddChar.map_zero_eq_one,diffCount,fiber,norm_mul,Complex.norm_natCast]
      split_ifs <;> simp
    _ = _ := by exact_mod_cast sum_fiber S
  have others : ∀t∈nz p,‖F t‖≤bound p*(fiber S t).card := fun t ht=>pair_bound _ (neg_ne_zero.mpr (mul_ne_zero kn (mem_erase.mp ht).1))
  have total : (∑t∈nz p,((fiber S t).card:ℝ))≤S.card^2 := by
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (subset_univ (nz p)) (f:=fun t=>(fiber S t).card)
      (fun _ _ _=>Nat.zero_le _)).trans_eq (sum_fiber S)
  rw [dft_count,swap,←sum_erase_add univ F (mem_univ 0)]
  apply (norm_add_le ..).trans
  have row := (norm_sum_le (nz p) F).trans (sum_le_sum others)
  rw [←mul_sum] at row
  change ‖∑t∈nz p,F t‖+‖F 0‖≤_
  have bp : 0≤bound p := Real.sqrt_nonneg _
  nlinarith only [row,first,mul_le_mul_of_nonneg_left total bp]

private theorem zero_count (S : Finset (ZMod p)) : count S 0=∑d∈nz p,(fiber S d).card := by
  simp [count,diffCount]

private theorem zero_le (S : Finset (ZMod p)) : count S 0≤S.card^2 := by
  rw [zero_count]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ (nz p)) (fun _ _ _=>Nat.zero_le _)).trans_eq (sum_fiber S)

private theorem freq_zero (S : Finset (ZMod p)) : freq S 0=(p:ℝ)*avg S := by
  have e := congrArg Complex.re (dft_count S 0)
  rw [dft_apply_zero,Complex.re_sum,Complex.ofReal_re] at e
  have pn : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa [avg,mul_div_cancel₀ _ pn,mul_div_cancel_left₀ _ pn] using e.symm

/-- The actual mean is at least the square of the density of distinct
ordered pairs, in the normalization of the shape count. -/
theorem avg_floor (S : Finset (ZMod p)) :
    ((S.card:ℝ)^2-S.card)^2≤(p:ℝ)^2*avg S := by
  have e := sum_erase_add univ (fun d=>(fiber S d).card) (mem_univ (0:ZMod p))
  have ff : fiber S 0=S := by ext x; simp [fiber]
  rw [ff,sum_fiber] at e
  have e' : (∑d∈nz p,((fiber S d).card:ℝ))+S.card=(S.card:ℝ)^2 := by exact_mod_cast e
  have h := sq_sum_le_card_mul_sum_sq (s:=nz p) (f:=fun d=>((fiber S d).card:ℝ))
  have z (B : Finset (ZMod p)) : dft (indicator B) 0=(B.card:ℂ) := by simp [dft_apply_zero,indicator]
  have f0 : (∑d∈nz p,((fiber S d).card:ℝ)^2)=freq S 0 := by simp [freq,z]
  have n : ((nz p).card:ℝ)≤p := by exact_mod_cast (card_le_univ (nz p)).trans_eq (ZMod.card p)
  have up := h.trans (mul_le_mul_of_nonneg_right n (sum_nonneg (fun _ _=>sq_nonneg _)))
  rw [f0,freq_zero] at up
  rw [show (S.card:ℝ)^2-S.card=∑d∈nz p,((fiber S d).card:ℝ) by linarith]
  nlinarith only [up]

/-- Squared deviations of all parallelogram shapes from their common mean. -/
theorem variance (S : Finset (ZMod p)) :
    (∑l:ZMod p,((count S l:ℝ)-avg S)^2)≤(1+bound p)*S.card^4 := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have nn (k) : 0≤freq S k := sum_nonneg (fun _ _=>sq_nonneg _)
  have all : (∑k:ZMod p,freq S k)=(p:ℝ)*count S 0 := by
    have eq := congrFun (dft_dft (fun x=>(count S x:ℂ))) 0
    rw [dft_apply_zero] at eq
    simp only [dft_count,neg_zero,smul_eq_mul] at eq
    exact_mod_cast eq
  have sq : (∑k:ZMod p,(freq S k)^2)=(p:ℝ)*∑l:ZMod p,(count S l:ℝ)^2 := by
    have eq := energy_dft (fun l=>(count S l:ℂ))
    simpa [energy,dft_count,Real.norm_eq_abs,sq_abs] using eq
  have est : (∑k∈nz p,(freq S k)^2)≤((1+bound p)*S.card^2)*((p:ℝ)*count S 0) := calc
    _ ≤ ∑k∈nz p,((1+bound p)*S.card^2)*freq S k := by
      apply sum_le_sum
      intro k hk
      have h := nonzero_bound S (mem_erase.mp hk).1
      rw [dft_count,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn _)] at h
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h (nn _)
    _ ≤ _ := by
      rw [←mul_sum,←all]
      apply mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _=>nn x))
      exact mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (sq_nonneg _)
  have split := sum_erase_add univ (fun k=>(freq S k)^2) (mem_univ (0:ZMod p))
  rw [sq,freq_zero] at split
  change (∑k∈nz p,(freq S k)^2)+_= _ at split
  have summed : (∑l:ZMod p,(count S l:ℝ))=p*avg S := by dsimp [avg]; field_simp
  have id : (∑l:ZMod p,((count S l:ℝ)-avg S)^2) =
     (∑l:ZMod p,(count S l:ℝ)^2)-p*(avg S)^2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,summed]
    simp [ZMod.card]; ring
  rw [id]
  apply (mul_le_mul_iff_right₀ pp).mp
  have lb : (count S 0:ℝ)≤S.card^2 := by exact_mod_cast zero_le S
  have bp : 0≤bound p := Real.sqrt_nonneg _
  have cost := mul_le_mul_of_nonneg_left lb
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one bp) (sq_nonneg (S.card:ℝ))) pp.le)
  nlinarith only [est,split,cost]

/-- Uniform in the shape set and in the original subset of the field. -/
theorem deficient (S T : Finset (ZMod p)) {δ : ℝ} (dn : 0≤δ)
    (low : ∀l∈T,(count S l:ℝ)≤(1-δ)*avg S) :
    T.card*(δ*avg S)^2≤(1+bound p)*S.card^4 := by
  have mn : 0≤avg S := by unfold avg; positivity
  calc
    _ = ∑_l∈T,(δ*avg S)^2 := by simp
    _ ≤ ∑l∈T,((count S l:ℝ)-avg S)^2 := by
      apply sum_le_sum
      intro l hl
      have h : δ*avg S≤avg S-count S l := by linarith only [low l hl]
      nlinarith only [pow_le_pow_left₀ (mul_nonneg dn mn) h 2]
    _ ≤ ∑l:ZMod p,((count S l:ℝ)-avg S)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
    _ ≤ _ := variance S

/-- For each fixed nonzero difference, the deficient shapes remove at most
one actual difference witness per exceptional shape. -/
theorem lost_witnesses (S T : Finset (ZMod p)) (z : ZMod p) {d : ZMod p} (dn : d≠0) :
    ((fiber S d).filter (fun t=>(t-z)/d∈T)).card≤T.card := by
  let B := (fiber S d).filter (fun t=>(t-z)/d∈T)
  let map (t : ZMod p) := (t-z)/d
  have inj : Function.Injective map := fun a b eq=>sub_left_inj.mp ((div_left_inj₀ dn).mp eq)
  have sub : B.image map⊆T := image_subset_iff.mpr (fun t ht=>(mem_filter.mp ht).2)
  exact (card_image_of_injective B inj).symm.le.trans (card_le_card sub)

end Erdos142ParallelogramShapes
