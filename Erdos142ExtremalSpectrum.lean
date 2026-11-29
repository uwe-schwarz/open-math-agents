import Erdos142SumCoupling
import Erdos142FourierPairs

/-! A collection of strongly biased Fourier coefficients forces a large subset
with a small sumset. Combined with interval compression this bounds the whole
strong spectrum of a relative extremizer. -/
noncomputable section
namespace Erdos142ExtremalSpectrum
open Finset ZMod Erdos142FourierPairs Erdos142General
open scoped ComplexConjugate Pointwise

def phase {p : ℕ} [NeZero p] (k x : ZMod p) : ℂ := stdAddChar (-(k*x))

private theorem phase_norm {p : ℕ} [NeZero p] (k x : ZMod p) : ‖phase k x‖=1 := by
  simp [phase,stdAddChar_apply]

private theorem phase_add {p : ℕ} [NeZero p] (k x y : ZMod p) : phase k (x+y)=phase k x*phase k y := by
  simp [phase,mul_add,AddChar.map_add_eq_mul,mul_comm]

private theorem real_sq {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (u.re+v.re)^2 ≤ 2 + 2*(u*v).re := by
  have a := Complex.sq_norm u
  have b := Complex.sq_norm v
  rw [hu,one_pow] at a
  rw [hv,one_pow] at b
  simp only [Complex.normSq_apply] at a b
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (u.im-v.im)]

private theorem oriented (w : ℂ) : ∃ c : ℂ, ‖c‖=1 ∧ (c*w).re=‖w‖ := by
  by_cases hw : w=0
  · subst w; exact ⟨1,by simp,by simp⟩
  have hp : 0<‖w‖ := norm_pos_iff.mpr hw
  refine ⟨conj w/(‖w‖:ℂ),by simp [hp.ne'],?_⟩
  rw [show conj w/(‖w‖:ℂ)*w=(w*conj w)/(‖w‖:ℂ) by ring,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,
    mul_div_cancel_right₀ _ (by exact_mod_cast hp.ne'),Complex.ofReal_re]

/-- If the mean absolute normalized Fourier coefficient on Γ is at least
s, one can retain a fraction (s−t)/(1−t) on a set with a uniform sumset
bound, for any t>1/√2. -/
theorem extract {p : ℕ} [NeZero p] (A Γ : Finset (ZMod p)) {s t : ℝ}
    (ht : 0<t) (ht' : 0<2*t^2-1) (hΓ : Γ.Nonempty)
    (bias : s*Γ.card*A.card ≤ ∑ k∈Γ, ‖∑ x∈A, phase k x‖) :
    ∃ B⊆A, (s-t)*A.card≤(1-t)*B.card ∧
      (2*t^2-1)^2*Γ.card*(B+B).card ≤ p := by
  classical
  let n : ℝ := Γ.card
  have hn : 0<n := by unfold n; exact_mod_cast hΓ.card_pos
  choose c hc ha using fun k : ZMod p => oriented (∑ x∈A,phase k x)
  let w (k x : ZMod p) := c k * phase k x
  have wn (k x) : ‖w k x‖=1 := by simp [w,hc,phase_norm]
  let score (x : ZMod p) := ∑ k∈Γ,(w k x).re
  have top (x) : score x ≤ n := calc
    _ ≤ ∑_k∈Γ,(1:ℝ) := sum_le_sum (fun k _ => (Complex.re_le_norm _).trans (wn k x).le)
    _ = _ := by simp [n]
  have all : s*n*A.card≤∑x∈A,score x := by
    calc
      _ ≤ _ := bias
      _ = ∑k∈Γ, ∑x∈A,(w k x).re := by
        apply sum_congr rfl
        intro k _
        rw [←ha,←Complex.re_sum,←mul_sum]
      _ = _ := sum_comm
  let B := A.filter (fun x => t*n≤ score x)
  have large : (s-t)*A.card≤(1-t)*B.card := by
    have sub : B⊆A := filter_subset .. 
    have hb := sum_sdiff sub (f:=score)
    have upper := sum_le_sum (s:=B) (fun x _ => top x)
    have lower := sum_le_sum (s:=A\B) (fun x hx =>
      show score x≤t*n from
        (not_le.mp (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))).le)
    simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at upper lower
    apply le_of_mul_le_mul_left (a:=n) _ hn
    nlinarith
  let f (k : ZMod p) := if k∈Γ then (c k)^2 else 0
  have dft_eq (u : ZMod p) : dft f u=∑k∈Γ,(c k)^2*phase k u := by
    simp only [dft_apply,f,smul_eq_mul,mul_ite,mul_zero,←sum_filter,phase,filter_mem_eq_inter,
      univ_inter]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  have energy_f : energy f=n := by
    simp [energy,f,apply_ite (fun x : ℂ => ‖x‖),ite_pow,hc,n]
  have each (u : ZMod p) (hu : u∈B+B) : (2*t^2-1)*n≤‖dft f u‖ := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hu
    have xlo := (mem_filter.mp hx).2
    have zlo := (mem_filter.mp hz).2
    have lo : 2*t*n≤∑ k∈Γ, ((w k x).re+(w k z).re) := by
      rw [sum_add_distrib]; change _≤ score x+score z; linarith
    have hsq := sq_sum_le_card_mul_sum_sq (s:=Γ) (f:=fun k => (w k x).re+(w k z).re)
    have per (k) : ((w k x).re+(w k z).re)^2 ≤ 2+2*((c k)^2*phase k (x+z)).re := by
      have e : w k x*w k z=(c k)^2*phase k (x+z) := by unfold w; rw [phase_add]; ring
      simpa only [e] using real_sq (wn k x) (wn k z)
    have hh := sum_le_sum (s:=Γ) (fun k _ => per k)
    rw [sum_add_distrib,←mul_sum,←Complex.re_sum,←dft_eq,sum_const,nsmul_eq_mul] at hh
    have sqlo := pow_le_pow_left₀ (show 0≤2*t*n by positivity) lo 2
    have prod := mul_le_mul_of_nonneg_left hh hn.le
    change _ ≤ n*_ at hsq
    change _ ≤ n*((n:ℝ)*2+_) at prod
    have re : (2*t^2-1)*n≤(dft f (x+z)).re := by
      apply le_of_mul_le_mul_left (a:=n) _ hn
      nlinarith
    exact re.trans (Complex.re_le_norm _)
  have contrib := sum_le_sum (s:=B+B) (fun k hk =>
    pow_le_pow_left₀ (mul_nonneg ht'.le hn.le) (each k hk) 2)
  have full : (∑ k∈B+B,‖dft f k‖^2)≤ energy (dft f) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [energy_dft,energy_f] at full
  rw [sum_const,nsmul_eq_mul] at contrib
  refine ⟨B,filter_subset ..,large,?_⟩
  apply le_of_mul_le_mul_right (a:=n) _ hn
  change _*n≤(p:ℝ)*n
  exact (show (2*t^2-1)^2*Γ.card*(B+B).card*n=(B+B).card*((2*t^2-1)*n)^2 by
    dsimp [n]; ring) ▸ contrib.trans full

/-- Explicit form for an interval. A list averaging at least 4/5 of the
maximal Fourier coefficient yields a model of size m with both bounds. -/
theorem interval {k p N : ℕ} [NeZero p] (hk : 3≤k) (hP : 2*N≤p)
    (A : Finset ℕ) (fit : A⊆range N) (free : APFree k A)
    (Γ : Finset (ZMod p)) (hΓ : Γ.Nonempty)
    (bias : (4/5:ℝ)*Γ.card*A.card ≤ ∑u∈Γ,‖∑x∈A,phase u (x:ZMod p)‖) :
    ∃ m, A.card≤10*r k (32*m) ∧ Γ.card*m≤64*p := by
  classical
  let X := A.image (fun x : ℕ => (x:ZMod p))
  have val (x) (hx : x∈A) : (x:ZMod p).val=x := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := mem_range.mp (fit hx); omega)]
  have inj : Set.InjOn (fun x : ℕ => (x:ZMod p)) ↑A := by
    intro x hx y hy e
    simpa only [val x hx,val y hy] using congrArg ZMod.val e
  have size : X.card=A.card := card_image_of_injOn inj
  have bias' : (4/5:ℝ)*Γ.card*X.card≤∑u∈Γ,‖∑x∈X,phase u x‖ := by
    simpa only [X,card_image_of_injOn inj,sum_image inj] using bias
  obtain ⟨B,sub,dense,small⟩ := extract X Γ (s:=4/5) (t:=3/4) (by norm_num) (by norm_num) hΓ bias'
  let D := B.image ZMod.val
  have hD : D⊆A := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hb)
    rwa [val a ha]
  have sizeD : D.card=B.card := card_image_of_injective _ (ZMod.val_injective p)
  have target : D+D⊆(B+B).image ZMod.val := by
    intro s hs
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hs
    obtain ⟨b,hb,eb⟩ := mem_image.mp hx
    obtain ⟨c,hc,ec⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨b+c,add_mem_add hb hc,?_⟩
    rw [ZMod.val_add,eb,ec,Nat.mod_eq_of_lt]
    have := mem_range.mp (fit (hD hx))
    have := mem_range.mp (fit (hD hz))
    omega
  have msmall := (card_le_card target).trans card_image_le
  have bound := Erdos142SumsetModel.sumset_bound hk D (fun a d hit => free a d (fun j hj => hD (hit j hj)))
  have lift := r_mono k (Nat.mul_le_mul_left 32 msmall)
  rw [size] at dense
  have five : A.card≤5*B.card := by exact_mod_cast (show (A.card:ℝ)≤5*B.card by linarith)
  have small' : Γ.card*(B+B).card≤64*p := by
    exact_mod_cast (show (Γ.card:ℝ)*(B+B).card≤64*p by linarith)
  exact ⟨(B+B).card,by omega,small'⟩

/-- An interval maximum (or a fixed fraction of it) has bounded absolute
strong spectrum, independent of both N and the density of the maximum.
The explicit parameter j only measures the fraction retained. -/
theorem bounded {k p N j : ℕ} [NeZero p] (hk : 3≤k) (hP : 2*N≤p) (hp : p≤4*N)
    (A : Finset ℕ) (fit : A⊆range N) (free : APFree k A)
    (large : 10*r k N < 2^j*A.card)
    (Γ : Finset (ZMod p)) (hΓ : Γ.Nonempty)
    (bias : (4/5:ℝ)*Γ.card*A.card ≤ ∑u∈Γ,‖∑x∈A,phase u (x:ZMod p)‖) :
    Γ.card<8192*3^j := by
  obtain ⟨m,size,small⟩ := interval hk hP A fit free Γ hΓ bias
  have grow : ∀ i w, 2^i*r k w≤r k (3^i*w) := by
    intro i w
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*w))
  have wide : N<3^j*(32*m) := by
    by_contra! h
    have gg := (grow j (32*m)).trans (r_mono k h)
    have ss := Nat.mul_le_mul_left (2^j) size
    nlinarith
  have pos := hΓ.card_pos
  have H := Nat.mul_lt_mul_of_pos_right wide pos
  have G := Nat.mul_le_mul_left (32*3^j) small
  have P := Nat.mul_le_mul_left (32*3^j*64) hp
  have e : Γ.card*N < 8192*3^j*N := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right e

open Erdos142SumCoupling

private theorem paired_phase {p : ℕ} [NeZero p] (A : Finset ℕ) (σ : ℕ→ℕ)
    (hσ : ∀ x∈A, σ x∈A ∧ σ (σ x)=x) (u : ZMod p) (c : ℂ) (hc : ‖c‖=1)
    (orient : (c*(∑ x∈A,phase u x)).re=‖∑ x∈A,phase u x‖) :
    2*‖∑ x∈A,phase u x‖^2-(A.card:ℝ)^2 ≤
      A.card*∑ s∈A+A, row A σ s * (c^2*phase u s).re := by
  let w (x : ℕ) := c*phase u x
  have wn (x) : ‖w x‖=1 := by simp [w,hc,phase_norm]
  have same : ∑ x∈A,(w (σ x)).re=∑ x∈A,(w x).re := by
    apply sum_bij' (fun x _=>σ x) (fun x _=>σ x)
    · exact fun x hx=>(hσ x hx).1
    · exact fun x hx=>(hσ x hx).1
    · exact fun x hx=>(hσ x hx).2
    · exact fun x hx=>(hσ x hx).2
    · intros; rfl
  have total : ∑ x∈A,((w x).re+(w (σ x)).re)=2*‖∑ x∈A, phase u x‖ := by
    rw [sum_add_distrib,same,←Complex.re_sum,show (∑ x∈A,w x)=c*∑ x∈A,phase u x by
      rw [mul_sum],orient,two_mul]
  have per (x : ℕ) : ((w x).re+(w (σ x)).re)^2 ≤ 2+2*(c^2*phase u (↑(x+σ x:ℕ))).re := by
    have eq : w x*w (σ x)=c^2*phase u (↑(x+σ x:ℕ)) := by rw [Nat.cast_add,phase_add]; dsimp [w]; ring
    simpa only [eq] using real_sq (wn x) (wn (σ x))
  have point := sum_le_sum (s:=A) (fun x _=>per x)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at point
  have cs := sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun x=> (w x).re+(w (σ x)).re)
  rw [total] at cs
  rw [cross A σ (fun x hx=>(hσ x hx).1) (fun s=>(c^2*phase u s).re)]
  nlinarith only [cs,mul_le_mul_of_nonneg_left point (Nat.cast_nonneg A.card : (0:ℝ)≤A.card)]

private theorem lift_parseval {p : ℕ} [NeZero p] (S : Finset ℕ)
    (fit : ∀ s∈S, s<p) (f : ℕ→ℝ) :
    (∑ u : ZMod p, ‖∑ s∈S, (f s:ℂ)*phase u s‖^2) = p*∑ s∈S, (f s)^2 := by
  let T := S.image (fun s : ℕ=>(s:ZMod p))
  let g (v : ZMod p) : ℂ := if v∈T then f v.val else 0
  have val (s) (hs : s∈S) : (s:ZMod p).val=s := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (fit s hs)]
  have inj : Set.InjOn (fun s : ℕ=>(s:ZMod p)) ↑S := fun x hx y hy eq => by
    simpa only [val x hx,val y hy] using congrArg ZMod.val eq
  have ft (u : ZMod p) : dft g u=∑ s∈S,(f s:ℂ)*phase u s := by
    simp only [dft_apply,smul_eq_mul,g,mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [show T=S.image (fun s : ℕ=>(s:ZMod p)) by rfl,sum_image inj]
    exact sum_congr rfl (fun s hs=>by rw [val s hs]; simp [phase,mul_comm])
  have en : energy g = ∑ s∈S,(f s)^2 := by
    simp only [energy,g,apply_ite (fun x : ℂ => ‖x‖),ite_pow,norm_zero,zero_pow (by decide : 2≠0),
      ←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [show T=S.image (fun s : ℕ=>(s:ZMod p)) by rfl,sum_image inj]
    exact sum_congr rfl (fun s hs=>by simp [val s hs,Real.norm_eq_abs,sq_abs])
  have h := energy_dft g
  rw [en] at h
  simpa only [energy,ft] using h

/-- The total squared excess above the Fourier threshold 1/√2, summed over
all frequencies. For a fixed-fraction extremizer and p comparable with N
this bounds the normalized excess by an absolute constant depending on that fraction. -/
theorem excess {k N p : ℕ} [NeZero p] (hk : 3≤k) (hN : 0<N) (hp : 2*N≤p)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) :
    (N:ℝ)*(∑ u : ZMod p, (max 0 (2*‖∑ x∈A,phase u x‖^2-(A.card:ℝ)^2))^2)
      ≤ 131072*p*(A.card:ℝ)^2*(r k N:ℝ)^2 := by
  obtain ⟨L,size,matched,bound⟩ := diffuse hk hN A fit cap
  let S := A+A
  have fits (s : ℕ) (hs : s∈S) : s<p := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    have := mem_range.mp (fit hx)
    have := mem_range.mp (fit hy)
    omega
  have one (u : ZMod p) :
      N*max 0 (2*‖∑ x∈A,phase u x‖^2-(A.card:ℝ)^2) ≤
        A.card*‖∑ s∈S,(load A L s:ℂ)*phase u s‖ := by
    obtain ⟨c,hc,orient⟩ := oriented (∑ x∈A,phase u x)
    let t := 2*‖∑ x∈A,phase u x‖^2-(A.card:ℝ)^2
    let f (s : ℕ) := (c^2*phase u s).re
    have all (M : List (ℕ→ℕ)) (ok : ∀ σ∈M, ∀ x∈A, σ x∈A ∧ σ (σ x)=x) :
        (M.length:ℝ)*t ≤ A.card*∑ s∈S,load A M s*f s := by
      induction M with
      | nil => simp [load]
      | cons σ M ih =>
        have first := paired_phase A σ (ok σ List.mem_cons_self) u c hc orient
        have rest := ih (fun g hg=>ok g (List.mem_cons_of_mem _ hg))
        change t ≤ A.card*∑ s∈S,row A σ s * f s at first
        simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,load,sum_add_distrib,mul_add]
        linarith only [first,rest]
    have lower := all L matched
    have eq : (∑ s∈S,load A L s*f s)=
        (c^2*∑ s∈S,(load A L s:ℂ)*phase u s).re := by
      rw [mul_sum,Complex.re_sum]
      refine sum_congr rfl (fun s _=>?_ )
      rw [show c^2*((load A L s:ℂ)*phase u s)=(load A L s:ℂ)*(c^2*phase u s) by ring]
      simp [f,Complex.mul_re]
    rw [size,eq] at lower
    have up := Complex.re_le_norm (c^2*∑ s∈S,(load A L s:ℂ)*phase u s)
    simp only [norm_mul,norm_pow,hc,one_pow,one_mul] at up
    by_cases sign : 0≤t
    · change (N:ℝ)*max 0 t≤_
      rw [max_eq_right sign]
      exact lower.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
    · change (N:ℝ)*max 0 t≤_
      rw [max_eq_left (le_of_not_ge sign),mul_zero]
      positivity
  have h := sum_le_sum (s:=(univ : Finset (ZMod p))) (fun u _=>pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg N) (le_max_left 0 _)) (one u) 2)
  simp only [mul_pow,←mul_sum,lift_parseval S fits] at h
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hN : (0:ℝ)<N)).mp
  nlinarith only [h,mul_le_mul_of_nonneg_left bound (show 0≤(A.card:ℝ)^2*p by positivity)]

end Erdos142ExtremalSpectrum
