import Erdos142KMResultSix

/-! A quantitative relative Roth threshold uniform in the base and all coefficients. -/

noncomputable section
namespace Erdos142RelativeRate
set_option maxRecDepth 8192
open Finset Real Erdos142General

/-- Logarithmic size budget in the sixth-root density increment. -/
def budget (t : ℝ) : ℝ := ((10:ℝ)^172)^6*t^6*(1+log t)

private theorem budget_mono {x y : ℝ} (hx : 1≤x) (hxy : x≤y) : budget x≤budget y := by
  unfold budget
  have lx := log_nonneg hx
  have ly := log_le_log (by linarith : 0<x) hxy
  gcongr

private theorem interval_size {N : ℕ} {u : ℝ} (hp : 0<N) (h : (N:ℝ) ≤ u*Erdos142General.r 3 N) :
    log N ≤ budget (1+log (4*u)) := by
  obtain ⟨P,hP,hlo,hhi,A,ne,sz,free⟩ := Erdos142BohrUpper.exists_prime_cap N hp
  let : Fact P.Prime := ⟨hP⟩
  have ap : 0<(A.card:ℝ) := by exact_mod_cast ne.card_pos
  have hcap := Erdos142KMResultSix.cyclic P hP (by omega) A ne free
  change log P ≤ budget (1+log ((P:ℝ)/A.card)) at hcap
  have hsz : Erdos142General.r 3 N = A.card := (Erdos142BohrUpper.r_three_eq_roth N).trans sz.symm
  rw [hsz] at h
  have hu : (1:ℝ)≤(P:ℝ)/A.card :=
    (one_le_div ap).mpr (by exact_mod_cast (show A.card≤P by simpa [ZMod.card] using A.card_le_univ))
  have rel : (P:ℝ)/A.card ≤ 4*u := (div_le_iff₀ ap).mpr (by
    have upper : (P:ℝ)≤4*N := by exact_mod_cast hhi
    nlinarith only [upper,h])
  exact (log_le_log (by exact_mod_cast hp) (by exact_mod_cast (by omega : N≤P))).trans
    (hcap.trans (budget_mono (by linarith [log_nonneg hu]) (by linarith [log_le_log (by positivity : 0<(P:ℝ)/A.card) rel])))


/-- Inputs to the two-scale bound: density of the ambient fiber, an ambient
integer upper bound, and a loss-two upper bound at a shorter interval length. -/
structure Bounds (q N a b d E g : ℕ) : Prop where
  mass : N ≤ q^E*b
  ambient : a ≤ Erdos142General.r 3 N
  slice : ∀ M : ℕ, 0<M → (2*d*M)^g≤q → M*a ≤ 2*Erdos142General.r 3 M*b

/-- Explicit nested logarithmic threshold. -/
theorem relative_size {q N a b d E g : ℕ} (hd : 0<d) (hb : 0<b) (hn : 0<N) (qpos : 0<q)
    (data : Bounds q N a b d E g) {u : ℝ} (hu : 1≤u) (hit : (b:ℝ)≤u*a) :
    log N ≤ budget (1+log (4*u)+(E:ℝ)*((g:ℝ)*(log (2*d:ℕ)+budget (1+log (8*u))+2))) := by
  let v := budget (1+log (8*u))
  have base : 1≤1+log (8*u) := by linarith [log_nonneg (by linarith : 1≤8*u)]
  have vp : 0≤v := by
    have := log_nonneg base
    dsimp [v,budget]
    positivity
  let M := ⌈exp (v+1)⌉₊
  have lo : exp (v+1) ≤ (M:ℝ) := Nat.le_ceil _
  have mpos : (0:ℝ)<M := (exp_pos _).trans_le lo
  have hM : 0<M := by exact_mod_cast mpos
  have mc : v<log M := by linarith [(le_log_iff_exp_le mpos).mpr lo]
  have mm : log M≤v+2 := by
    have hi : (M:ℝ)< exp (v+1)+1 := Nat.ceil_lt_add_one (by positivity)
    have ep : 1≤exp (v+1) := one_le_exp_iff.mpr (by linarith)
    apply (log_le_iff_le_exp mpos).mpr
    rw [show v+2=(v+1)+1 by ring,exp_add]
    nlinarith only [hi,ep,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos (v+1)).le]
  have u0 : 0≤u := by linarith
  have npos : (0:ℝ)<b := by exact_mod_cast hb
  have small : q < (2*d*M)^g := by
    by_contra! large
    have hh := data.slice M hM large
    have hreal : (M:ℝ)*(a:ℝ) ≤
        2*(Erdos142General.r 3 M:ℝ)*(b:ℝ) := by exact_mod_cast hh
    have den : (M:ℝ)≤(2*u)*Erdos142General.r 3 M := by
      apply le_of_mul_le_mul_right (a:=(b:ℝ)) _ npos
      nlinarith only [mul_le_mul_of_nonneg_left hit mpos.le,mul_le_mul_of_nonneg_left hreal u0]
    have hh' := interval_size hM den
    rw [show (4:ℝ)*(2*u)=8*u by ring] at hh'
    exact mc.not_ge hh'
  have qp : (0:ℝ)<q := by exact_mod_cast qpos
  have dpos : 0<2*d := by positivity
  have lq : log q ≤ (g:ℝ)*(log (2*d:ℕ)+v+2) := by
    have h := log_le_log qp (by exact_mod_cast small.le : (q:ℝ)≤((2*d*M)^g:ℕ))
    push_cast only [Nat.cast_pow,Nat.cast_mul] at h
    rw [log_pow,log_mul (by exact_mod_cast Nat.ne_of_gt dpos) mpos.ne'] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast only [Nat.cast_mul]
    linarith only [mm]
  have powr : (N:ℝ) ≤ (q:ℝ)^E*(b:ℝ) := by exact_mod_cast data.mass
  have ar : (a:ℝ) ≤ Erdos142General.r 3 N := by exact_mod_cast data.ambient
  have pden : (N:ℝ)≤(u*(q:ℝ)^E)*(Erdos142General.r 3 N:ℝ) := by
    have a := hit.trans (mul_le_mul_of_nonneg_left ar u0)
    nlinarith only [powr,mul_le_mul_of_nonneg_left a (pow_nonneg qp.le E)]
  have result := interval_size hn pden
  rw [show 4*(u*(q:ℝ)^E)=4*u*(q:ℝ)^E by ring, log_mul (by positivity) (by positivity),log_pow] at result
  apply result.trans
  apply budget_mono
  · have l4 := log_nonneg (by linarith : 1≤4*u)
    have lq0 := log_nonneg (by exact_mod_cast qpos : (1:ℝ)≤q)
    linarith only [l4,mul_nonneg (Nat.cast_nonneg (α:=ℝ) E) lq0]
  · have eb := mul_le_mul_of_nonneg_left lq (Nat.cast_nonneg (α:=ℝ) E)
    linarith


/-- Fixed shape parameters give a uniform power of the logarithmic inverse density. -/
theorem uniform_size (d E g : ℕ) (hd : 0<d) : ∃ C : ℝ, 1≤C ∧
    ∀ (q N a b : ℕ), 0<q → 0<N → 0<b → Bounds q N a b d E g →
      ∀ u : ℝ, 1≤u → (b:ℝ)≤u*a → let h := 1+log (8*u)
      log N ≤ C*h^36*(1+log h)^7 := by
  let K : ℝ := ((10:ℝ)^172)^6
  let F : ℝ := (E:ℝ)*(g:ℝ)
  let l := log (2*d:ℕ)
  let C₀ := 1+F*(l+K+2)
  have K1 : 1≤K := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have Fp : 0≤F := by dsimp [F]; positivity
  have lp : 0≤l := log_nonneg (by exact_mod_cast (by positivity : 0<2*d))
  have C1 : 1≤C₀ := by dsimp [C₀]; nlinarith only [mul_nonneg Fp (show 0≤l+K+2 by linarith)]
  have lc := log_nonneg C1
  refine ⟨K*C₀^6*(log C₀+8),?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ C1)) (by linarith)
  intro q N a b qpos hn hb data u hu hit
  let h := 1+log (8*u)
  let ell := 1+log h
  have h1 : 1≤h := by dsimp [h]; linarith [log_nonneg (by linarith : 1≤8*u)]
  have hp : 0<h := by linarith
  have ell1 : 1≤ell := by dsimp [ell]; linarith [log_nonneg h1]
  have ellp : 0<ell := by linarith
  have factor : 1≤h^6*ell := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) ell1
  have hle : h≤h^6*ell :=
    (show h≤h^6 by simpa using pow_le_pow_right₀ h1 (by decide : 1≤6)).trans
      (le_mul_of_one_le_right (by positivity) ell1)
  let y := 1+log (4*u)+F*(l+budget h+2)
  have y1 : 1≤y := by
    have z : 1≤1+log (4*u) := by linarith [log_nonneg (by linarith : 1≤4*u)]
    have bp : 0≤budget h := by change 0≤K*h^6*ell; positivity
    dsimp only [y]
    linarith only [z,mul_nonneg Fp (show 0≤l+budget h+2 by linarith)]
  have h4 : 1+log (4*u) ≤ h := by
    dsimp [h]
    linarith [log_le_log (by linarith : 0<4*u) (by linarith : 4*u≤8*u)]
  have yb : y≤C₀*(h^6*ell) := by
    have a : l+budget h+2 ≤ (l+K+2)*(h^6*ell) := by
      change l+K*h^6*ell+2 ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left factor (show 0≤l+2 by linarith)]
    dsimp only [y,C₀]
    nlinarith only [h4,hle,mul_le_mul_of_nonneg_left a Fp]
  have ly : 1+log y ≤ (log C₀+8)*ell := by
    have z := log_le_log (by linarith : 0<y) yb
    rw [log_mul (by linarith) (by positivity),log_mul (by positivity) ellp.ne',log_pow] at z
    have w := log_le_sub_one_of_pos ellp
    have u := mul_le_mul_of_nonneg_left ell1 lc
    dsimp only [ell] at *
    norm_num only [Nat.cast_ofNat] at z
    linarith only [z,w,u,log_nonneg h1]
  have est := relative_size hd hb hn qpos data hu hit
  have yy : log N ≤ budget y := by
    convert est using 2
    dsimp only [y,h,F,l]
    ring
  apply yy.trans
  unfold budget
  change K*y^6*(1+log y) ≤ K*C₀^6*(log C₀+8)*h^36*ell^7
  calc
    _ ≤ K*(C₀*(h^6*ell))^6*((log C₀+8)*ell) := by
      have yl : 0≤1+log y := by linarith [log_nonneg y1]
      gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,←pow_mul,show (6:ℕ)*6=36 by decide,show ell^7=ell^6*ell from pow_succ ell 6]
      have swap (a b c d e f : ℝ) : a*(b*(c*d))*(e*f)=a*b*e*c*(d*f) := by ac_rfl
      exact swap K (C₀^6) (h^36) (ell^6) (log C₀+8) ell


/-- Quantitative relative Roth estimate from the two-scale counting bounds. -/
theorem uniform_roth (d E g : ℕ) (hd : 0<d) : ∃ C : ℝ, 1≤C ∧
    ∀ q N a b : ℕ, 0<q → 4≤N → a≤b → Bounds q N a b d E g →
      let n := log N
      (a:ℝ) ≤ 8*exp (1-(n/(C*(1+log n)^7))^((36:ℝ)⁻¹))*(b:ℝ) := by
  obtain ⟨C,C1,bound⟩ := uniform_size d E g hd
  refine ⟨C,C1,?_⟩
  intro q N a b qp four sub data
  let n := log N
  by_cases ap : 0<a
  · have bp := ap.trans_le sub
    have ep : 0<(a:ℝ) := by exact_mod_cast ap
    have xp : 0<(b:ℝ) := by exact_mod_cast bp
    let u : ℝ := b/a
    have u1 : 1≤u := (one_le_div ep).mpr (by exact_mod_cast sub)
    have hit : (b:ℝ)=u*a := (div_mul_cancel₀ (b:ℝ) ep.ne').symm
    let h := 1+log (8*u)
    have h1 : 1≤h := by dsimp [h]; linarith [log_nonneg (by linarith : 1≤8*u)]
    have n1 : 1≤n := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0<N))).mpr
      (exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3≤N)))
    have den1 : 1≤C*(1+log n)^7 := one_le_mul_of_one_le_of_one_le C1
      (one_le_pow₀ (by linarith [log_nonneg n1] : 1≤1+log n))
    have dp : 0<C*(1+log n)^7 := by linarith
    have root : (n/(C*(1+log n)^7))^((36:ℝ)⁻¹) ≤ h := by
      apply (rpow_inv_le_iff_of_pos (by positivity) (by linarith) (by norm_num : (0:ℝ)<36)).mpr
      rw [show (36:ℝ)=(36:ℕ) by norm_num,rpow_natCast,div_le_iff₀ dp]
      by_cases hn : h≤n
      · have est := bound q N a b qp (by omega) bp data u u1 hit.le
        have el : 1+log h ≤ 1+log n := by linarith only [log_le_log (by linarith : 0<h) hn]
        apply est.trans
        calc
          C*h^36*(1+log h)^7 ≤ C*h^36*(1+log n)^7 := by have hh := log_nonneg h1; gcongr <;> linarith
          _ = _ := by ac_rfl
      · have hpow : h≤h^36 := by simpa using pow_le_pow_right₀ h1 (by decide : 1≤36)
        exact ((le_of_not_ge hn).trans hpow).trans (le_mul_of_one_le_right (by positivity) den1)
    let t := (n/(C*(1+log n)^7))^((36:ℝ)⁻¹)
    have eb : exp (t-1) ≤ 8*u := (le_log_iff_exp_le (by linarith : 0<8*u)).mp (by dsimp [h,t] at *; linarith only [root])
    have prod := mul_le_mul_of_nonneg_left eb (exp_pos (1-t)).le
    rw [←exp_add,show 1-t+(t-1)=0 by ring,exp_zero] at prod
    change (a:ℝ) ≤ 8*exp (1-t)*(b:ℝ)
    rw [hit]
    nlinarith only [mul_le_mul_of_nonneg_right prod ep.le]
  · have az : a=0 := by omega
    simp only [az,Nat.cast_zero]
    positivity

end Erdos142RelativeRate
