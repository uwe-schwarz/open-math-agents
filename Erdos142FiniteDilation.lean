import Erdos142SubThreshold
import Erdos142PeriodicWindows
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Identification of a limiting density from finitely many dilation ratios

The variable here is logarithmic length. An actual dilation by a fixed
factor greater than one advances the variable by a positive constant. -/

namespace Erdos142FiniteDilation

open Set Filter
open scoped Topology

/-- If a finite set contains the continuous image of an interval, the two
endpoint values agree. -/
private theorem one_value {g : ℝ → ℝ} (continuous : Continuous g) {u v : ℝ} (uv : u≤v)
    {S : Finset ℝ} (choices : ∀t∈Icc u v, g t∈S) : g u = g v := by
  classical
  let I := g '' Icc u v
  have finite : I.Finite := S.finite_toSet.subset (by
    rintro _ ⟨t,ht,rfl⟩
    exact choices t ht)
  have connected : IsPreconnected I := isPreconnected_Icc.image g continuous.continuousOn
  by_contra ne
  exact connected.infinite_of_nontrivial ⟨g u,⟨u,left_mem_Icc.mpr uv,rfl⟩,
    g v,⟨v,right_mem_Icc.mpr uv,rfl⟩,ne⟩ finite

/-- The normalized profile has a limit by interval covering. If each point
on a tail can advance without changing this profile, and all points have a
forward transition with one of finitely many multiplicative changes, then
the entire continuous profile is constant. -/
theorem rigidity (g : ℝ → ℝ) (continuous : Continuous g) (L T h : ℝ) (hpos : 0<h)
    (limit : Tendsto g atTop (𝓝 L)) (palette : Finset ℝ)
    (rule : ∀x : ℝ, ∃y c, x+h≤y ∧ c∈palette ∧ g x=c*g y)
    (tail : ∀x : ℝ, T≤x → ∃y, x+h≤y ∧ g x=g y) : ∀x, g x=L := by
  classical
  have reach (x : ℝ) (hx : T≤x) (m : ℕ) : ∃ y : ℝ, x+m*h ≤ y ∧ g x=g y := by
    induction m with
    | zero => exact ⟨x,by simp,rfl⟩
    | succ m ih =>
      obtain ⟨y,hy,same⟩ := ih
      obtain ⟨z,hz,yz⟩ := tail y (by
        have : 0≤(m:ℝ)*h := by positivity
        linarith)
      refine ⟨z,?_,same.trans yz⟩
      push_cast
      nlinarith
  have flat : ∀x : ℝ, T≤x → g x=L := by
    intro x hx
    choose y hy values using reach x hx
    have top : Tendsto y atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨m,hm⟩ := exists_nat_gt ((b-x)/h)
      filter_upwards [eventually_ge_atTop m] with n hn
      have c : (b-x)/h < (n:ℝ) := hm.trans_le (by exact_mod_cast hn)
      exact (by linarith [(div_lt_iff₀ hpos).mp c] : b≤x+n*h).trans (hy n)
    have fixed : Tendsto (g ∘ y) atTop (𝓝 (g x)) := by
      simp [Function.comp_def,funext (fun n => (values n).symm)]
    exact tendsto_nhds_unique fixed (limit.comp top)
  have backwards (b : ℝ) (known : ∀ x : ℝ, b≤x → g x=L) : ∀x : ℝ, b-h≤x → g x=L := by
    intro x hx
    by_cases before : x≤b
    · have same := one_value continuous before (S:=palette.image (fun c => c*L)) (by
        intro t ht
        obtain ⟨y,c,hy,hc,eq⟩ := rule t
        have yl := known y (by linarith [ht.1])
        exact Finset.mem_image.mpr ⟨c,hc,by rw [eq,yl]⟩)
      exact same.trans (known b le_rfl)
    · exact known x (by linarith)
  have all (n : ℕ) : ∀x : ℝ, T-n*h≤x → g x=L := by
    induction n with
    | zero => simpa using flat
    | succ n ih =>
      have step := backwards (T-n*h) ih
      intro x hx
      apply step x
      push_cast at hx
      linarith
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-x)/h)
  apply all n x
  linarith [(div_lt_iff₀ hpos).mp hn]

open Erdos142General

/-- Cardinal shortfall at an integer multiple of a fixed input. -/
noncomputable def shortfall (k m n : ℕ) : ℝ := (m:ℝ)*r k n-r k (m*n)

private theorem nonneg {k : ℕ} (hk : 3≤k) (m n : ℕ) : 0≤shortfall k m n := by
  apply sub_nonneg.mpr
  exact_mod_cast Erdos142SubThreshold.multiples hk m n

/-- Fit independent upper estimates for several blocks of width m*n into
a larger interval, with a remainder comprising whole input blocks. -/
theorem block {k : ℕ} (hk : 3≤k) (p m b n : ℕ) :
    (p:ℝ)*shortfall k m n ≤ shortfall k (p*m+b) n := by
  have split := r_add_le k (p*(m*n)) (b*n) (by omega)
  have first := Erdos142SubThreshold.multiples hk p (m*n)
  have last := Erdos142SubThreshold.multiples hk b n
  have scalar : (r k ((p*m+b)*n):ℝ) ≤ (p:ℝ)*r k (m*n)+(b:ℝ)*r k n := by
    exact_mod_cast (show r k ((p*m+b)*n) ≤ p*r k (m*n)+b*r k n by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega)
  unfold shortfall
  push_cast
  linarith

/-- Upper-control on the first J successive doubling losses bounds the
whole 2^J-block shortfall with its exact linear constant. -/
theorem dyadic {k : ℕ} (hk : 3≤k) (n J : ℕ) {e : ℝ} (en : 0≤e)
    (steps : ∀j<J, shortfall k 2 (2^j*n) ≤ e*(2*r k (2^j*n))) :
    shortfall k (2^J) n ≤ (J:ℝ)*e*((2^J:ℕ)*r k n) := by
  induction J with
  | zero => simp [shortfall]
  | succ J ih =>
    have prev := ih (fun i hi => steps i (by omega))
    have last := steps J (by omega)
    have size : (r k (2^J*n):ℝ) ≤ (2^J:ℕ)*r k n := by
      exact_mod_cast Erdos142SubThreshold.multiples hk (2^J) n
    have last' := last.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ)≤2)) en)
    have join : shortfall k (2^(J+1)) n = 2*shortfall k (2^J) n + shortfall k 2 (2^J*n) := by
      simp [shortfall,pow_succ',Nat.mul_assoc]
      ring
    rw [join]
    rw [pow_succ']
    push_cast at prev last' ⊢
    linarith

/-- When the starting doubling deficit is at least d and the next J
successive ones are at most e, every integer multiplier up to 2^J has
relative deficit between 2d/3 and 2Je. -/
theorem simultaneous {k : ℕ} (hk : 3≤k) (n J m : ℕ) (hm : 2≤m) (fit : m≤2^J)
    {d e : ℝ} (dn : 0≤d) (en : 0≤e)
    (base : d*(2*r k n) ≤ shortfall k 2 n)
    (steps : ∀j<J, shortfall k 2 (2^j*n) ≤ e*(2*r k (2^j*n))) :
    (2/3:ℝ)*d*(m*r k n) ≤ shortfall k m n ∧
      shortfall k m n ≤ 2*J*e*(m*r k n) := by
  have pack (a b : ℕ) : (↑(a/b):ℝ)*shortfall k b n ≤ shortfall k a n := by
    have h := block hk (a/b) b (a%b) n
    rwa [Nat.div_add_mod'] at h
  have left := (mul_le_mul_of_nonneg_left base (by positivity : 0≤(↑(m/2):ℝ))).trans (pack m 2)
  have weight : (2:ℝ)*m≤3*(↑(m/2):ℝ)*2 := by exact_mod_cast (show 2*m≤3*(m/2)*2 by omega)
  have cap := dyadic hk n J en steps
  let p := 2^J/m
  have pp : 0<p := Nat.div_pos fit (by omega)
  have residue := Nat.mod_lt (2^J) (by omega : 0<m)
  have div := Nat.div_add_mod' (2^J) m
  change p*m+2^J%m=2^J at div
  have ml : m≤p*m := by simpa using Nat.mul_le_mul_right m (show 1≤p from pp)
  have length : (2^J:ℕ)≤2*(p*m) := by omega
  have upper := (pack (2^J) m).trans cap
  change (p:ℝ)*shortfall k m n ≤ _ at upper
  constructor
  · have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weight dn) (by positivity : (0:ℝ)≤r k n)
    linarith
  · apply le_of_mul_le_mul_left (a:= (p:ℝ)) _ (by exact_mod_cast pp)
    have len : (↑(2^J:ℕ):ℝ) ≤ 2*((p:ℝ)*m) := by exact_mod_cast length
    have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right len (by positivity : (0:ℝ)≤r k n))
      (by positivity : 0≤(J:ℝ)*e)
    linarith

open Finset Real Erdos142General.Periodic

private theorem telescope {k n : ℕ} (J : ℕ) :
    ∑ i∈range J, doublingLoss k (2^i*n) = log (density k n)-log (density k (2^J*n)) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ,ih]; simp only [doublingLoss,pow_succ',Nat.mul_assoc]; ring

/-- Every fixed dyadic span occurs at arbitrarily large scales with
arbitrarily small cumulative loss. -/
theorem quiet_dyadic {k : ℕ} (hk : 3≤k) (V M : ℕ) {e : ℝ} (ep : 0<e) :
    ∃ n : ℕ, M≤n ∧ 0<n ∧ log (density k n)-log (density k (2^V*n))<e := by
  let b := max M 1
  have bp : 0<b := by dsimp [b]; omega
  by_contra! no
  have chain (j : ℕ) : (j:ℝ)*e ≤ log (density k b)-log (density k (2^(V*j)*b)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let t := 2^(V*j)*b
      have sz : b≤t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have next := no t ((le_max_left M 1).trans sz) (bp.trans_le sz)
      rw [Nat.mul_succ,pow_add]
      have eq : (2^(V*j)*2^V)*b=2^V*t := by dsimp [t]; ring
      rw [eq]
      change e ≤ log (density k (2^(V*j)*b))-log (density k (2^V*t)) at next
      push_cast
      linarith
  obtain ⟨u,hu⟩ := exists_nat_gt ((log 2+4*sqrt ((V:ℝ)*log 2)+1)/e+1)
  have A : 0≤log 2 := log_nonneg (by norm_num)
  have B : 0≤sqrt ((V:ℝ)*log 2) := sqrt_nonneg _
  have up : (1:ℝ)≤u := by
    have z : 0≤(log 2+4*sqrt ((V:ℝ)*log 2)+1)/e := by positivity
    linarith
  have h := (chain (u^2)).trans ((telescope (V*(u^2))).symm ▸ sum_doublingLoss hk bp (V*(u^2)))
  push_cast at h
  have sq : sqrt (↑V * (u:ℝ)^2 * log 2) = (u:ℝ)*sqrt ((V:ℝ)*log 2) := by
    rw [show ↑V * (u:ℝ)^2 * log 2 = (u:ℝ)^2*((V:ℝ)*log 2) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rw [sq] at h
  have big : log 2+4*sqrt ((V:ℝ)*log 2)+1 < (u:ℝ)*e :=
    (div_lt_iff₀ ep).mp (by linarith)
  nlinarith only [h,mul_lt_mul_of_pos_right big (by linarith : 0<(u:ℝ)),
    mul_nonneg (sub_nonneg.mpr up) A,up]

private theorem density_cover {k u v : ℕ} (hk : 2≤k) (hu : 0<u) (hv : 0<v) :
    log (density k v)-log (density k u) ≤ (u:ℝ)/v := by
  have model := log_le_log (rho_pos (k:=k) hk u) (at_same_length hk hu)
  linarith [log_padding hk hv u]

/-- Entire multiplicative intervals of any fixed width have small doubling
loss, arbitrarily far out among the actual unrestricted integer extrema. -/
theorem quiet_interval {k : ℕ} (hk : 3≤k) (D M : ℕ) {e : ℝ} (ep : 0<e) :
    ∃ n : ℕ, M≤n ∧ 0<n ∧ ∀u, n≤u → u≤D*n → doublingLoss k u<e := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4/e)
  have ap : 0<a := by exact_mod_cast (show 0<(a:ℝ) by linarith [div_pos (by norm_num : (0:ℝ)<4) ep])
  obtain ⟨V,hV⟩ := pow_unbounded_of_one_lt (2*D*a*a:ℕ) (by decide : 1<(2:ℕ))
  obtain ⟨b,bM,bp,near⟩ := quiet_dyadic hk V M (e:=e/2) (by positivity)
  refine ⟨a*b,bM.trans (Nat.le_mul_of_pos_left _ ap),by positivity,?_⟩
  intro u hu hi
  have up : 0<u := lt_of_lt_of_le (by positivity : 0<a*b) hu
  have vp : 0<2^V*b := by positivity
  have estimate₁ := density_cover (k:=k) (by omega) bp up
  have estimate₂ := density_cover (k:=k) (by omega) (show 0<2*u by omega) vp
  have ea : 1/(a:ℝ)<e/4 := by
    have huge := (div_lt_iff₀ ep).mp ha
    rw [div_lt_div_iff₀ (by exact_mod_cast ap) (by norm_num)]
    linarith
  have lhs : (b:ℝ)/u ≤ 1/(a:ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast up) (by exact_mod_cast ap)]
    simpa [mul_comm] using (show (a:ℝ)*b≤u by exact_mod_cast hu)
  have far : (2*u)*a≤2^V*b := calc
    (2*u)*a ≤ (2*(D*(a*b)))*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
    _ = (2*D*a*a)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hV.le
  have rhs : ((2*u:ℕ):ℝ)/(2^V*b:ℕ) ≤ 1/(a:ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast vp) (by exact_mod_cast ap)]
    simpa only [one_mul] using (show (↑(2*u:ℕ):ℝ)*a≤↑(2^V*b:ℕ) by exact_mod_cast far)
  unfold doublingLoss
  linarith

end Erdos142FiniteDilation
