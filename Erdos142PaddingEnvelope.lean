import Erdos142PrimeWindows
import Erdos142WindowDP

/-! # Optimizing the guard in the periodic upper bound

A supporting affine function is available for each cutoff on the common
difference. Taking the infimum produces a concave majorant whose minimum
at each positive integer uses one of finitely many cutoffs.
-/
noncomputable section
namespace Erdos142PaddingEnvelope

open Finset Erdos142General Erdos142General.Periodic
open Filter Asymptotics
open scoped Topology Asymptotics

def line (k D : ℕ) (x : ℝ) : ℝ := (x+D)*rho k D

def upper (k : ℕ) (x : ℝ) : ℝ := ⨅ D : ℕ, line k D x

theorem majorizes {k n : ℕ} (hk : 2≤k) (hn : 0<n) :
    (r k n:ℝ)≤upper k n := by
  apply le_ciInf
  intro D
  have h := unrestricted_lower (k:=k) (n:=n) (D:=D) (by omega) (by omega)
  push_cast at h
  simpa only [line,mul_comm (rho k D)] using (div_le_iff₀ (by positivity)).mp h

theorem le_line {k : ℕ} (hk : 2≤k) {x : ℝ} (hx : 0≤x) (D : ℕ) :
    upper k x≤line k D x := by
  apply ciInf_le _ D
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact mul_nonneg (add_nonneg hx (Nat.cast_nonneg _)) (rho_pos hk _).le

/-- The same supporting line bounds both endpoints of any chord. -/
theorem chord {k : ℕ} (hk : 2≤k) {x y a b : ℝ} (hx : 0≤x) (hy : 0≤y)
    (ha : 0≤a) (hb : 0≤b) (ab : a+b=1) :
    a*upper k x+b*upper k y≤upper k (a*x+b*y) := by
  apply le_ciInf
  intro D
  calc
    _ ≤ a*line k D x+b*line k D y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_line hk hx D) ha)
        (mul_le_mul_of_nonneg_left (le_line hk hy D) hb)
    _ = line k D (a*x+b*y) := by
      dsimp [line]
      linear_combination (D:ℝ)*rho k D*ab

/-- Nine times the argument suffices as a finite search horizon for the
    optimal cutoff. The estimate uses the genuine ternary cap construction. -/
theorem attained {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    ∃D≤9*n, upper k n=line k D n := by
  classical
  obtain ⟨D,Dmem,least⟩ := (range (9*n+1)).exists_min_image
    (fun i=>line k i n) ⟨0,mem_range.mpr (by omega)⟩
  have first := least n (mem_range.mpr (by omega))
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have same := (le_div_iff₀ np).mp
    (show rho k n≤(r k n:ℝ)/n from at_same_length (by omega) hn)
  have cmp : line k D n≤2*r k n := first.trans (by dsimp [line]; linarith)
  have triple := Erdos142PrimeDilation.prime_dilation (p:=3) (by decide) hk n
  have nine := Erdos142PrimeDilation.prime_dilation (p:=3) (by decide) hk (3*n)
  norm_num at triple nine
  refine ⟨D,by have := mem_range.mp Dmem; omega,
    le_antisymm (le_line (by omega) np.le D) (le_ciInf (fun i=>?_))⟩
  by_cases small : i≤9*n
  · exact least i (mem_range.mpr (by omega))
  have grow := r_mono k (show 3*(3*n) ≤ i by omega)
  have big : (4:ℝ)*r k n≤r k i := by exact_mod_cast (show 4*r k n≤r k i by omega)
  have ip : 0 < i := by omega
  have pad := unrestricted_lower (k:=k) (n:=i) (D:=i) (by omega) (by omega)
  push_cast at pad
  have bound := (div_le_iff₀ (by positivity : (0:ℝ) < i+i)).mp pad
  have nonneg := mul_nonneg np.le (rho_pos (k:=k) (by omega) i).le
  exact cmp.trans (by dsimp [line]; nlinarith only [bound,big,nonneg])

/-- Select a minimizer using only the finite list of periodic density lines. -/
def guard (k n : ℕ) : ℕ :=
  ((range (9*n+1)).exists_min_image (fun i=>line k i n)
    ⟨0,mem_range.mpr (by omega)⟩).choose

theorem guard_spec {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    guard k n≤9*n ∧ upper k n=line k (guard k n) n := by
  obtain ⟨D,bound,support⟩ := attained hk hn
  unfold guard
  generalize_proofs h
  obtain ⟨mem,least⟩ := h.choose_spec
  refine ⟨by have := mem_range.mp mem; omega,le_antisymm (le_line (by omega) (by positivity) _) ?_⟩
  rw [support]
  exact least D (mem_range.mpr (by omega))

/-- Every supporting guard at an earlier positive integer is at most every
supporting guard at a later integer. This includes ties at either length. -/
theorem ordered {k n m D E : ℕ} (hk : 2≤k) (nm : n<m)
    (left : upper k n=line k D n) (right : upper k m=line k E m) : D≤E := by
  have one := le_line hk (Nat.cast_nonneg n) E
  have two := le_line hk (Nat.cast_nonneg m) D
  rw [left] at one
  rw [right] at two
  dsimp [line] at one two
  have span : (0:ℝ)<m-n := sub_pos.mpr (by exact_mod_cast nm)
  have slopes : rho k E≤rho k D := by
    by_contra! bad
    nlinarith only [mul_pos span (sub_pos.mpr bad),one,two]
  by_contra! bad
  have eqn := le_antisymm slopes (antitone_cutoff (k:=k) (by omega) bad.le)
  rw [eqn] at one
  have less : (E:ℝ)<D := by exact_mod_cast bad
  nlinarith only [mul_pos (sub_pos.mpr less) (rho_pos hk D),one]

/-- Integer numerator of a finite approximation using bounded-step words.
The parameter L controls the accuracy independently of the extremal number. -/
def numerator (k n L : ℕ) : ℕ :=
  ((range (9*n+1)).image (fun i=>(n+i)*localMax k i L)).min'
    ⟨_,mem_image_of_mem _ (mem_range.mpr (show 0<9*n+1 by omega))⟩

theorem finite_estimate {k n L : ℕ} (hk : 3≤k) (hn : 0<n) (hL : 0<L) :
    (L:ℝ)*upper k n≤numerator k n L ∧
    (numerator k n L:ℝ)≤((L:ℝ)+9*n)*upper k n := by
  let values := (range (9*n+1)).image (fun i=>(n+i)*localMax k i L)
  have occurs : numerator k n L∈values := Finset.min'_mem _ _
  obtain ⟨i,im,eqn⟩ := mem_image.mp occurs
  have high := local_upper (k:=k) (D:=i) (by omega) hL
  have lp : 0<(L:ℝ) := by exact_mod_cast hL
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have high' := (le_div_iff₀ lp).mp high
  obtain ⟨D,small,achieve⟩ := attained hk hn
  have low := local_lower (k:=k) (L:=L) (D:=D) (by omega) (by omega)
  push_cast at low
  have low' := (div_le_iff₀ (by positivity : 0<(L:ℝ)+D)).mp low
  have mem : (n+D)*localMax k D L∈values := mem_image_of_mem _ (mem_range.mpr (by omega))
  have least : numerator k n L≤(n+D)*localMax k D L := Finset.min'_le _ _ mem
  have nn : 0≤upper k n := (Nat.cast_nonneg (r k n)).trans (majorizes (by omega) hn)
  constructor
  · calc
      _ ≤ (L:ℝ)*line k i n := mul_le_mul_of_nonneg_left (le_line (by omega) np.le i) lp.le
      _ ≤ (((n+i)*localMax k i L:ℕ):ℝ) := by
        push_cast
        dsimp [line]
        nlinarith only [mul_le_mul_of_nonneg_left high' (by positivity : (0:ℝ)≤n+i)]
      _ = _ := by exact_mod_cast eqn
  · calc
      (numerator k n L:ℝ) ≤ (((n+D)*localMax k D L:ℕ):ℝ) := by exact_mod_cast least
      _ ≤ ((L:ℝ)+D)*line k D n := by
        push_cast
        dsimp [line]
        nlinarith only [mul_le_mul_of_nonneg_left low' (by positivity : (0:ℝ)≤n+D)]
      _ ≤ _ := by
        rw [←achieve]
        exact mul_le_mul_of_nonneg_right (add_le_add_right (by exact_mod_cast small) _) nn

/-- A critical window gives a dimensionless upper error of 1/(k−1). -/
theorem width_bound {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    (k-1:ℕ)*upper k n≤(k:ℝ)*r k n := by
  let D := (n-1)/(k-1)
  have kp : 0<k-1 := by omega
  have cut : (k-1)*D≤n-1 := by simpa [D,Nat.mul_comm] using Nat.div_mul_le_self (n-1) (k-1)
  have fit : n≤(k-1)*(D+1) := by
    have rem := Nat.mod_lt (n-1) kp
    have div := Nat.mod_add_div (n-1) (k-1)
    dsimp [D]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have est := rho_le_short_window (k:=k) (D:=D) (by omega) hn fit
  have bound := (le_div_iff₀ np).mp (show rho k D≤(r k n:ℝ)/n from est)
  have grow : ((k-1:ℕ):ℝ)*D≤n := by exact_mod_cast (show (k-1)*D≤n by omega)
  have eqn : ((k-1:ℕ):ℝ)+1=k := by exact_mod_cast (show k-1+1=k by omega)
  calc
    _ ≤ ((k-1:ℕ):ℝ)*line k D n :=
      mul_le_mul_of_nonneg_left (le_line (by omega) np.le D) (Nat.cast_nonneg _)
    _ ≤ (k:ℝ)*(rho k D*n) := by
      dsimp [line]
      rw [←eqn]
      nlinarith only [mul_le_mul_of_nonneg_right grow (rho_pos (k:=k) (by omega) D).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)

/-- A necessary condition for sharpness of the envelope at twice the input.
The two endpoints of the chord are a genuine cap and its prime residue lift. -/
theorem two_point {k p n : ℕ} (hp : p.Prime) (p3 : 3≤p) (pk : p≤k) (hn : 0<n) :
    (2*(p:ℝ)-3)*r k n≤((p:ℝ)-1)*upper k (2*n) := by
  let a : ℝ := ((p:ℝ)-2)/((p:ℝ)-1)
  let b : ℝ := 1/((p:ℝ)-1)
  have PP : (3:ℝ)≤p := by exact_mod_cast p3
  have den : 0<(p:ℝ)-1 := by linarith
  have ha : 0≤a := div_nonneg (by linarith) den.le
  have hb : 0≤b := by dsimp [b]; positivity
  have sum : a+b=1 := by dsimp [a,b]; field_simp; ring
  have arg : a*n+b*((p*n:ℕ):ℝ)=2*n := by dsimp [a,b]; push_cast; field_simp; ring
  have ch := chord (k:=k) (by omega) (x:=(n:ℝ)) (y:=((p*n:ℕ):ℝ))
    (by positivity) (by positivity) ha hb sum
  rw [arg] at ch
  have left := majorizes (k:=k) (by omega) hn
  have right := majorizes (k:=k) (by omega) (Nat.mul_pos hp.pos hn)
  have lift := Erdos142PrimeDilation.prime_dilation hp pk n
  have cast : ((p:ℝ)-1)*r k n≤r k (p*n) := by
    rw [←Nat.cast_one,←Nat.cast_sub (by omega : 1≤p)]
    exact_mod_cast lift
  have mid := (add_le_add (mul_le_mul_of_nonneg_left left ha)
    (mul_le_mul_of_nonneg_left (cast.trans right) hb)).trans ch
  have back := mul_le_mul_of_nonneg_left mid den.le
  calc
    _ = ((p:ℝ)-1)*(a*r k n+b*(((p:ℝ)-1)*r k n)) := by dsimp [a,b]; field_simp; ring
    _ ≤ _ := back

/-- Comparing optimal lines at the ends of a doubling bounds its entire
relative decrease by the two guard widths. -/
theorem supporting_slopes {k n D E : ℕ} (hk : 2≤k) (hn : 0<n)
    (first : upper k n=line k D n) (second : upper k (2*n)=line k E (2*n)) :
    (D:ℝ)/(2*(n+D)) ≤ 1-upper k (2*n)/(2*upper k n) ∧
    1-upper k (2*n)/(2*upper k n) ≤ (E:ℝ)/(2*(n+E)) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have up := (show 0<(r k n:ℝ) by exact_mod_cast r_pos hk hn).trans_le (majorizes hk hn)
  have one := le_line (k:=k) hk (show 0≤2*(n:ℝ) by positivity) D
  have two := le_line (k:=k) hk np.le E
  have dpos : 0<2*((n:ℝ)+D) := by positivity
  have epos : 0<2*((n:ℝ)+E) := by positivity
  have opos : 0<2*upper k n := by positivity
  constructor
  · rw [le_sub_iff_add_le',←le_sub_iff_add_le,div_le_iff₀ opos]
    rw [first]
    dsimp [line] at one ⊢
    field_simp [dpos.ne'] at *
    nlinarith only [one]
  · rw [sub_le_iff_le_add',←sub_le_iff_le_add,le_div_iff₀ opos]
    rw [second]
    dsimp [line] at two ⊢
    field_simp [epos.ne'] at *
    nlinarith only [mul_le_mul_of_nonneg_right two (show 0≤2*(n:ℝ)+E by positivity)]

/-- A guard supporting the envelope at a longer length controls the
ordinary maximum at n using the periodic density at cutoff n. -/
theorem across {k n m D : ℕ} (hk : 2≤k) (hn : 0<n) (hm : 0<m)
    (support : upper k m=line k D m) :
    upper k n≤(1+(D:ℝ)/n)*(1+(n:ℝ)/m)*((n:ℝ)*rho k n) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have long := le_line (k:=k) hk mp.le n
  rw [support] at long
  dsimp only [line] at long
  have shrink : (m:ℝ)*rho k D≤((m:ℝ)+n)*rho k n := by
    linarith [mul_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D) (rho_pos hk D).le]
  calc
    _ ≤ line k D n := le_line hk np.le D
    _ ≤ _ := by
      dsimp [line]
      field_simp
      nlinarith only [shrink]

/-- A support at scale m(n) with D(n) much smaller than n and n much
smaller than m(n) suffices for the unrestricted asymptotic equivalent. -/
theorem of_guards {k : ℕ} (hk : 3≤k) (m D : ℕ→ℕ)
    (pos : ∀ᶠ n in atTop, 0<m n)
    (support : ∀ᶠ n in atTop, upper k (m n)=line k (D n) (m n))
    (short : Tendsto (fun n : ℕ=>(D n:ℝ)/n) atTop (𝓝 0))
    (long : Tendsto (fun n : ℕ=>(n:ℝ)/m n) atTop (𝓝 0)) :
    (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n) := by
  have npos : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ)*rho k n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (by exact_mod_cast (show 0<n by omega)) (rho_pos (by omega) n)
  apply (isEquivalent_iff_tendsto_one (npos.mono (fun _ h=>h.ne'))).mpr
  have high := ((tendsto_const_nhds (x:=(1:ℝ))).add short).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add long)
  simp only [add_zero,mul_one] at high
  apply Tendsto.squeeze' tendsto_const_nhds high
  · filter_upwards [eventually_ge_atTop 1,npos] with n hn hp
    apply (one_le_div hp).mpr
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    linarith [(le_div_iff₀ np).mp (show rho k n≤(r k n:ℝ)/n
      from at_same_length (by omega) (by omega))]
  · filter_upwards [eventually_ge_atTop 1,npos,pos,support] with n hn hp mp atM
    apply (div_le_iff₀ hp).mpr
    exact (majorizes (by omega) (by omega)).trans (across (by omega) (by omega) mp atM)

private theorem scale_atTop {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ=>q*n) atTop atTop :=
  tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n hq) tendsto_id

private theorem positive_product {k : ℕ} (hk : 2≤k) :
    ∀ᶠ n : ℕ in atTop, 0<(n:ℝ)*rho k n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_pos (by exact_mod_cast (show 0<n by omega)) (rho_pos hk n)

/-- It suffices for any selected optimal finite guard to be sublinear in
the argument at all large lengths. -/
theorem of_sublinear {k : ℕ} (hk : 3≤k) (D : ℕ→ℕ)
    (support : ∀ n : ℕ, 0<n → upper k n=line k (D n) n)
    (small : Tendsto (fun n : ℕ=>(D n:ℝ)/n) atTop (𝓝 0)) :
    (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n) := by
  have pos := positive_product (k:=k) (by omega)
  apply (isEquivalent_iff_tendsto_one (pos.mono (fun _ h=>h.ne'))).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨c,high⟩ := exists_nat_gt (max 1 (4/ε))
  have cr : (1:ℝ)<c := (le_max_left ..).trans_lt high
  have cp : 0<c := by exact_mod_cast (show (0:ℝ)<c by linarith)
  have gap : 4<ε*(c:ℝ) := by linarith [(div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt high)]
  have lim := (small.comp (scale_atTop cp)).eventually_lt_const
    (by positivity : (0:ℝ)<1/((c:ℝ)*c))
  filter_upwards [lim,eventually_ge_atTop 1,pos] with n limN hn np
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have mp := Nat.mul_pos cp (show 0<n by omega)
  have cpos : 0<(c:ℝ) := by linarith
  have ds : (D (c*n):ℝ)/n ≤ 1/c := by
    change (D (c*n):ℝ)/(c*n:ℕ)<_ at limN
    push_cast at limN
    rw [div_le_div_iff₀ nr cpos]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at limN
    nlinarith only [limN,show 0<(c:ℝ) by positivity,mul_self_pos.mpr cpos.ne']
  have eqn : (n:ℝ)/(c*n:ℕ)=1/c := by push_cast; field_simp
  have bound := (majorizes (k:=k) (by omega) (by omega : 0<n)).trans
    (across (by omega) (by omega) mp (support _ mp))
  rw [eqn] at bound
  have hi := (div_le_iff₀ np).mpr bound
  have lo : 1≤(r k n:ℝ)/((n:ℝ)*rho k n) := by
    apply (one_le_div np).mpr
    linarith [(le_div_iff₀ nr).mp (show rho k n≤(r k n:ℝ)/n
      from at_same_length (by omega) (by omega))]
  have step := mul_le_mul_of_nonneg_right (add_le_add_left ds 1) (show 0≤1+1/(c:ℝ) by positivity)
  have frac : 1/(c:ℝ)≤1 := (div_le_one cpos).mpr cr.le
  have cf : 3/(c:ℝ)<ε := (div_lt_iff₀ cpos).mpr (by linarith)
  change dist ((r k n:ℝ)/((n:ℝ)*rho k n)) 1<ε
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
  nlinarith only [hi,step,cf,mul_le_mul_of_nonneg_right frac (show (0:ℝ)≤1/c by positivity),
    show (3:ℝ)/c=3*(1/c) by ring]

private theorem periodic_dyadic {k : ℕ} (hk : 3≤k)
    (equiv : (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) (j : ℕ) :
    Tendsto (fun n : ℕ=>rho k (2^j*n)/rho k n) atTop (𝓝 1) := by
  have pos := positive_product (k:=k) (by omega)
  have cmp := (isEquivalent_iff_tendsto_one (pos.mono (fun _ h=>h.ne'))).mp equiv
  have twice := (canonical_iff_doubling hk).mp equiv
  have step : Tendsto (fun n : ℕ=>rho k (2*n)/rho k n) atTop (𝓝 1) := by
    have h := (twice.mul cmp).div (cmp.comp (scale_atTop (q:=2) (by decide))) one_ne_zero
    simp only [one_mul,div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have rr : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
    have rs : 0<(r k (2*n):ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<2*n)
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change (r k (2*n):ℝ)/(2*r k n)*((r k n:ℝ)/(n*rho k n)) /
      ((r k (2*n):ℝ)/((2*n:ℕ)*rho k (2*n)))=_
    push_cast
    field_simp
  induction j with
  | zero =>
    simp [div_self (rho_pos (k:=k) (by omega) _).ne']
  | succ j ih =>
    have h := (step.comp (scale_atTop (q:=2^j) (by positivity))).mul ih
    rw [one_mul] at h
    apply h.congr (fun n=>?_ )
    simp only [Function.comp_apply,pow_succ',Nat.mul_assoc]
    field_simp [(rho_pos (k:=k) (by omega) (2^j*n)).ne']

/-- Whenever the canonical periodic expression is exact asymptotically,
optimizing the guard gives the same asymptotic value. -/
theorem envelope_of_canonical {k : ℕ} (hk : 3≤k)
    (equiv : (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) :
    Tendsto (fun n : ℕ=>upper k n/((n:ℝ)*rho k n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨j,high⟩ := pow_unbounded_of_one_lt (4/ε) (by norm_num : 1<(2:ℝ))
  let q := 2^j
  have qp : 0<q := by dsimp [q]; positivity
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have gap : 3/(q:ℝ)<ε := by
    apply (div_lt_iff₀ qr).mpr
    have := (div_lt_iff₀ ep).mp high
    dsimp [q]
    push_cast
    linarith
  have back := (periodic_dyadic hk equiv (j+1)).inv₀ one_ne_zero
  have inv : Tendsto (fun t : ℕ=>rho k t / rho k ((2*q)*t)) atTop (𝓝 1) := by
    simpa only [inv_one,Pi.inv_apply,inv_div,pow_succ',q] using back
  have going : Tendsto (fun n : ℕ=>n/q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (t*q)] with n hn using (Nat.le_div_iff_mul_le qp).mpr hn
  have tol : (1:ℝ)<1+1/(q:ℝ) := lt_add_of_pos_right _ (by positivity)
  filter_upwards [(inv.comp going).eventually_lt_const tol,eventually_ge_atTop q] with n ran large
  let t := n/q
  have tp : 0<t := Nat.div_pos large qp
  have np : 0<n := qp.trans_le large
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have fit : n≤2*q*t := by
    have sum := Nat.div_add_mod n q
    have rem := Nat.mod_lt n qp
    have mul := Nat.le_mul_of_pos_right q tp
    change q*t+n%q=n at sum
    rw [two_mul,add_mul]
    omega
  have mono := antitone_cutoff (k:=k) (by omega) fit
  have near := (div_lt_iff₀ (rho_pos (k:=k) (by omega) ((2*q)*t))).mp
    (show rho k t/rho k ((2*q)*t)<1+1/(q:ℝ) from ran)
  have rhoBound := near.le.trans (mul_le_mul_of_nonneg_left mono (by positivity))
  have lens : (n:ℝ)+t≤(1+1/(q:ℝ))*n := by
    have h : (t:ℝ)*q≤n := by exact_mod_cast Nat.div_mul_le_self n q
    apply le_of_mul_le_mul_right (a:=(q:ℝ)) _ qr
    field_simp
    linarith
  have nprod : 0<(n:ℝ)*rho k n := mul_pos nr (rho_pos (by omega) _)
  have hi : upper k n/((n:ℝ)*rho k n) ≤ (1+1/(q:ℝ))^2 := by
    apply (div_le_iff₀ nprod).mpr
    calc
      _ ≤ line k t n := le_line (by omega) nr.le t
      _ ≤ _ := by
        dsimp [line]
        nlinarith only [mul_le_mul lens rhoBound (rho_pos (by omega) t).le
          (by positivity : 0≤(1+1/(q:ℝ))*n)]
  have lo : 1≤upper k n/((n:ℝ)*rho k n) := by
    apply (one_le_div nprod).mpr
    have cover := (le_div_iff₀ nr).mp (show rho k n≤(r k n:ℝ)/n from at_same_length (by omega) np)
    exact (show (n:ℝ)*rho k n≤r k n by linarith).trans (majorizes (by omega) np)
  have frac : 1/(q:ℝ)≤1 := (div_le_one qr).mpr (by exact_mod_cast qp)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
  nlinarith only [hi,gap,mul_le_mul_of_nonneg_right frac (show (0:ℝ)≤1/q by positivity),
    show (3:ℝ)/q=3*(1/q) by ring]

/-- An all-length criterion involving only the bounded-step densities.
Any choice of minimizers inside the certified finite search range gives
the same test. -/
theorem guard_iff {k : ℕ} (hk : 3≤k) (D : ℕ→ℕ)
    (support : ∀ n : ℕ, 0<n → D n≤9*n ∧ upper k n=line k (D n) n) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
    Tendsto (fun n : ℕ=>(D n:ℝ)/n) atTop (𝓝 0) := by
  refine ⟨?_,of_sublinear hk D (fun n hn=>(support n hn).2)⟩
  intro equiv
  have env := envelope_of_canonical hk equiv
  have per := periodic_dyadic hk equiv 1
  rw [pow_one] at per
  have doub : Tendsto (fun n : ℕ=>upper k (2*n)/(2*upper k n)) atTop (𝓝 1) := by
    have h := ((env.comp (scale_atTop (q:=2) (by decide))).mul per).div env one_ne_zero
    simp only [one_mul,div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change upper k (2*n:ℕ)/((2*n:ℕ)*rho k (2*n))*(rho k (2*n)/rho k n) /
      (upper k n/((n:ℝ)*rho k n))=_
    push_cast
    field_simp [(rho_pos (k:=k) (by omega) (2*n)).ne',(rho_pos (k:=k) (by omega) n).ne']
  have loss := (tendsto_const_nhds (x:=(20:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub doub)
  simp only [sub_self,mul_zero] at loss
  apply Tendsto.squeeze' tendsto_const_nhds loss
  · exact Eventually.of_forall (fun n=>by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0<n := by omega
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    obtain ⟨bd,atN⟩ := support n np
    have atTwo := (support (2*n) (by omega)).2
    push_cast at atTwo
    have slope := (supporting_slopes (by omega) np atN atTwo).1
    calc
      _ ≤ 20*((D n:ℝ)/(2*((n:ℝ)+D n))) := by
        rw [←mul_div_assoc,div_le_div_iff₀ nr (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right
          (show (D n:ℝ)≤9*n by exact_mod_cast bd) (Nat.cast_nonneg (D n): (0:ℝ)≤D n)]
      _ ≤ _ := mul_le_mul_of_nonneg_left slope (by norm_num)

theorem canonical_iff_optimal_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
    Tendsto (fun n : ℕ=>(guard k n:ℝ)/n) atTop (𝓝 0) :=
  guard_iff hk (guard k) (fun _ hn=>guard_spec hk hn)

/-- Some backward interval of cutoffs has relative density decrease smaller
than epsilon times its relative width. The interval can change with D. -/
def FlatBackward (k : ℕ) : Prop :=
  ∀ε : ℝ, 0<ε → ∀ᶠ D : ℕ in atTop, ∃E<D,
    (D:ℝ)*(rho k E-rho k D) ≤ ε*((D:ℝ)-E)*rho k D

/-- Every narrower cutoff has a compulsory density advantage at a support. -/
theorem backward_at_guard {k n D : ℕ} (hk : 2≤k) (support : upper k n=line k D n) (E : ℕ) :
    ((D:ℝ)-E)*rho k D≤((n:ℝ)+E)*(rho k E-rho k D) := by
  have h := le_line (k:=k) hk (Nat.cast_nonneg n) E
  rw [support] at h
  dsimp [line] at h
  linarith

theorem canonical_iff_flat_backward {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔ FlatBackward k := by
  constructor
  · intro equiv ε ep
    have back := (periodic_dyadic hk equiv 2).inv₀ one_ne_zero
    have inv : Tendsto (fun t : ℕ=>rho k t/rho k (4*t)) atTop (𝓝 1) := by
      simpa only [inv_one,Pi.inv_apply,inv_div,show 2^2=4 by decide] using back
    have grow : Tendsto (fun D : ℕ=>D/2) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (2*b)] with D h using (by omega)
    have tol : (1:ℝ)<1+ε/2 := by linarith
    filter_upwards [(inv.comp grow).eventually_lt_const tol,eventually_ge_atTop 2] with D near dp
    let E := D/2
    have fit : D≤4*E := by dsimp [E]; omega
    have coeff := (div_lt_iff₀ (rho_pos (k:=k) (by omega) (4*E))).mp
      (show rho k E/rho k (4*E)<1+ε/2 from near)
    have step := coeff.le.trans (mul_le_mul_of_nonneg_left
      (antitone_cutoff (k:=k) (by omega) fit) (by positivity))
    have short : 2*(E:ℝ)≤D := by exact_mod_cast (show 2*E≤D by dsimp [E]; omega)
    refine ⟨E,by dsimp [E];omega,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left step (Nat.cast_nonneg D : (0:ℝ)≤D),
      mul_le_mul_of_nonneg_right short (mul_nonneg ep.le (rho_pos (k:=k) (by omega) D).le)]
  · intro flat
    apply (canonical_iff_optimal_guard hk).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨T,after⟩ := eventually_atTop.mp (flat (ε/20) (by positivity))
    obtain ⟨b,large⟩ := exists_nat_gt ((T:ℝ)/ε)
    filter_upwards [eventually_ge_atTop (max b 1)] with n above
    let D := guard k n
    have np : 0<n := by omega
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    change dist ((D:ℝ)/n) 0<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ nr]
    by_cases small : D<T
    · have nb : (b:ℝ)≤n := by exact_mod_cast (show b≤n by omega)
      have lo := (div_lt_iff₀ ep).mp large
      linarith [mul_le_mul_of_nonneg_left nb ep.le,show (D:ℝ)<T by exact_mod_cast small]
    obtain ⟨E,ed,shallow⟩ := after D (by omega)
    obtain ⟨bound,support⟩ := guard_spec hk np
    have forced := backward_at_guard (k:=k) (by omega) support E
    change ((D:ℝ)-E)*rho k D≤_ at forced
    have gap : 0<((D:ℝ)-E)*rho k D :=
      mul_pos (sub_pos.mpr (by exact_mod_cast ed)) (rho_pos (by omega) D)
    have result : (D:ℝ)≤(ε/20)*(n+E) := by
      apply le_of_mul_le_mul_right (a:=((D:ℝ)-E)*rho k D) _ gap
      nlinarith only [mul_le_mul_of_nonneg_left forced (Nat.cast_nonneg D : (0:ℝ)≤D),
        mul_le_mul_of_nonneg_right shallow (show 0≤(n:ℝ)+E by positivity)]
    have narrow : (E:ℝ)≤9*n := by exact_mod_cast ed.le.trans bound
    nlinarith only [result,mul_le_mul_of_nonneg_left narrow ep.le,mul_pos ep nr]

end Erdos142PaddingEnvelope
end

namespace Erdos142PaddingEnvelope
open Finset Filter Asymptotics Erdos142General Erdos142General.Periodic
open scoped Topology Asymptotics

private def rationalLine (k n D : ℕ) : ℚ := ((n:ℚ)+D)*Erdos142WindowDP.periodicValue k D

/-- The least minimizing guard, evaluated with finite integer and rational
operations only. -/
def rationalGuard (k n : ℕ) : ℕ :=
  let U := range (9*n+1)
  let f := rationalLine k n
  let V := U.image f
  let mp : V.Nonempty := ⟨_,mem_image_of_mem f (mem_range.mpr (show 0<9*n+1 by omega))⟩
  let T := U.filter (fun d=>f d=V.min' mp)
  T.min' (by
    obtain ⟨d,dm,de⟩ := mem_image.mp (min'_mem V mp)
    exact ⟨d,mem_filter.mpr ⟨dm,de⟩⟩)

theorem rationalGuard_spec {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    rationalGuard k n≤9*n ∧ upper k n=line k (rationalGuard k n) n := by
  let U := range (9*n+1)
  let f := rationalLine k n
  let V := U.image f
  have vp : V.Nonempty := ⟨_,mem_image_of_mem f (mem_range.mpr (show 0<9*n+1 by omega))⟩
  have hit : rationalGuard k n∈U.filter (fun d=>f d=V.min' vp) := min'_mem _ _
  obtain ⟨mem,least⟩ := mem_filter.mp hit
  have bound := mem_range.mp mem
  obtain ⟨D,small,support⟩ := attained hk hn
  have model (i : ℕ) : (f i:ℝ)=line k i n := by
    dsimp [f,rationalLine,line]
    push_cast
    rw [Erdos142WindowDP.periodicValue_eq (by omega : 2≤k)]
  have low := min'_le V (f D) (mem_image_of_mem f (mem_range.mpr (by omega)))
  rw [←least] at low
  refine ⟨by omega,le_antisymm (le_line (by omega) (by positivity) _) ?_⟩
  rw [support,←model,←model]
  exact_mod_cast low

/-- Purely finite rational cutoffs test the periodic formula for the
genuine unrestricted interval extremum. -/
theorem canonical_iff_rational_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
    Tendsto (fun n : ℕ=>(rationalGuard k n:ℝ)/n) atTop (𝓝 0) :=
  guard_iff hk (rationalGuard k) (fun _ hn=>rationalGuard_spec hk hn)

end Erdos142PaddingEnvelope
