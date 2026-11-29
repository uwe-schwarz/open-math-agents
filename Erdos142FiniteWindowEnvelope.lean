import Erdos142PaddingEnvelope

/-! # Choosing the step cutoff using only length-n words

Charge each admissible length-n word maximum for the width of its history.
The resulting integer minimum detects any loss of density at a doubling.
-/
namespace Erdos142FiniteWindowEnvelope

open Finset Filter Asymptotics Erdos142General Erdos142General.Periodic
open scoped Topology Asymptotics

/-- A geometric list of trial widths. The final power covers every periodic
supporting width up to 9n, and zero is always available. -/
def widths (n : ℕ) : Finset ℕ :=
  insert 0 ((range (Nat.log 2 (9*n+1)+2)).image (fun j=>2^j))

private theorem round_width {n D : ℕ} (lim : D≤9*n) :
    ∃E∈widths n, D≤E ∧ E≤2*D := by
  by_cases zero : D=0
  · exact ⟨0,mem_insert_self ..,by omega,by omega⟩
  · let j := Nat.log 2 D
    have fit := Nat.pow_log_le_self 2 zero
    have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) D
    have jm : j≤Nat.log 2 (9*n+1) := Nat.log_mono_right (by omega)
    exact ⟨2^(j+1),mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))),
      hi.le,by rw [pow_succ']; exact Nat.mul_le_mul_left _ fit⟩

def cost (k n D : ℕ) : ℕ := (n+D)*Erdos142WindowDP.wordMaximum k D n

def total (k n : ℕ) : ℕ :=
  let scores := (widths n).image (cost k n)
  scores.min' ⟨_,mem_image_of_mem _ (mem_insert_self ..)⟩

def estimate (k n : ℕ) : ℚ := (total k n:ℚ)/n

private theorem selected (k n : ℕ) : ∃D∈widths n, total k n=cost k n D := by
  have ne : ((widths n).image (cost k n)).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_insert_self ..)⟩
  obtain ⟨D,hit,e⟩ := mem_image.mp (min'_mem _ ne)
  exact ⟨D,hit,e.symm⟩

theorem total_le {k n D : ℕ} (h : D∈widths n) : total k n≤cost k n D :=
  min'_le _ _ (mem_image_of_mem _ h)

private theorem short_dominates {k n D : ℕ} (hk : 0<k) : r k n≤localMax k D n := by
  obtain ⟨A,fit,free,card⟩ := r_spec hk n
  rw [←card]
  exact local_le_max hk fit (fun a d _ seq=>free a d seq)

/-- The excess of the estimate bounds every backward loss of the genuine
extremal density. This holds at each integer length, before taking a limit. -/
theorem backward {k n m : ℕ} (hk : 0<k) (hn : 0<n) (hm : 0<m) (le : m≤n) :
    n*r k m+(n-m)*r k n≤total k n := by
  obtain ⟨D,_,chosen⟩ := selected k n
  have one := unrestricted_lower (k:=k) (D:=D) (n:=m) hk (by omega)
  have two := local_upper (k:=k) (D:=D) (L:=n) hk hn
  have both := (div_le_div_iff₀ (by exact_mod_cast (show 0<m+D by omega)) (by exact_mod_cast hn)).mp (one.trans two)
  have lead : n*r k m≤(m+D)*localMax k D n := by
    simpa only [Nat.mul_comm] using (show r k m*n≤localMax k D n*(m+D) by exact_mod_cast both)
  have other := Nat.mul_le_mul_left (n-m) (short_dominates (n:=n) (D:=D) hk)
  rw [chosen,cost,Erdos142WindowDP.wordMaximum_eq hk]
  calc
    _ ≤ (m+D)*localMax k D n+(n-m)*localMax k D n := Nat.add_le_add lead other
    _ = _ := by rw [←Nat.add_mul,show m+D+(n-m)=n+D by omega]

theorem lower {k n : ℕ} (hk : 0<k) (hn : 0<n) : (r k n:ℝ)≤(estimate k n:ℝ) := by
  have raw := backward hk hn hn (le_refl n)
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at raw
  simp only [estimate,Rat.cast_div,Rat.cast_natCast]
  apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm] using raw : r k n*n≤total k n)

theorem compare_support {k n D : ℕ} (hk : 3≤k) (hn : 0<n) (bounded : D≤9*n)
    (supports : Erdos142PaddingEnvelope.upper k n=Erdos142PaddingEnvelope.line k D n) :
    (estimate k n:ℝ)≤(1+2*(D:ℝ)/n)^2*Erdos142PaddingEnvelope.upper k n := by
  obtain ⟨E,member,de,ed⟩ := round_width bounded
  have choice := total_le (k:=k) member
  rw [cost,Erdos142WindowDP.wordMaximum_eq (by omega : 0<k)] at choice
  have low := local_lower (k:=k) (D:=E) (L:=n) (by omega) (by omega)
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have rnp := (rho_pos (k:=k) (by omega) D).le
  have ecomp : (E:ℝ)≤2*D := by exact_mod_cast ed
  have base := (div_le_iff₀ (by exact_mod_cast (show 0<n+E by omega))).mp low
  push_cast at base
  have loc : (localMax k E n:ℝ)≤((n:ℝ)+2*D)*rho k D := by
    calc
      _ ≤ rho k E*((n:ℝ)+E) := base
      _ ≤ rho k D*((n:ℝ)+2*D) := mul_le_mul (antitone_cutoff (by omega) de)
        (by linarith) (by positivity) rnp
      _ = _ := mul_comm ..
  have raw : (total k n:ℝ)≤((n:ℝ)+E)*localMax k E n := by exact_mod_cast choice
  have raw' := raw.trans (mul_le_mul (show (n:ℝ)+E≤n+2*D by linarith) loc (by positivity) (by positivity))
  simp only [estimate,Rat.cast_div,Rat.cast_natCast,supports,Erdos142PaddingEnvelope.line]
  have e : (1+2*(D:ℝ)/n)^2=((n:ℝ)+2*D)^2/n^2 := by field_simp
  rw [e,div_le_iff₀ np]
  calc
    _ ≤ ((n:ℝ)+2*D)^2*rho k D := by nlinarith only [raw']
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_nonneg rnp (Nat.cast_nonneg (α:=ℝ) D)]

private theorem rescale {c : ℕ} (hc : 0<c) : Tendsto (fun n : ℕ=>c*n) atTop atTop :=
  tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n hc) tendsto_id

/-- The minimum from finitely many ordinary word counts is asymptotically
sharp exactly when normalized doubling holds at every length. -/
theorem sharp_iff {k : ℕ} (hk : 3≤k) :
    Tendsto (fun n : ℕ=>(estimate k n:ℝ)/r k n) atTop (𝓝 1) ↔
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) := by
  constructor
  · intro sharp
    apply (canonical_iff_doubling hk).mpr
    have rate := sharp.comp (rescale (c:=2) (by decide))
    have squeeze : Tendsto (fun n : ℕ=>2*(r k n:ℝ)/r k (2*n)) atTop (𝓝 1) := by
      have up := ((tendsto_const_nhds (x:=(2:ℝ))).mul rate).sub (tendsto_const_nhds (x:=(1:ℝ)))
      norm_num at up
      apply Tendsto.squeeze' tendsto_const_nhds up
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have rp : 0<(r k (2*n):ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<2*n)
        apply (one_le_div rp).mpr
        exact_mod_cast (show r k (2*n)≤2*r k n by simpa only [two_mul] using r_add_le k n n (by omega))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        have rp : 0<(r k (2*n):ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<2*n)
        have h := backward (k:=k) (n:=2*n) (m:=n) (by omega) (by omega) (by omega) (by omega)
        rw [show 2*n-n=n by omega] at h
        have cast : 2*(n:ℝ)*r k n+n*r k (2*n)≤total k (2*n) := by exact_mod_cast h
        change 2*(r k n:ℝ)/r k (2*n) ≤ 2*((estimate k (2*n):ℝ)/r k (2*n))-1
        simp only [estimate,Rat.cast_div,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        push_cast
        nlinarith only [cast]
    have inv := squeeze.inv₀ one_ne_zero
    simpa only [Pi.inv_apply,inv_div,inv_one] using inv
  · intro canonical
    let G := Erdos142PaddingEnvelope.guard k
    have short := (Erdos142PaddingEnvelope.canonical_iff_optimal_guard hk).mp canonical
    have env := Erdos142PaddingEnvelope.envelope_of_canonical hk canonical
    have nonzero : ∀ᶠ n : ℕ in atTop,(n:ℝ)*rho k n≠0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (by exact_mod_cast (show n≠0 by omega)) (rho_pos (by omega) _).ne'
    have ratio := (isEquivalent_iff_tendsto_one nonzero).mp canonical
    have envR : Tendsto (fun n : ℕ=>Erdos142PaddingEnvelope.upper k n/r k n) atTop (𝓝 1) := by
      have t := env.div ratio one_ne_zero
      rw [div_one] at t
      apply t.congr'
      filter_upwards [nonzero] with n nz
      simpa only [Pi.div_apply] using (div_div_div_cancel_right₀ nz _ _ :
        (Erdos142PaddingEnvelope.upper k n/((n:ℝ)*rho k n))/((r k n:ℝ)/((n:ℝ)*rho k n))=_)
    have t := (((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul short)).pow 2).mul envR
    norm_num at t
    apply Tendsto.squeeze' tendsto_const_nhds t
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      exact (one_le_div rp).mpr (lower (by omega) (by omega))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      obtain ⟨bd,supp⟩ := Erdos142PaddingEnvelope.guard_spec (k:=k) hk (show 0<n by omega)
      have win := div_le_div_of_nonneg_right (compare_support hk (by omega) bd supp) rp.le
      simpa only [mul_div_assoc,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Function.comp_apply] using win

/-- The first width reaching the minimum. Its definition uses finite
integer comparisons and the dynamic program on words of length n. -/
def guard (k n : ℕ) : ℕ :=
  let good := (widths n).filter (fun d=>cost k n d=total k n)
  good.min' (by
    obtain ⟨d,hm,e⟩ := selected k n
    exact ⟨d,mem_filter.mpr ⟨hm,e.symm⟩⟩)

theorem guard_spec (k n : ℕ) : guard k n∈widths n ∧ cost k n (guard k n)=total k n := by
  obtain ⟨d,dm,e⟩ := selected k n
  have ne : ((widths n).filter (fun D=>cost k n D=total k n)).Nonempty :=
    ⟨d,mem_filter.mpr ⟨dm,e.symm⟩⟩
  exact mem_filter.mp (min'_mem _ ne)

theorem guard_cost {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    (1+(guard k n:ℝ)/n)*r k n≤(estimate k n:ℝ) := by
  have chosen := (guard_spec k n).2
  rw [cost,Erdos142WindowDP.wordMaximum_eq hk] at chosen
  have bd := (Nat.mul_le_mul_left (n+guard k n) (short_dominates (k:=k) (n:=n) (D:=guard k n) hk)).trans_eq chosen
  have cast : ((n:ℝ)+guard k n)*r k n≤total k n := by exact_mod_cast bd
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  simp only [estimate,Rat.cast_div,Rat.cast_natCast]
  field_simp
  linarith only [cast]

/-- The width chosen using words at m compares with the periodic density
at any trial cutoff. The two powers come from rounding to a binary width
and from the finite end of the trial word. -/
theorem guard_density {k m E : ℕ} (hk : 2≤k) (hm : 0<m) (small : E≤9*m) :
    rho k (guard k m)≤(1+2*(E:ℝ)/m)^2*rho k E := by
  obtain ⟨B,mem,eb,be⟩ := round_width small
  let d := guard k m
  have choice := total_le (k:=k) mem
  rw [←(guard_spec k m).2,cost,cost,Erdos142WindowDP.wordMaximum_eq (by omega : 0<k),
    Erdos142WindowDP.wordMaximum_eq (by omega : 0<k)] at choice
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have test := (div_le_iff₀ (by exact_mod_cast (show 0<m+B by omega))).mp
    (local_lower (k:=k) (L:=m) (D:=B) (by omega) (by omega))
  push_cast at test
  have prev := (le_div_iff₀ mp).mp (local_upper (k:=k) (D:=d) (by omega) hm)
  have cast : ((m:ℝ)+d)*localMax k d m≤((m:ℝ)+B)*localMax k B m := by exact_mod_cast choice
  have lens : (m:ℝ)+B≤m+2*E := by exact_mod_cast Nat.add_le_add_left be m
  have top : (localMax k B m:ℝ)≤((m:ℝ)+2*E)*rho k E :=
    test.trans (by rw [mul_comm]; exact mul_le_mul lens (antitone_cutoff (by omega) eb) (rho_pos hk _).le (by positivity))
  have lim : (m:ℝ)*(rho k d*m)≤((m:ℝ)+2*E)*(((m:ℝ)+2*E)*rho k E) := calc
    _ ≤ ((m:ℝ)+d)*localMax k d m := mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) d]) prev
      (mul_nonneg (rho_pos hk _).le mp.le) (by positivity)
    _ ≤ _ := cast.trans (mul_le_mul lens top (by positivity) (by positivity))
  change rho k d≤_
  field_simp
  nlinarith only [lim]

theorem canonical_iff_guard {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
    Tendsto (fun n : ℕ=>(guard k n:ℝ)/n) atTop (𝓝 0) := by
  constructor
  · intro canonical
    have limit := ((sharp_iff hk).mpr canonical).sub (tendsto_const_nhds (x:=(1:ℝ)))
    norm_num at limit
    apply Tendsto.squeeze' tendsto_const_nhds limit
    · exact Eventually.of_forall (fun n=>by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      have cost := (le_div_iff₀ rp).mpr (guard_cost (k:=k) (by omega) (show 0<n by omega))
      change _≤(estimate k n:ℝ)/r k n-1
      linarith
  · intro short
    apply (Erdos142PaddingEnvelope.canonical_iff_flat_backward hk).mpr
    intro ε ep
    obtain ⟨c,large⟩ := exists_nat_gt (2+16/ε)
    have huge : (2:ℝ)<c := by linarith [show (0:ℝ)<16/ε by positivity]
    have cp : 0<c := by exact_mod_cast (show (0:ℝ)<c by linarith)
    have cr : 0<(c:ℝ) := by exact_mod_cast cp
    have tol : (0:ℝ)<1/(2*c) := by positivity
    have tiny := (short.comp (rescale cp)).eventually_lt_const tol
    have frac : 2/(c:ℝ)≤1 := (div_le_one cr).mpr huge.le
    have lo : 0≤2/(c:ℝ) := by positivity
    have small : 8/(c:ℝ)≤ε/2 := by
      apply (div_le_iff₀ cr).mpr
      have := (div_lt_iff₀ ep).mp (show 16/ε<(c:ℝ) by linarith)
      linarith
    have factor : (1+2/(c:ℝ))^2≤1+ε/2 := by
      have sq := mul_le_mul_of_nonneg_right frac lo
      have eight : 8/(c:ℝ)=4*(2/(c:ℝ)) := by ring
      rw [eight] at small
      nlinarith only [sq,small,lo]
    filter_upwards [tiny,eventually_ge_atTop 1] with D fit dp
    let E := guard k (c*D)
    have dp' : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
    have near : (E:ℝ)/(c*D)<1/(2*c) := by
      simpa only [Function.comp_apply,Nat.cast_mul,E] using fit
    have half : 2*(E:ℝ)<D := by
      have clear := (div_lt_div_iff₀ (mul_pos cr dp') (by positivity : (0:ℝ)<2*c)).mp near
      have eq : 2*(E:ℝ)*c<(D:ℝ)*c := by nlinarith only [clear]
      exact lt_of_mul_lt_mul_right eq cr.le
    have ed : E<D := by exact_mod_cast (show (E:ℝ)<D by linarith [Nat.cast_nonneg (α:=ℝ) E])
    have horizon : D≤9*(c*D) := by
      have := Nat.le_mul_of_pos_left D cp
      omega
    have cmp := guard_density (k:=k) (by omega) (Nat.mul_pos cp (by omega : 0<D)) horizon
    have hfrac : 2*(D:ℝ)/((c*D:ℕ):ℝ)=2/(c:ℝ) := by push_cast; field_simp
    rw [hfrac] at cmp
    have cap := cmp.trans (mul_le_mul_of_nonneg_right factor (rho_pos (k:=k) (by omega) D).le)
    refine ⟨E,ed,?_⟩
    change rho k E≤_ at cap
    have diff : rho k E-rho k D≤ε/2*rho k D := by linarith
    have left := mul_le_mul_of_nonneg_left diff dp'.le
    have right := mul_le_mul_of_nonneg_right (show (D:ℝ)/2≤D-E by linarith)
      (mul_nonneg ep.le (rho_pos (k:=k) (by omega) D).le)
    nlinarith only [left,right]

private theorem less_cutoff {k n d E : ℕ} (hk : 0<k) (le : d≤E) :
    localMax k E n≤localMax k d n := by
  obtain ⟨B,fit,free,size⟩ := local_spec (D:=E) hk n
  rw [←size]
  exact local_le_max hk fit (fun a b h seq=>free a b (h.trans le) seq)

/-- Every sublinear bounded-step cutoff model faces the same obstruction.
Under the canonical equivalent, the minimizing finite width supplies one. -/
theorem canonical_iff_some_short_words {k : ℕ} (hk : 3≤k) :
    ((fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n)) ↔
      ∃D : ℕ→ℕ, Tendsto (fun n : ℕ=>(D n:ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ=>(Erdos142WindowDP.wordMaximum k (D n) n:ℝ)/r k n) atTop (𝓝 1) := by
  constructor
  · intro canonical
    refine ⟨guard k,(canonical_iff_guard hk).mp canonical,?_⟩
    apply Tendsto.squeeze' tendsto_const_nhds ((sharp_iff hk).mpr canonical)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      rw [one_le_div rp,Erdos142WindowDP.wordMaximum_eq (by omega : 0<k)]
      exact_mod_cast short_dominates (by omega)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      simp only [estimate,Rat.cast_div,Rat.cast_natCast]
      apply (le_div_iff₀ np).mpr
      rw [←(guard_spec k n).2,cost]
      have bd := Nat.mul_le_mul_right (Erdos142WindowDP.wordMaximum k (guard k n) n) (Nat.le_add_right n (guard k n))
      rw [Nat.mul_comm n _] at bd
      exact_mod_cast bd
  · rintro ⟨D,short,close⟩
    apply (sharp_iff hk).mp
    have t := ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul short)).mul close
    norm_num at t
    apply Tendsto.squeeze' tendsto_const_nhds t
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      exact (one_le_div rp).mpr (lower (by omega) (by omega))
    · filter_upwards [eventually_ge_atTop 1,short.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn near
      have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have smaller : (D n:ℝ)<n := by simpa using (div_lt_iff₀ np).mp near
      have fit : D n<n := by exact_mod_cast smaller
      obtain ⟨E,em,de,ed⟩ := round_width (show D n≤9*n by omega)
      have bd := total_le (k:=k) em
      have loc : Erdos142WindowDP.wordMaximum k E n≤Erdos142WindowDP.wordMaximum k (D n) n := by
        simp only [Erdos142WindowDP.wordMaximum_eq (by omega : 0<k)]
        exact less_cutoff (by omega) de
      have raw := bd.trans (Nat.mul_le_mul (Nat.add_le_add_left ed n) loc)
      have cast : (total k n:ℝ)≤((n:ℝ)+2*D n)*Erdos142WindowDP.wordMaximum k (D n) n := by exact_mod_cast raw
      have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) (by omega : 0<n)
      change (estimate k n:ℝ)/r k n≤(1+2*((D n:ℝ)/n))*((Erdos142WindowDP.wordMaximum k (D n) n:ℝ)/r k n)
      simp only [estimate,Rat.cast_div,Rat.cast_natCast]
      field_simp
      nlinarith only [cast]

private theorem trial_ratio {k D n : ℕ} (hk : 2≤k) (hn : 0<n) (bd : D≤9*n) :
    (estimate k n:ℝ)/r k n≤(1+2*(D:ℝ)/n)^2*(rho k D/density k n) := by
  obtain ⟨E,member,de,ed⟩ := round_width bd
  have choice := total_le (k:=k) member
  rw [cost,Erdos142WindowDP.wordMaximum_eq (by omega : 0<k)] at choice
  have low := (div_le_iff₀ (by exact_mod_cast (show 0<n+E by omega))).mp
    (local_lower (k:=k) (D:=E) (L:=n) (by omega) (by omega))
  push_cast at low
  have lens : (n:ℝ)+E≤n+2*D := by exact_mod_cast Nat.add_le_add_left ed n
  have top : (localMax k E n:ℝ)≤((n:ℝ)+2*D)*rho k D :=
    low.trans (by rw [mul_comm]; exact mul_le_mul lens (antitone_cutoff (by omega) de) (rho_pos hk _).le (by positivity))
  have cast : (total k n:ℝ)≤((n:ℝ)+E)*localMax k E n := by exact_mod_cast choice
  have bound := cast.trans (mul_le_mul lens top (by positivity) (by positivity))
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos hk hn
  simp only [estimate,Rat.cast_div,Rat.cast_natCast,density]
  field_simp
  nlinarith only [bound]

open Real in
/-- The logarithmic relative errors have a uniform total bound even if one
chooses the worst length in every dyadic band. -/
theorem window_budget {k M : ℕ} (hk : 3≤k) (hM : 0<M) (J t : ℕ) (N : ℕ→ℕ)
    (bands : ∀j<J,2^(2*t)*(2^j*M)≤N j ∧ N j≤2^(2*t+1)*(2^j*M)) :
    (∑j∈range J, log ((estimate k (N j):ℝ)/r k (N j))) ≤
      4*(J:ℝ)/(2:ℝ)^(2*t)+2*J/(2:ℝ)^t+
        (3*t+1:ℕ)*(log 2+4*sqrt (((3*t+1+J:ℕ):ℝ)*log 2)) := by
  have one (j : ℕ) (hj : j<J) :
      log ((estimate k (N j):ℝ)/r k (N j)) ≤ 4/(2:ℝ)^(2*t)+
        |log (trialDensity k (2^j*M) t)-log (density k (N j))| := by
    let d := 2^j*M
    let n := N j
    let a : ℝ := (2:ℝ)^(2*t)
    have ap : 0<a := by dsimp [a]; positivity
    have dp : 0<d := by dsimp [d]; positivity
    have fit : 2^(2*t)*d≤n := (bands j hj).1
    have small : d≤n := (Nat.le_mul_of_pos_left d (by positivity : 0<2^(2*t))).trans fit
    have np : 0<n := dp.trans_le small
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    have fr : 2*(d:ℝ)/n≤2/a := by
      apply (div_le_div_iff₀ nr ap).mpr
      have eq : a*(d:ℝ)≤n := by dsimp [a]; exact_mod_cast fit
      linarith
    have growth := trial_ratio (k:=k) (D:=d) (by omega) np (by omega)
    have guardBound : (1+2*(d:ℝ)/n)^2≤(1+2/a)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have upper : rho k d≤trialDensity k d t := local_upper (by omega) (by positivity : 0<2^t*d)
    have den := density_pos (k:=k) (by omega) np
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
    have tr := (rho_pos (k:=k) (by omega) d).trans_le upper
    have eg := rp.trans_le (lower (k:=k) (by omega) np)
    have h := growth.trans (mul_le_mul guardBound (div_le_div_of_nonneg_right upper den.le)
      (div_nonneg (rho_pos (k:=k) (by omega) d).le den.le) (by positivity))
    have lg := log_le_log (div_pos eg rp) h
    have p : 0<1+2/a := by positivity
    rw [log_mul (pow_pos p 2).ne' (div_pos tr den).ne',log_pow,log_div tr.ne' den.ne'] at lg
    have c := log_le_sub_one_of_pos p
    change log ((estimate k n:ℝ)/r k n)≤4/a+|log (trialDensity k d t)-log (density k n)|
    norm_num at lg
    rw [show 4/a=2*(2/a) by ring]
    linarith only [lg,c,le_abs_self (log (trialDensity k d t)-log (density k n))]
  calc
    _ ≤ ∑j∈range J, (4/(2:ℝ)^(2*t)+|log (trialDensity k (2^j*M) t)-log (density k (N j))|) :=
      sum_le_sum (fun j hj=>one j (mem_range.mp hj))
    _ = 4*(J:ℝ)/(2:ℝ)^(2*t)+∑j∈range J, |log (trialDensity k (2^j*M) t)-log (density k (N j))| := by
      rw [sum_add_distrib]; simp; ring
    _ ≤ _ := by linarith only [finite_windows hk hM J t N bands]

end Erdos142FiniteWindowEnvelope
