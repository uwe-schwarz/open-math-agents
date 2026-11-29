import Erdos142RemoteCompletions
import Erdos142GeneralUpper
import Mathlib.Data.Nat.Sqrt

/-! Local replacements can avoid any finite list of affine relations
between a marked site and the common difference of its completion. -/
namespace Erdos142CompletionLines
open Finset Erdos142General Erdos142RemoteCompletions

/-- A common difference outside every prescribed tube at the marked site. -/
def Away (h : ℕ) (M : Finset (ℝ×ℝ)) (x d : ℕ) : Prop :=
  ∀L∈M,(h:ℝ) < |(d:ℝ)-(L.1*x+L.2)|

private def offsets : Finset ℤ := {-2,-1,1,2}

private theorem posChoice (u : ℝ) : 1≤3*|1+u| ∨ 1≤3*|1+2*u| := by
  by_contra! bad
  have a := (abs_lt.mp (show |1+u|<1/3 by linarith [bad.1])).2
  have b := (abs_lt.mp (show |1+2*u|<1/3 by linarith [bad.2])).1
  linarith

private theorem bothChoice (u : ℝ) : 1≤3*|1+u| ∨ 1≤3*|1-u| := by
  by_contra! bad
  have a := (abs_lt.mp (show |1+u|<1/3 by linarith [bad.1])).2
  have b := (abs_lt.mp (show |1-u|<1/3 by linarith [bad.2])).2
  linarith

private theorem chooseOffset {k i : ℕ} (hk : 3≤k) (hi : i<k) (u : ℝ) :
    ∃j<k,j≠i ∧ ∃p∈offsets,(j:ℤ)-i=p ∧ 1≤3*|1+(p:ℝ)*u| := by
  by_cases forward : i+2<k
  · rcases posChoice u with one|two
    · exact ⟨i+1,by omega,by omega,1,by decide,by omega,by simpa using one⟩
    · exact ⟨i+2,forward,by omega,2,by decide,by omega,by simpa using two⟩
  by_cases backCase : 2 ≤ i
  · rcases posChoice (-u) with one|two
    · refine ⟨i-1,by omega,by omega,-1,by decide,by omega,?_⟩
      simpa using one
    · refine ⟨i-2,by omega,by omega,-2,by decide,by omega,?_⟩
      simpa using two
  rcases bothChoice u with one|back
  · exact ⟨i+1,by omega,by omega,1,by decide,by omega,by simpa using one⟩
  · refine ⟨i-1,by omega,by omega,-1,by decide,by omega,?_⟩
    simpa [sub_eq_add_neg] using back

private noncomputable def center (L : ℝ×ℝ) (p : ℤ) (y : ℕ) : ℝ :=
  ((y:ℝ)-(p:ℝ)*L.2)/(1+(p:ℝ)*L.1)

private def hit (M : Finset (ℝ×ℝ)) (h s y : ℕ) : Prop :=
  ∃L∈M,∃p∈offsets,|(s:ℝ)-center L p y|≤7*(h:ℝ)

private theorem nearby {x y d s h : ℕ} (L : ℝ×ℝ) {p : ℤ}
    (po : p∈offsets) (stable : 1≤3*|1+(p:ℝ)*L.1|)
    (line : |(d:ℝ)-(L.1*x+L.2)|≤h) (step : (y:ℝ)=(x:ℝ)+(p:ℝ)*d)
    (lo : x≤s) (hi : s<x+h) :
    |(s:ℝ)-center L p y|≤7*(h:ℝ) := by
  let g : ℝ := 1+(p:ℝ)*L.1
  have gp : 0 < |g| := by change 1≤3*|g| at stable; linarith
  have gn : g≠0 := abs_pos.mp gp
  have pm : |(p:ℝ)|≤2 := by
    simp [offsets] at po
    rcases po with rfl|rfl|rfl|rfl <;> norm_num
  have ns : |(s:ℝ)-x|≤(h:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast lo))]
    have e : (s:ℝ)<x+h := by exact_mod_cast hi
    linarith
  have cancel : g*((s:ℝ)-center L p y) =
      g*((s:ℝ)-x)-(p:ℝ)*((d:ℝ)-(L.1*x+L.2)) := by
    change g*((s:ℝ)-((y:ℝ)-(p:ℝ)*L.2)/g)=_
    field_simp [gn]
    dsimp [g]
    rw [step]
    ring
  have decay : |g| * |(s:ℝ)-center L p y|≤(|g|+2)*h := calc
    _ = |g*((s:ℝ)-center L p y)| := (abs_mul ..).symm
    _ ≤ |g*((s:ℝ)-x)| + |(p:ℝ)*((d:ℝ)-(L.1*x+L.2))| := cancel ▸ abs_sub ..
    _ ≤ |g| * h+2*h := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ns (abs_nonneg _))
        (mul_le_mul pm line (abs_nonneg _) (by norm_num))
    _ = _ := by ring
  apply le_of_mul_le_mul_left (a:=|g|) _ gp
  calc
    _ ≤ (|g|+2)*h := decay
    _ ≤ (7*|g|)*h := by
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0≤(h:ℝ))
      change 1≤3*|g| at stable
      linarith
    _ = |g| * (7*(h:ℝ)) := by ring

private theorem row {k : ℕ} (hk : 3≤k) (M : Finset (ℝ×ℝ)) (h s a d i : ℕ)
    (_hd : h≤d) (hi : i<k) (lo : a+i*d≤s) (lt : s<a+i*d+h)
    (denied : ¬Away h M (a+i*d) d) : ∃j<k,j≠i ∧ hit M h s (a+j*d) := by
  classical
  unfold Away at denied
  push Not at denied
  obtain ⟨L,inM,bad⟩ := denied
  obtain ⟨j,hj,ji,p,po,pj,stable⟩ := chooseOffset hk hi L.1
  refine ⟨j,hj,ji,L,inM,p,po,nearby L po stable bad ?_ lo lt⟩
  have pc : (j:ℝ)-i=(p:ℝ) := by exact_mod_cast pj
  push_cast
  linear_combination (d:ℝ)*pc

private theorem window (z : ℝ) (h : ℕ) (S : Finset ℕ) (inside : ∀s∈S,|(s:ℝ)-z|≤7*(h:ℝ)) :
    S.card≤14*h+1 := by
  rcases S.eq_empty_or_nonempty with rfl|nonempty
  · simp
  let m := S.min' nonempty
  have minBound := (abs_le.mp (inside m (S.min'_mem _))).1
  have fit : S⊆Icc m (m+14*h) := by
    intro s hs
    have upper := (abs_le.mp (inside s hs)).2
    have b : (s:ℝ)≤(m:ℝ)+14*(h:ℝ) := by linarith
    exact mem_Icc.mpr ⟨S.min'_le s hs,by exact_mod_cast b⟩
  have n := card_le_card fit
  rw [Nat.card_Icc] at n
  omega

private theorem load (M : Finset (ℝ×ℝ)) (h y : ℕ) (S : Finset ℕ)
    (inside : ∀s∈S,hit M h s y) : S.card≤(56*h+4)*M.card := by
  classical
  let band (L : ℝ×ℝ) (p : ℤ) := S.filter (fun s : ℕ=>|(s:ℝ)-center L p y|≤7*(h:ℝ))
  have one (L : ℝ×ℝ) (p : ℤ) : (band L p).card≤14*h+1 :=
    window _ h _ (fun s hs=>(mem_filter.mp hs).2)
  have circles (L : ℝ×ℝ) : (offsets.biUnion (band L)).card≤56*h+4 := calc
    _ ≤ ∑p∈offsets,(band L p).card := card_biUnion_le
    _ ≤ ∑_p∈offsets,(14*h+1) := sum_le_sum (fun p _=>one L p)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,show offsets.card=4 by decide];omega
  have fit : S⊆M.biUnion (fun L=>offsets.biUnion (band L)) := by
    intro s hs
    obtain ⟨L,hL,p,hp,close⟩ := inside s hs
    exact mem_biUnion.mpr ⟨L,hL,mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hs,close⟩⟩⟩
  calc
    _ ≤ _ := card_le_card fit
    _ ≤ ∑L∈M,(offsets.biUnion (band L)).card := card_biUnion_le
    _ ≤ ∑_L∈M,(56*h+4) := sum_le_sum (fun L _=>circles L)
    _ = _ := by simp [Nat.mul_comm]

/-- The multiplicity of a forbidden affine tube is bounded independently of
its slope and intercept, including slopes of either sign. -/
theorem estimate {k N h : ℕ} (hk : 3≤k) (M : Finset (ℝ×ℝ)) (A W : Finset ℕ)
    (asub : A⊆range N) (af : APFree k A) (wsub : W⊆range N)
    (safe : ∀x∈W,¬Permitted k h (Away h M) A x) :
    W.card*r k h≤(N+h)*(r k N-A.card)+(2*(k*h)+1+(56*h+4)*M.card)*A.card :=
  transport (by omega) (Away h M) (hit M h) (row hk M h) (load M h) A W asub af wsub safe

/-- Disjoint progressions whose marked sites belong to W and whose common
differences avoid every affine tube. -/
theorem matching {k N h : ℕ} (hk : 3≤k) (M : Finset (ℝ×ℝ)) (A W : Finset ℕ)
    (asub : A⊆range N) (af : APFree k A) (wsub : W⊆range N) :
    ∃ C, Folds.Matching k (Edge k h (Away h M) A W) (A∪W) C ∧
      W.card*r k h≤(N+h)*(r k N-A.card)+(2*(k*h)+1+(56*h+4)*M.card)*A.card+
        (N+h+r k h)*(k*C.card) :=
  matching_of_estimate _ (fun B V=>estimate hk M B V) A W asub af wsub

/-- An independently defined growing width for the all-length consequence. -/
def width (k N : ℕ) := (inverseDensityLevel k N).sqrt.sqrt

theorem width_tendsto (k : ℕ) : Filter.Tendsto (width k) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 (fun m=>?_)
  filter_upwards [(inverseDensityLevel_tendsto k).eventually_ge_atTop ((m^2)^2)] with N n
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr n)

private theorem width_pow4_le (k N : ℕ) : (width k N)^4 ≤ inverseDensityLevel k N := by
  let L := inverseDensityLevel k N
  have h1 := Nat.sqrt_le' L.sqrt
  have h2 := Nat.sqrt_le' L
  change L.sqrt.sqrt^4≤L
  rw [show L.sqrt.sqrt^4=(L.sqrt.sqrt^2)^2 by ring]
  exact (Nat.pow_le_pow_left h1 2).trans h2

/-- At every sufficiently large length, uniformly over all exact maximizers
and all menus of at most width(k,N) affine lines, the fraction of sites
without a completion outside all tubes is less than 1/width(k,N). -/
theorem all_lengths {k : ℕ} (hk : 3≤k) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀A : Finset ℕ,A⊆range N → APFree k A → A.card=r k N →
      ∀M : Finset (ℝ×ℝ),M.card≤width k N → ∀W : Finset ℕ,W⊆range N →
      (∀x∈W,¬Permitted k (width k N) (Away (width k N) M) A x) → width k N*W.card<N := by
  filter_upwards [(width_tendsto k).eventually_ge_atTop (2*k+61),
    ((r_tendsto k hk).comp (width_tendsto k)).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (ack (4*k+1) (k+1))] with N large mass enough
  intro A asub af size M menu W wsub safe
  let h := width k N
  change 2*k+61≤h at large
  change 1≤r k h at mass
  change M.card≤h at menu
  have grow : 1≤h := by omega
  have max := inverseDensityLevel_mul_lt hk enough
  have bound := estimate hk M A W asub af wsub safe
  change W.card*r k h≤(N+h)*(r k N-A.card)+(2*(k*h)+1+(56*h+4)*M.card)*A.card at bound
  simp only [size,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at bound
  have sq : h≤h*h := Nat.le_mul_of_pos_left _ grow
  have twice : 2*k*h≤2*k*(h*h) := Nat.mul_le_mul_left _ sq
  have coeff : 2*(k*h)+1+(56*h+4)*M.card ≤ (2*k+61)*(h*h) := calc
    _ ≤ 2*(k*h)+1+(56*h+4)*h := Nat.add_le_add_left (Nat.mul_le_mul_left _ menu) _
    _ ≤ _ := by nlinarith only [twice,sq,grow]
  have paid : h*(2*(k*h)+1+(56*h+4)*M.card) ≤ inverseDensityLevel k N := calc
    _ ≤ h*((2*k+61)*(h*h)) := Nat.mul_le_mul_left _ coeff
    _ ≤ h*(h*(h*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ large)
    _ = h^4 := by ring
    _ ≤ _ := width_pow4_le k N
  have base := (Nat.le_mul_of_pos_right W.card mass).trans bound
  have times := Nat.mul_le_mul_left h base
  rw [←Nat.mul_assoc h _ (r k N)] at times
  exact (times.trans (Nat.mul_le_mul_right _ paid)).trans_lt max

end Erdos142CompletionLines
