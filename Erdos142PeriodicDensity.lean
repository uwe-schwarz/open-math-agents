import Erdos142GeneralPacking
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Density of periodic words forbidding a bounded range of progression steps -/

namespace Erdos142General.Periodic

open Finset

/-- A finite word has no k-term progression with positive step at most D. -/
def LocalFree (k D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, d ≤ D → (∀ j < k, a+j*d ∈ S) → d=0

/-- The bounded-step condition for the periodic extension of a word. -/
def CyclicFree (k D p : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ a : ZMod p, ∀ d : ℕ, d ≤ D → (∀ j < k, a+((j*d : ℕ) : ZMod p) ∈ A) → d=0

/-- The supremum of the densities of periodic bounded-step words. -/
noncomputable def rho (k D : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (p : ℕ) (_ : 0 < p) (A : Finset (ZMod p)),
    CyclicFree k D p A ∧ x=(A.card:ℝ)/p}

/-- A decidable bounded version of the local condition, for the finite search. -/
def wordTest (k D L : ℕ) (S : Finset ℕ) : Bool :=
  decide (∀ a ∈ range L, ∀ d ∈ range (D+1), (∀ j ∈ range k, a+j*d ∈ S) → d=0)

/-- The bounded-step maximum on a finite interval, evaluated over binary words. -/
def localMax (k D L : ℕ) : ℕ :=
  ((range L).powerset.filter (fun S => wordTest k D L S)).sup Finset.card

theorem test_iff {k D L : ℕ} (hk : 0<k) {S : Finset ℕ} (hS : S ⊆ range L) :
    wordTest k D L S = true ↔ LocalFree k D S := by
  simp only [wordTest,decide_eq_true_eq,mem_range]
  constructor
  · intro h a d hd hj
    have ha : a<L := by simpa using mem_range.mp (hS (hj 0 hk))
    exact h a ha d (by omega) hj
  · intro h a _ d hd hj
    exact h a d (by omega) hj

theorem local_le_max {k D L : ℕ} (hk : 0<k) {S : Finset ℕ}
    (hS : S ⊆ range L) (hf : LocalFree k D S) : S.card ≤ localMax k D L :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS,(test_iff hk hS).mpr hf⟩)

theorem local_spec {k D : ℕ} (hk : 0<k) (L : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range L ∧ LocalFree k D S ∧ S.card=localMax k D L := by
  let sets := (range L).powerset.filter (fun S => wordTest k D L S)
  have h0 : LocalFree k D ∅ := by intro a d _ h; exact (notMem_empty _ (h 0 hk)).elim
  have he : sets.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    (test_iff hk (empty_subset _)).mpr h0⟩⟩
  obtain ⟨A,hA,hm⟩ := sets.exists_max_image Finset.card he
  obtain ⟨hs,hf⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp hs,(test_iff hk (mem_powerset.mp hs)).mp hf,
    le_antisymm (le_sup (f := Finset.card) hA) (Finset.sup_le hm)⟩

private theorem bounded (k D : ℕ) : BddAbove {x : ℝ | ∃ (p : ℕ) (_ : 0 < p) (A : Finset (ZMod p)),
    CyclicFree k D p A ∧ x=(A.card:ℝ)/p} := by
  refine ⟨1,?_⟩
  rintro x ⟨p,hp,A,_,rfl⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  have hh : A.card ≤ p := by simpa only [ZMod.card] using A.card_le_univ
  apply (div_le_iff₀ (by exact_mod_cast hp : 0<(p:ℝ))).mpr
  simpa using (show (A.card:ℝ) ≤ p by exact_mod_cast hh)

/-- Increasing the cutoff can only remove admissible periodic words. -/
theorem antitone_cutoff {k : ℕ} (hk : 0<k) : Antitone (rho k) := by
  intro D E de
  apply csSup_le
  · exact ⟨0,1,by decide,∅,by intro a d _ h; exact (notMem_empty _ (h 0 hk)).elim,by simp⟩
  · rintro _ ⟨p,hp,A,hf,rfl⟩
    exact le_csSup (bounded k D) ⟨p,hp,A,fun a d hd h=>hf a d (hd.trans de) h,rfl⟩

theorem of_period {k D p : ℕ} (hp : 0<p) {A : Finset (ZMod p)}
    (allowed : CyclicFree k D p A) : (A.card:ℝ)/p≤rho k D :=
  le_csSup (bounded k D) ⟨p,hp,A,allowed,rfl⟩

/-- A length-L word can be repeated with a gap of exactly D zeros, preserving
all restrictions on progressions of step at most D. -/
theorem repeat_image {k D L : ℕ} (hp : 0<L+D) {S : Finset ℕ}
    (hS : S ⊆ range L) (hf : LocalFree k D S) :
    let A := S.image (fun n : ℕ => (n : ZMod (L+D)))
    CyclicFree k D (L+D) A ∧ A.card=S.card := by
  let p := L+D
  let _ : NeZero p := ⟨hp.ne'⟩
  let A := S.image (fun n : ℕ => (n : ZMod p))
  have site {z : ZMod p} (hz : z ∈ A) : z.val ∈ S := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [ZMod.val_natCast_of_lt (show i<p by have := mem_range.mp (hS hi); dsimp [p]; omega)]
    exact hi
  have inject : Set.InjOn (fun n : ℕ => (n : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy he
    have h := congrArg ZMod.val he
    have lx := mem_range.mp (hS hx)
    have ly := mem_range.mp (hS hy)
    rwa [ZMod.val_natCast_of_lt (show x<p by dsimp [p]; omega),
      ZMod.val_natCast_of_lt (show y<p by dsimp [p]; omega)] at h
  refine ⟨?_,card_image_of_injOn inject⟩
  intro a d hd terms
  have noWrap (j : ℕ) (hj : j<k) : (a+((j*d:ℕ):ZMod p)).val=a.val+j*d := by
    induction j with
    | zero => simp
    | succ j ih =>
      let b : ZMod p := a+((j*d:ℕ):ZMod p)
      have hb : b.val<L := mem_range.mp (hS (site (terms j (by omega))))
      have hmod : a+(((j+1)*d:ℕ):ZMod p)=((b.val+d:ℕ):ZMod p) := by
        simp only [Nat.add_mul,one_mul,Nat.cast_add,ZMod.natCast_zmod_val,b,add_assoc]
      rw [hmod,ZMod.val_natCast_of_lt (show b.val+d<p by dsimp [p]; omega)]
      change (a+((j*d:ℕ):ZMod p)).val+d=_
      rw [ih (by omega),Nat.succ_mul,Nat.add_assoc]
  apply hf a.val d hd
  intro j hj
  rw [← noWrap j hj]
  exact site (terms j hj)

/-- A periodic word realizing the density of a padded finite word. -/
theorem repeat_word {k D L : ℕ} (hp : 0<L+D) {S : Finset ℕ}
    (hS : S ⊆ range L) (hf : LocalFree k D S) :
    ∃ A : Finset (ZMod (L+D)), CyclicFree k D (L+D) A ∧ A.card=S.card :=
  ⟨_,repeat_image hp hS hf⟩

/-- The periodic density dominates the computable lower bound of any trial length. -/
theorem local_lower {k D L : ℕ} (hk : 0<k) (hp : 0<L+D) :
    (localMax k D L:ℝ)/(L+D:ℕ) ≤ rho k D := by
  obtain ⟨S,hS,hf,hs⟩ := local_spec (D := D) hk L
  obtain ⟨A,ha,hc⟩ := repeat_word hp hS hf
  apply le_csSup (bounded k D)
  exact ⟨L+D,hp,A,ha,by rw [hc,hs]⟩

/-- Window averaging bounds the density of every admissible periodic word. -/
private theorem words_upper {k D p : ℕ} (hk : 0<k) (hp : 0<p) (A : Finset (ZMod p))
    (ha : CyclicFree k D p A) (L : ℕ) : L*A.card ≤ p*localMax k D L := by
  classical
  let _ : NeZero p := ⟨hp.ne'⟩
  let W (b : ZMod p) := (range L).filter (fun i : ℕ => b+(i:ZMod p) ∈ A)
  have hw (b : ZMod p) : (W b).card ≤ localMax k D L := by
    apply local_le_max hk (filter_subset _ _)
    intro a d hd hj
    apply ha (b+(a:ZMod p)) d hd
    intro j h
    simpa only [Nat.cast_add,add_assoc] using (mem_filter.mp (hj j h)).2
  have shift (i : ℕ) : (∑ b : ZMod p, if b+(i:ZMod p) ∈ A then 1 else 0)=A.card := by
    have he := Equiv.sum_comp (Equiv.addRight (i:ZMod p)) (fun b => if b∈A then 1 else (0:ℕ))
    change (∑ b : ZMod p, if b+(i:ZMod p)∈A then 1 else 0) = (∑ b : ZMod p, if b∈A then 1 else (0:ℕ)) at he
    simpa only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using he
  calc
    L*A.card = ∑ i ∈ range L, ∑ b : ZMod p, if b+(i:ZMod p)∈A then 1 else 0 := by simp [shift]
    _ = ∑ b : ZMod p, (W b).card := by rw [Finset.sum_comm]; simp only [W,Finset.sum_boole,Nat.cast_id]
    _ ≤ ∑ _ : ZMod p, localMax k D L := sum_le_sum (fun b _ => hw b)
    _ = p*localMax k D L := by simp [ZMod.card]

/-- The periodic density lies below the computable upper bound of any trial length. -/
theorem local_upper {k D L : ℕ} (hk : 0<k) (hL : 0<L) : rho k D ≤ (localMax k D L:ℝ)/L := by
  apply csSup_le
  · exact ⟨0,1,by decide,∅,by intro a d _ h; exact (notMem_empty _ (h 0 hk)).elim,by simp⟩
  · rintro x ⟨p,hp,A,hf,rfl⟩
    apply (div_le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<p) (by exact_mod_cast hL : (0:ℝ)<L)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using words_upper hk hp A hf L : A.card*L ≤ localMax k D L*p)

/-- The unrestricted extremal number is a lower trial word at every length. -/
theorem unrestricted_lower {k D n : ℕ} (hk : 0<k) (hn : 0<n+D) : (r k n:ℝ)/(n+D:ℕ) ≤ rho k D := by
  obtain ⟨A,hs,hf,hc⟩ := r_spec hk n
  have hh := local_le_max hk hs (D := D) (fun a d _ h => hf a d h)
  rw [hc] at hh
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)).trans (local_lower hk hn)

/-- At the critical window length all progression steps already lie in the cutoff. -/
theorem local_critical {k D : ℕ} (hk : 2≤k) :
    localMax k D ((k-1)*D+1)=r k ((k-1)*D+1) := by
  obtain ⟨S,hs,hf,hcard⟩ := local_spec (D := D) (by omega : 0<k) ((k-1)*D+1)
  obtain ⟨A,ha,hg,haCard⟩ := r_spec (by omega : 0<k) ((k-1)*D+1)
  apply le_antisymm
  · rw [← hcard]
    apply le_r hs
    intro a d h
    have last := mem_range.mp (hs (h (k-1) (by omega)))
    have hd : d≤D := Nat.le_of_mul_le_mul_left (show (k-1)*d ≤ (k-1)*D by omega) (by omega)
    exact hf a d hd h
  · rw [← haCard]
    exact local_le_max (by omega) ha (fun a d _ h => hg a d h)

/-- An independent upper estimate by the unrestricted critical window. -/
theorem unrestricted_upper {k D : ℕ} (hk : 2≤k) :
    rho k D ≤ (r k ((k-1)*D+1):ℝ)/((k-1)*D+1:ℕ) := by
  rw [← local_critical hk]
  exact local_upper (by omega) (by omega)

open Filter Asymptotics
open scoped Topology Asymptotics

/-- The density of an extremal finite word. -/
noncomputable def density (k n : ℕ) : ℝ := (r k n:ℝ)/n

/-- Uniform slow variation on each compact range of scale factors. -/
def StableOnScales (f : ℕ → ℝ) : Prop :=
  ∀ (B : ℕ) (ε : ℝ), 0<ε → ∃ T : ℕ, ∀ n ≥ T, ∀ m, n ≤ m → m ≤ B*n →
    |Real.log (f m)-Real.log (f n)| ≤ ε

private def LogsClose (f g : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0<ε →
  ∃ T : ℕ, ∀ n ≥ T, |Real.log (f n)-Real.log (g n)| ≤ ε

theorem r_pos {k n : ℕ} (hk : 2≤k) (hn : 0<n) : 0<r k n := by
  have hset : ({0}:Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hfree : APFree k {0} := by
    intro a d h
    have hh := h 1 (by omega)
    simp only [one_mul,mem_singleton,Nat.add_eq_zero_iff] at hh
    exact hh.2
  have hs := le_r hset hfree
  simp only [card_singleton] at hs
  omega

theorem rho_pos {k : ℕ} (hk : 2≤k) (D : ℕ) : 0<rho k D := by
  have hs := unrestricted_lower (k := k) (n := 1) (D := D) (by omega) (by omega)
  have hpos : (0:ℝ)<r k 1 := by exact_mod_cast r_pos hk (by decide : 0<1)
  exact lt_of_lt_of_le (by positivity) hs

theorem density_pos {k n : ℕ} (hk : 2≤k) (hn : 0<n) : 0<density k n :=
  div_pos (by exact_mod_cast r_pos hk hn) (by exact_mod_cast hn)

theorem at_same_length {k n : ℕ} (hk : 2≤k) (hn : 0<n) : rho k n ≤ density k n := by
  obtain ⟨S,hs,hf,hcard⟩ := local_spec (D := n) (by omega : 0<k) n
  have hfree : APFree k S := by
    intro a d hj
    have h := mem_range.mp (hs (hj 1 (by omega)))
    simp only [one_mul] at h
    exact hf a d (by omega) hj
  have hmax := le_r hs hfree
  rw [hcard] at hmax
  exact (local_upper (k := k) (D := n) (by omega) hn).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmax) (by positivity))

/-- The logarithmic error from periodically padding an n-letter word costs at
most D/n, whatever the scale of the initial word. -/
theorem log_padding {k n : ℕ} (hk : 2≤k) (hn : 0<n) (D : ℕ) :
    Real.log (density k n)-Real.log (rho k D) ≤ (D:ℝ)/n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs := unrestricted_lower (k := k) (n := n) (D := D) (by omega) (by omega)
  push_cast at hs
  have hden : (0:ℝ)<n+D := by positivity
  have hh : density k n ≤ rho k D*(1+(D:ℝ)/n) := by
    rw [density,div_le_iff₀ hn']
    calc _ ≤ rho k D*(n+D) := (div_le_iff₀ hden).mp hs
         _ = _ := by field_simp
  have hpos : (0:ℝ)<1+(D:ℝ)/n := by positivity
  have hlog := Real.log_le_log (density_pos hk hn) hh
  rw [Real.log_mul (rho_pos hk D).ne' hpos.ne'] at hlog
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_gap_nonneg {k n : ℕ} (hk : 2≤k) (hn : 0<n) :
    0 ≤ Real.log (density k n)-Real.log (rho k n) :=
  sub_nonneg.mpr (Real.log_le_log (rho_pos hk n) (at_same_length hk hn))

private theorem large_factor {ε : ℝ} (he : 0<ε) : ∃ C : ℕ, 0<C ∧ 1/(C:ℝ) < ε/2 := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2/ε)
  have hpos : (0:ℝ)<C := (by positivity : (0:ℝ)<2/ε).trans hC
  refine ⟨C,by exact_mod_cast hpos,?_⟩
  rw [div_lt_iff₀ hpos]
  have hh := (div_lt_iff₀ he).mp hC
  nlinarith

private theorem close_of_density {k : ℕ} (hk : 2≤k) (hs : StableOnScales (density k)) :
    LogsClose (density k) (rho k) := by
  intro ε he
  obtain ⟨C,hC,hsmall⟩ := large_factor he
  obtain ⟨T,hT⟩ := hs C (ε/2) (by positivity)
  refine ⟨max T 1,fun n hn => ?_⟩
  have hn' : 0<n := by omega
  have h := hT n (by omega) (C*n) (Nat.le_mul_of_pos_left n hC) le_rfl
  have hp := log_padding hk (Nat.mul_pos hC hn') n
  have div : (n:ℝ)/(C*n:ℕ)=1/(C:ℝ) := by
    push_cast
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn'.ne'
    field_simp
  rw [div] at hp
  rw [abs_of_nonneg (log_gap_nonneg hk hn')]
  linarith [(abs_le.mp h).1]

private theorem close_of_periodic {k : ℕ} (hk : 2≤k) (hs : StableOnScales (rho k)) :
    LogsClose (density k) (rho k) := by
  intro ε he
  obtain ⟨C,hC,hsmall⟩ := large_factor he
  obtain ⟨T,hT⟩ := hs (2*C) (ε/2) (by positivity)
  refine ⟨C*(T+1),fun n hn => ?_⟩
  let D := n/C
  have ht : T+1≤D := (Nat.le_div_iff_mul_le hC).mpr (by simpa only [Nat.mul_comm] using hn)
  have hDn : D≤n := Nat.div_le_self _ _
  have hn' : 0<n := by omega
  have hlen : n ≤ 2*C*D := by
    have hm := Nat.mod_lt n hC
    have heq := Nat.div_add_mod n C
    change C*D+n%C=n at heq
    have hCD : C ≤ C*D := Nat.le_mul_of_pos_right C (by omega)
    calc n ≤ C*D+C*D := by omega
         _ = _ := by ring
  have h := hT D (by omega) n hDn hlen
  have hrat : (D:ℝ)/n ≤ 1/(C:ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hn' : (0:ℝ)<n) (by exact_mod_cast hC : (0:ℝ)<C),one_mul]
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.mul_div_le n C : D*C≤n)
  have hp := log_padding hk hn' D
  rw [abs_of_nonneg (log_gap_nonneg hk hn')]
  linarith [(abs_le.mp h).1]

private theorem stable_transfer {f g : ℕ → ℝ} (hfg : LogsClose f g) (hf : StableOnScales f) :
    StableOnScales g := by
  intro B ε he
  obtain ⟨U,hU⟩ := hfg (ε/3) (by positivity)
  obtain ⟨T,hT⟩ := hf B (ε/3) (by positivity)
  refine ⟨max U T,fun n hn m hm hBm => ?_⟩
  have hn' := abs_le.mp (hU n (by omega))
  have hm' := abs_le.mp (hU m (by omega))
  have hh := abs_le.mp (hT n (by omega) m hm hBm)
  apply abs_le.mpr
  constructor <;> linarith [hn'.1,hn'.2,hm'.1,hm'.2,hh.1,hh.2]

/-- Uniform slow variation of the finite extremal density is equivalent to
uniform slow variation of the independently evaluated periodic density. -/
theorem stable_iff {k : ℕ} (hk : 2≤k) : StableOnScales (density k) ↔ StableOnScales (rho k) := by
  constructor
  · intro h; exact stable_transfer (close_of_density hk h) h
  · intro h
    apply stable_transfer (f := rho k) _ h
    intro ε he
    obtain ⟨T,hT⟩ := close_of_periodic hk h ε he
    exact ⟨T,fun n hn => by simpa only [abs_sub_comm] using hT n hn⟩

private theorem equivalent_of_close {k : ℕ} (hk : 2≤k) (hclose : LogsClose (density k) (rho k)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  have hlim : Tendsto (fun n => Real.log (density k n)-Real.log (rho k n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨T,hT⟩ := hclose (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop T] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hT n hn).trans_lt (by linarith)
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have hl := Real.continuous_exp.continuousAt.tendsto.comp hlim
    rw [Real.exp_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    change Real.exp (Real.log (density k n)-Real.log (rho k n))=(r k n:ℝ)/((n:ℝ)*rho k n)
    rw [Real.exp_sub,Real.exp_log (density_pos hk hn),Real.exp_log (rho_pos hk n),density,div_div]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero (by exact_mod_cast (show n≠0 by omega)) (rho_pos hk n).ne'

/-- Slow variation of the periodic density would give an asymptotic equivalent
for the unrestricted extremal number on every integer scale. -/
theorem equivalent_of_periodic_stable {k : ℕ} (hk : 2≤k) (hs : StableOnScales (rho k)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) :=
  equivalent_of_close hk (close_of_periodic hk hs)

private theorem tendsto_mul_nat {a : ℕ} (ha : 0<a) : Tendsto (fun n : ℕ => a*n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn using hn.trans (Nat.le_mul_of_pos_left n ha)

/-- Convergence of the numerical doubling ratio to two suffices to identify
an independent asymptotic equivalent on all integer lengths. -/
theorem equivalent_of_doubling {k : ℕ} (hk : 2≤k)
    (h : Tendsto (fun n : ℕ => (r k (2*n):ℝ)/(2*r k n)) atTop (𝓝 1)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  have hstep : Tendsto (fun n : ℕ => Real.log (density k (2*n))-Real.log (density k n)) atTop (𝓝 0) := by
    have hh := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    rw [Real.log_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    change Real.log ((r k (2*n):ℝ)/(2*r k n))=_
    rw [← Real.log_div (density_pos hk (by omega : 0<2*n)).ne' (density_pos hk hn).ne']
    congr 1
    dsimp [density]
    push_cast
    have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    field_simp
  have iter (j : ℕ) : Tendsto (fun n : ℕ => Real.log (density k (2^j*n))-Real.log (density k n)) atTop (𝓝 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := (hstep.comp (tendsto_mul_nat (a := 2^j) (by positivity))).add ih
      rw [add_zero] at ht
      apply ht.congr'
      apply Filter.Eventually.of_forall
      intro n
      simp only [Function.comp_apply,pow_succ',Nat.mul_assoc]
      ring
  apply equivalent_of_close hk
  intro ε he
  obtain ⟨C,hC,hsmall⟩ := large_factor he
  let q := 2^C
  have hq : 0<q := by dsimp [q]; positivity
  have hCq : C≤q := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hrq : (0:ℝ)<q := by exact_mod_cast hq
  have hfrac : 1/(q:ℝ) ≤ 1/(C:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hC) (by exact_mod_cast hCq)
  have hlim := (Metric.tendsto_nhds.mp (iter C)) (ε/2) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hlim
  refine ⟨max 1 T,fun n hn => ?_⟩
  have hn' : 0<n := by omega
  have herr := hT n (by omega)
  rw [Real.dist_eq,sub_zero] at herr
  change |Real.log (density k (q*n))-Real.log (density k n)| < ε/2 at herr
  have hpad := log_padding hk (Nat.mul_pos hq hn') n
  have div : (n:ℝ)/(q*n:ℕ)=1/(q:ℝ) := by
    push_cast
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn'.ne'
    field_simp
  rw [div] at hpad
  rw [abs_of_nonneg (log_gap_nonneg hk hn')]
  linarith [(abs_lt.mp herr).1]

end Erdos142General.Periodic
