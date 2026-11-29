import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # A box of comparable pairwise coprime moduli

Taking one more than consecutive multiples of h n! leaves the residue 1
modulo h and makes every pair coprime. Their complete residue systems
therefore enumerate all words of the mixed alphabet independently.
-/

namespace Erdos142CoprimeBoxes

open Finset

/-- The moduli are one more than successive multiples of h n!. -/
def modulus (n b h : ℕ) (i : Fin n) : ℕ :=
  let a := h*n.factorial
  1 + a*(b/a+i.val+1)

theorem modulus_shape (n b h : ℕ) (i : Fin n) : ∃ q : ℕ, modulus n b h i=h*q+1 := by
  refine ⟨n.factorial*(b/(h*n.factorial)+i.val+1),?_⟩
  dsimp [modulus]; ring

theorem modulus_bounds {n b h : ℕ} (hh : 0<h)
    (hb : (n+2)*(h*n.factorial)+2 ≤ b) (i : Fin n) :
    b ≤ modulus n b h i ∧ modulus n b h i ≤ 2*b := by
  let a := h*n.factorial
  have ha : 0<a := Nat.mul_pos hh (Nat.factorial_pos _)
  have hmod := Nat.mod_lt b ha
  have hdiv := Nat.div_add_mod b a
  have hi := Nat.mul_le_mul_left a (show i.val+1≤n by omega)
  have hb' : (n+2)*a+2 ≤ b := hb
  rw [Nat.add_mul] at hb'
  change b ≤ 1+a*(b/a+i.val+1) ∧ 1+a*(b/a+i.val+1) ≤ 2*b
  have hg : a ≤ a*(i.val+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_comm n a] at hb'
  rw [Nat.add_assoc,Nat.mul_add]
  omega

/-- The pairwise coprimality does not require a lower bound on the base. -/
theorem modulus_pairwise (n b h : ℕ) : Pairwise (fun i j : Fin n => (modulus n b h i).Coprime (modulus n b h j)) := by
  let a := h*n.factorial
  have inOrder (i j : Fin n) (hij : i.val<j.val) : (modulus n b h i).Coprime (modulus n b h j) := by
    by_contra hbad
    obtain ⟨q,hq,hqi,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hcop : (modulus n b h i).Coprime a := (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
    have hqa := hcop.of_dvd_left hqi
    have hd : q ∣ (j.val-i.val)*a := by
      apply (Nat.dvd_add_iff_right hqi).mpr
      convert hqj using 1
      have he : j.val-i.val+i.val=j.val := Nat.sub_add_cancel hij.le
      dsimp [modulus,a]
      linear_combination (h*n.factorial)*he
    have hd' : q ∣ j.val-i.val := hqa.dvd_mul_right.mp hd
    have hdiff : j.val-i.val ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hdiv : q ∣ a := (hd'.trans hdiff).trans (dvd_mul_left _ _)
    have he := Nat.eq_one_of_dvd_coprimes hcop hqi hdiv
    exact hq.ne_one he
  intro i j hij
  rcases lt_or_gt_of_ne (show i.val≠j.val from fun e => hij (Fin.ext e)) with hlt|hlt
  · exact inOrder i j hlt
  · exact (inOrder j i hlt).symm

/-- The coordinate map from a complete interval of residues to the word box. -/
def residues {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (x : Fin (∏ i,p i))
    (i : Fin n) : Fin (p i) := ⟨x.val%(p i),Nat.mod_lt _ (hp i)⟩

/-- The finite Chinese remainder theorem in independent coordinate form. -/
noncomputable def residueEquiv {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) : Fin (∏ i,p i) ≃ ((i : Fin n) → Fin (p i)) := by
  apply Equiv.ofBijective (residues p hp)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro w
    have hn : ∀ i ∈ (univ : Finset (Fin n)), p i≠0 := fun i _ => (hp i).ne'
    have hc : (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise (Function.onFun Nat.Coprime p) :=
      fun i _ j _ h => hcop h
    let x := Nat.chineseRemainderOfFinset (fun i => (w i).val) p univ hn hc
    refine ⟨⟨x,Nat.chineseRemainderOfFinset_lt_prod _ p hn hc⟩,?_⟩
    funext i
    apply Fin.ext
    have h := x.prop i (mem_univ i)
    change x.val%(p i) = (w i).val%(p i) at h
    change x.val%(p i)=(w i).val
    simpa only [Nat.mod_eq_of_lt (w i).isLt] using h
  · simp [Fintype.card_pi]

@[simp] theorem residueEquiv_apply {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) (x : Fin (∏ i,p i)) (i : Fin n) :
    (residueEquiv p hp hcop x i).val=x.val%(p i) := rfl

/-- Ordinary residue digits, also for integers beyond their first joint period. -/
def natResidues {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (z : ℕ) (i : Fin n) : Fin (p i) :=
  ⟨z%(p i),Nat.mod_lt _ (hp i)⟩

/-- A single scalar translate realizes the mean box density on the initial
integer interval. Each site sees every digit word exactly once per period. -/
theorem exists_common_shift {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) (Y : Finset ((i : Fin n) → Fin (p i))) (N : ℕ) :
    ∃ t < ∏ i,p i, ∃ S : Finset ℕ, S ⊆ range N ∧ (∀ j ∈ S, natResidues p hp (j+t) ∈ Y) ∧
      N*Y.card ≤ (∏ i,p i)*S.card := by
  classical
  let P := ∏ i,p i
  have hP : 0<P := Finset.prod_pos (fun i _ => hp i)
  let _ : NeZero P := ⟨hP.ne'⟩
  let E := residueEquiv p hp hcop
  let T (t : Fin P) := (range N).filter (fun j => natResidues p hp (j+t.val) ∈ Y)
  have translate (j : ℕ) (t : Fin P) : natResidues p hp (j+t.val) = E (t+(Fin.ofNat P j)) := by
    funext i
    apply Fin.ext
    change (j+t.val)%(p i)=((t+(Fin.ofNat P j)).val)%(p i)
    have hd : p i ∣ P := Finset.dvd_prod_of_mem p (mem_univ i)
    rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_mod_of_dvd _ hd,Nat.add_comm]
  have perSite (j : ℕ) : (∑ t : Fin P, if natResidues p hp (j+t.val) ∈ Y then 1 else 0) = Y.card := by
    simp only [translate]
    have ht := Equiv.sum_comp (Equiv.addRight (Fin.ofNat P j)) (fun v => if E v ∈ Y then 1 else (0:ℕ))
    have he := Equiv.sum_comp E (fun w => if w∈Y then 1 else (0:ℕ))
    exact ht.trans (by simpa only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using he)
  have total : N*Y.card = ∑ t : Fin P, (T t).card := by
    calc
      _ = ∑ j ∈ range N, ∑ t : Fin P, if natResidues p hp (j+t.val) ∈ Y then 1 else 0 := by simp [perSite]
      _ = _ := by rw [Finset.sum_comm]; simp only [T,Finset.sum_boole,Nat.cast_id]
  obtain ⟨t,_,ht⟩ := (univ : Finset (Fin P)).exists_max_image (fun i => (T i).card) univ_nonempty
  refine ⟨t.val,t.isLt,T t,filter_subset _ _,fun j hj => (mem_filter.mp hj).2,?_⟩
  calc
    _ = _ := total
    _ ≤ ∑ _ : Fin P, (T t).card := sum_le_sum (fun i _ => ht i (mem_univ i))
    _ = _ := by simp [P]

/-- An integer shorter than the common period and divisible by every modulus
must be zero. The moduli may be even. -/
theorem zero_of_dvd_of_lt {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) {x : ℕ}
    (hx : x < ∏ i,p i) (hd : ∀ i, p i ∣ x) : x=0 := by
  have hP : 0 < ∏ i,p i := Finset.prod_pos (fun i _ => hp i)
  let E := residueEquiv p hp hcop
  have he : E ⟨x,hx⟩ = E ⟨0,hP⟩ := by
    funext i
    apply Fin.ext
    change x%(p i)=0%(p i)
    simp [Nat.mod_eq_zero_of_dvd (hd i)]
  exact congrArg Fin.val (E.injective he)

open Filter
open scoped Topology

/-- For fixed h and all sufficiently large b, the dyadic interval (b,2b]
contains at least √b independent prime moduli, each congruent to 1 modulo h.
This polynomial size condition is useful even when log b is comparable to n. -/
theorem eventually_prime_moduli (h : ℕ) (hh : 0<h) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, n^2 ≤ b → ∃ p : Fin n → ℕ,
    (∀ i, b < p i ∧ p i ≤ 2*b ∧ (p i).Prime ∧ ∃ q : ℕ, p i=h*q+1) ∧
    Pairwise (fun i j => (p i).Coprime (p j)) := by
  classical
  let _ : NeZero h := ⟨hh.ne'⟩
  let A (b : ℕ) := (Ioc 0 b).filter (fun p => p.Prime ∧ p ≡ 1 [MOD h])
  let a : ℝ := (h.totient:ℝ)⁻¹
  have ha : 0<a := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hh)
  have pnt : Tendsto (fun b : ℕ => (A b).card*Real.log (b:ℝ)/(b:ℝ)) atTop (𝓝 a) := by
    simpa only [Function.comp_def,Nat.floor_natCast,A,a] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_left h)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have twice : Tendsto (fun b : ℕ => 2*b) atTop atTop :=
    tendsto_atTop.mpr (fun u => (eventually_ge_atTop u).mono (fun b hb => by omega))
  have upper := pnt.eventually_lt_const (show a < 5*a/4 by linarith)
  have lower := (pnt.comp twice).eventually_const_lt (show 7*a/8<a by linarith)
  have logLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (6*Real.log 2))
  have logSmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (show 0<a/4 by linarith))
  filter_upwards [upper,lower,logLarge,logSmall,eventually_ge_atTop 2] with b hub hlb hlog hsmall hb
  intro n hnb
  have hb' : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hlog' : 0<Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1<b by omega))
  change (A b).card*Real.log (b:ℝ)/(b:ℝ)<5*a/4 at hub
  change 7*a/8 < (A (2*b)).card*Real.log ((2*b:ℕ):ℝ)/((2*b:ℕ):ℝ) at hlb
  push_cast at hlb
  replace hub := (div_lt_iff₀ hb').mp hub
  replace hlb := (lt_div_iff₀ (by positivity : (0:ℝ)<2*b)).mp hlb
  rw [Real.log_mul (by norm_num) hb'.ne'] at hlb
  have log2b : Real.log 2+Real.log b ≤ 7/6*Real.log b := by
    change 6*Real.log 2 ≤ Real.log (b:ℝ) at hlog
    linarith
  have scaled := mul_le_mul_of_nonneg_left log2b (by positivity : 0≤((A (2*b)).card:ℝ))
  let P := A (2*b) \ A b
  have sub : A b ⊆ A (2*b) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1,by have := (mem_Ioc.mp h1).2; omega⟩,h2⟩
  have hcard : (P.card:ℝ)=((A (2*b)).card:ℝ)-(A b).card := by
    rw [show P.card=(A (2*b)).card-(A b).card from card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have hbnd : a*b/4 < (P.card:ℝ)*Real.log (b:ℝ) := by rw [hcard]; nlinarith only [scaled,hlb,hub]
  have hs : Real.log (b:ℝ) ≤ a/4*Real.sqrt b := by
    change ‖Real.log (b:ℝ)‖ ≤ a/4*‖(b:ℝ)^(1/2:ℝ)‖ at hsmall
    simpa only [← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg hlog'.le,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hsmall
  have hn' : (n:ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by exact_mod_cast hnb)
  have hncard : n ≤ P.card := by
    have hbound := mul_le_mul hn' hs hlog'.le (Real.sqrt_nonneg _)
    have heq : Real.sqrt b*(a/4*Real.sqrt b)=a*b/4 := by
      have hh' := Real.sq_sqrt hb'.le
      linear_combination (a/4)*hh'
    rw [heq] at hbound
    have hlt : (n:ℝ)<P.card := lt_of_mul_lt_mul_right (hbound.trans_lt hbnd) hlog'.le
    exact_mod_cast hlt.le
  obtain ⟨e⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin n) (β := ↥P)).mpr (by simpa using hncard)
  let p (i : Fin n) := (e i).val
  have good (i : Fin n) : b<p i ∧ p i≤2*b ∧ (p i).Prime ∧ p i ≡ 1 [MOD h] := by
    have he : p i∈P := (e i).property
    obtain ⟨hin,hout⟩ := mem_sdiff.mp he
    obtain ⟨hr,hpr,hmod⟩ := mem_filter.mp hin
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hr
    refine ⟨?_,hhi,hpr,hmod⟩
    by_contra! hle
    exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hle⟩,hpr,hmod⟩)
  refine ⟨p,fun i => ?_,?_⟩
  · obtain ⟨hlo,hhi,hpr,hm⟩ := good i
    have hpi : 1≤p i := by omega
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hpi).mp hm.symm
    exact ⟨hlo,hhi,hpr,q,by omega⟩
  · intro i j hij
    exact (Nat.coprime_primes (good i).2.2.1 (good j).2.2.1).mpr
      (fun eq => hij (e.injective (Subtype.ext eq)))

end Erdos142CoprimeBoxes
