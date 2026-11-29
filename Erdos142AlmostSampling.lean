import Erdos142EmpiricalMoment
import Erdos142BohrKernel

/-! Empirical approximation to a translated indicator, with a good fraction
of all sample words and the full size of its support retained. -/

noncomputable section
namespace Erdos142AlmostSampling
open Finset Erdos142Bohr Erdos142EmpiricalMoment
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def empirical {n : ℕ} (L : Finset G) (s : Fin n→G) (x : G) :=
  (∑ i,ind L (x-s i))/n

private theorem bernoulli (A L : Finset G) (hA : A.Nonempty) (x : G) :
    let θ := avg L A x
    let f := fun u : A => ind L (x-u.val)-θ
    (∀ u, |f u|≤1) ∧ Erdos142EmpiricalMoment.expect f=0 ∧ Erdos142EmpiricalMoment.expect (fun u => (f u)^2)≤θ := by
  let θ := avg L A x
  have cp : (0:ℝ)<A.card := by exact_mod_cast hA.card_pos
  have ct : ∑ u : A, ind L (x-u.val)=θ*A.card := by
    change (∑ u∈A.attach,ind L (x-u.val))=_
    rw [Finset.sum_attach A (fun u => ind L (x-u)),show θ=avg L A x from rfl,avg_eq]
    field_simp
  have hθ := avg_nonneg L A x
  have h1 := avg_le_one L A x
  change 0≤θ at hθ
  change θ≤1 at h1
  change (∀ u : A, |ind L (x-u.val)-θ|≤1) ∧ _ ∧ _
  constructor
  · intro u
    by_cases hh : x-u.val∈L <;> simp [ind,hh,abs_le,hθ,h1] <;> linarith
  constructor
  · simp only [Erdos142EmpiricalMoment.expect,sum_sub_distrib,sum_const,Fintype.card_coe,card_univ,nsmul_eq_mul,
      ct,mul_comm (A.card:ℝ),sub_self,zero_div,θ]
  · have sq (u : A) : (ind L (x-u.val)-θ)^2 =
        ind L (x-u.val)-2*θ*ind L (x-u.val)+θ^2 := by
      by_cases hh : x-u.val∈L <;> simp [ind,hh] <;> ring
    change (∑ u : A, (ind L (x-u.val)-θ)^2)/(Fintype.card A:ℝ) ≤ θ
    simp only [sq,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_coe,ct]
    exact (div_le_iff₀ cp).mpr (by nlinarith only [mul_nonneg (sq_nonneg θ) cp.le])

/-- Expected sample error at one location. -/
theorem pointwise {p n : ℕ} (hp : 0<p) (hn : p≤n) (A L : Finset G) (hA : A.Nonempty)
    (x : G) : Erdos142EmpiricalMoment.expect (fun s : Fin n→A =>
      (empirical L (fun i => (s i).val) x-avg L A x)^(2*p)) ≤ (3*(p:ℝ)/n)^p*avg L A x := by
  classical
  letI : Nonempty A := hA.to_subtype
  have hn' : (0:ℝ)<n := by exact_mod_cast hp.trans_le hn
  let θ := avg L A x
  let f (z : A) := ind L (x-z.val)-θ
  obtain ⟨hb,hz,hv⟩ := bernoulli A L hA x
  have m := (even_moment_bound hp hn f hb hz).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have e (s : Fin n→A) : empirical L (fun i => (s i).val) x-θ = (∑ i,f (s i))/(n:ℝ) := by
    simp only [empirical,f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  change Erdos142EmpiricalMoment.expect (fun s : Fin n→A => (empirical L (fun i => (s i).val) x-θ)^(2*p)) ≤ _
  simp only [e,div_pow,Erdos142EmpiricalMoment.expect,←sum_div]
  rw [div_right_comm]
  apply (div_le_iff₀ (by positivity)).mpr
  apply m.trans
  change (3*(p:ℝ)*n)^p*θ ≤ ((3*(p:ℝ))^p/(n:ℝ)^p)*θ*(n:ℝ)^(2*p)
  rw [show 2*p=p+p by omega,pow_add]
  field_simp
  ring_nf
  exact le_rfl

/-- The total even moment of the sample error depends on |L| and not |G|. -/
theorem approximation {p n : ℕ} (hp : 0<p) (hn : p≤n) (A L : Finset G) (hA : A.Nonempty) :
    Erdos142EmpiricalMoment.expect (fun s : Fin n→A => ∑ x : G,
      (empirical L (fun i => (s i).val) x-avg L A x)^(2*p)) ≤
      (3*(p:ℝ)/n)^p*L.card := by
  classical
  have swap : Erdos142EmpiricalMoment.expect (fun s : Fin n→A => ∑ x : G,
      (empirical L (fun i => (s i).val) x-avg L A x)^(2*p)) =
      ∑ x : G,Erdos142EmpiricalMoment.expect (fun s : Fin n→A => (empirical L (fun i => (s i).val) x-avg L A x)^(2*p)) := by
    simp only [Erdos142EmpiricalMoment.expect,←sum_div]; rw [sum_comm]
  rw [swap,←avg_sum L A hA,mul_sum]
  exact sum_le_sum (fun x _ => pointwise hp hn A L hA x)

/-- At least half of the words have error at most twice an upper bound on the mean. -/
theorem good_of_expect {n : ℕ} (A : Finset G) (hA : A.Nonempty)
    (E : (Fin n→A) → ℝ) {D : ℝ} (hd : 0≤D) (pos : ∀s,0≤E s)
    (total : Erdos142EmpiricalMoment.expect E≤D) :
    A.card^n ≤ 2*(univ.filter (fun s => E s≤2*D)).card := by
  classical
  let S := univ.filter fun s => E s≤2*D
  have hA' : 0<A.card := hA.card_pos
  have cp : (0:ℝ)<Fintype.card (Fin n→A) := by simp [Fintype.card_pi]; positivity
  change (∑ s,E s)/(Fintype.card (Fin n→A):ℝ) ≤ D at total
  have he := (div_le_iff₀ cp).mp total
  change A.card^n≤2*S.card
  by_contra! few
  have hc : Fintype.card (Fin n→A)=A.card^n := by simp [Fintype.card_pi]
  have hbad : (univ\S).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset (subset_univ _),card_univ,hc]
    omega
  have strict := sum_lt_sum_of_nonempty hbad (f:=fun _ => 2*D) (g:=E) (fun s hs => by
    have := (mem_sdiff.mp hs).2
    simpa [S] using this)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (by rw [←card_univ]; exact card_le_card (subset_univ _)),hc] at strict
  have lo := sum_le_sum_of_subset_of_nonneg (subset_univ (univ\S)) (f:=E) (fun s _ _ => pos s)
  rw [hc] at he
  have count : 2*(S.card:ℝ)<(A.card^n:ℕ) := by exact_mod_cast few
  nlinarith only [strict,lo,he,mul_nonneg (sub_nonneg.mpr count.le) hd]

/-- At least half the words satisfy twice the Erdos142EmpiricalMoment.expected moment bound. -/
theorem good_words {p n : ℕ} (hp : 0<p) (hn : p≤n) (A L : Finset G) (hA : A.Nonempty) :
    let D := (3*(p:ℝ)/n)^p*L.card
    let S := (univ : Finset (Fin n→A)).filter (fun s =>
      (∑x : G,(empirical L (fun i => (s i).val) x-avg L A x)^(2*p))≤2*D)
    A.card^n ≤ 2*S.card := by
  classical
  let D := (3*(p:ℝ)/n)^p*L.card
  let E (s : Fin n→A) := ∑ x : G,(empirical L (fun i => (s i).val) x-avg L A x)^(2*p)
  let S := univ.filter fun s => E s≤2*D
  exact good_of_expect A hA E (D:=D) (by change 0≤(3*(p:ℝ)/n)^p*L.card; positivity)
    (fun _ => sum_nonneg (fun _ _ => (even_two_mul p).pow_nonneg _)) (approximation hp hn A L hA)

/-- Restricting the sample error to W bounds its mean by the volume of W. -/
theorem good_local {p n : ℕ} (hp : 0<p) (hn : p≤n) (A L W : Finset G) (hA : A.Nonempty) :
    let D := (3*(p:ℝ)/n)^p*W.card
    A.card^n ≤ 2*(univ.filter (fun s : Fin n→A => (∑ x∈W,
      (empirical L (fun i => (s i).val) x-avg L A x)^(2*p))≤2*D)).card := by
  apply good_of_expect A hA _ (by positivity) (fun _ => sum_nonneg (fun _ _ => (even_two_mul p).pow_nonneg _))
  simp only [Erdos142EmpiricalMoment.expect,←sum_div]
  rw [sum_comm]
  have lim (x : G) : (∑ s : Fin n→A, (empirical L (fun i => (s i).val) x-avg L A x)^(2*p)) /
      (Fintype.card (Fin n→A):ℝ) ≤ (3*(p:ℝ)/n)^p :=
    (pointwise hp hn A L hA x).trans (mul_le_of_le_one_right (by positivity) (avg_le_one L A x))
  rw [sum_div]
  simpa only [sum_const,nsmul_eq_mul,mul_comm (W.card:ℝ)] using sum_le_sum (s:=W) (fun x _ => lim x)

end Erdos142AlmostSampling
