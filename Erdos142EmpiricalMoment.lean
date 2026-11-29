import Mathlib

/-! Even moments of empirical averages on finite sets, with variance retained.
Expansion into words counts only samples in which every used index occurs twice or more. -/

noncomputable section
namespace Erdos142EmpiricalMoment
open Finset
variable {Ω : Type*} [Fintype Ω]

def expect (f : Ω → ℝ) : ℝ := (∑ x,f x)/Fintype.card Ω

private def mult {n m : ℕ} (w : Fin m → Fin n) (j : Fin n) :=
  (univ.filter fun i => w i=j).card

private theorem mult_sum {n m : ℕ} (w : Fin m → Fin n) :
    ∑ j∈univ.image w,mult w j=m := by
  have H := sum_fiberwise_of_maps_to (s:=univ) (t:=univ.image w) (g:=w)
    (fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩) (fun _ => (1:ℕ))
  simpa [mult] using H

private def surviving (p n : ℕ) :=
  univ.filter (fun w : Fin (2*p) → Fin n => ∀ j, mult w j≠1)

private theorem surviving_card {p n : ℕ} (hp : p≤n) :
    (surviving p n).card ≤ n.choose p*p^(2*p) := by
  classical
  let C := (univ : Finset (Fin n)).powersetCard p
  let V (s : Finset (Fin n)) := Fintype.piFinset (fun _ : Fin (2*p) => s)
  have hsub : surviving p n⊆C.biUnion V := by
    intro w hw
    have good := (mem_filter.mp hw).2
    have h (j : Fin n) (hj : j∈univ.image w) : 2 ≤ mult w j := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have hm : 0 < mult w (w i) := card_pos.mpr ⟨i,by simp⟩
      have := good (w i)
      omega
    have size := sum_le_sum h
    rw [mult_sum] at size
    simp only [sum_const,nsmul_eq_mul] at size
    change (univ.image w).card*2≤2*p at size
    obtain ⟨t,ht,_,htp⟩ := exists_subsuperset_card_eq (subset_univ (univ.image w))
      (show (univ.image w).card≤p by omega) (by simpa using hp)
    exact mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨subset_univ _,htp⟩,
      Fintype.mem_piFinset.mpr (fun i => ht (mem_image.mpr ⟨i,mem_univ _,rfl⟩))⟩
  calc
    _ ≤ (C.biUnion V).card := card_le_card hsub
    _ ≤ ∑ t∈C,(V t).card := card_biUnion_le
    _ = ∑ _t∈C,p^(2*p) := sum_congr rfl fun t ht => by
      have ht' := (mem_powersetCard.mp ht).2
      simp [V,ht']
    _ = _ := by simp [C,nsmul_eq_mul]

private theorem factor {p n : ℕ} (f : Ω→ℝ) (w : Fin (2*p)→Fin n) :
    expect (fun x : Fin n → Ω => ∏ i,f (x (w i))) =
      ∏ j,expect (fun z => (f z)^(mult w j)) := by
  have e (x : Fin n → Ω) : (∏ i,f (x (w i)))=∏ j,(f (x j))^(mult w j) := by
    have H := prod_fiberwise_eq_prod_filter' (univ : Finset (Fin (2*p))) univ w (fun j => f (x j))
    simpa [mult] using H.symm
  simp only [expect,e,prod_div_distrib,Finset.prod_const,card_univ,
    Fintype.card_pi,Fintype.card_fin,Nat.cast_pow]
  rw [Fintype.prod_sum (fun j z => (f z)^(mult w j))]

private theorem moment_norm [Nonempty Ω] (f : Ω→ℝ) (hf : ∀ z, |f z|≤1) (d : ℕ) :
    |expect (fun z => (f z)^d)|≤1 := by
  have hΩ : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [expect,abs_div,abs_of_pos hΩ]
  apply (div_le_one hΩ).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z : Ω,(1:ℝ) := sum_le_sum fun z _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf z)
    _ = _ := by simp

private theorem moment_var [Nonempty Ω] (f : Ω→ℝ) (hf : ∀ z, |f z|≤1) {d : ℕ}
    (hd : 2≤d) :
    |expect (fun z => (f z)^d)|≤expect (fun z => (f z)^2) := by
  have hΩ : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [expect,expect,abs_div,abs_of_pos hΩ]
  apply div_le_div_of_nonneg_right _ hΩ.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_pow,←sq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg _) (hf z) hd

/-- An elementary variance-sensitive estimate for independent copies of a bounded
centered variable. The factor in front of the variance is at most (e p n)^p. -/
theorem even_moment [Nonempty Ω] {p n : ℕ} (hp : 0<p) (hn : p≤n)
    (f : Ω→ℝ) (hf : ∀ x, |f x|≤1) (hz : expect f=0) :
    expect (fun x : Fin n→Ω => (∑ j,f (x j))^(2*p)) ≤
      (n.choose p*p^(2*p):ℕ)*expect (fun z => (f z)^2) := by
  classical
  let M (w : Fin (2*p)→Fin n) :=
    ∏ j,expect (fun z => (f z)^(mult w j))
  have ex : expect (fun x : Fin n→Ω => (∑ j,f (x j))^(2*p)) = ∑ w,M w := by
    simp_rw [Fintype.sum_pow]
    unfold expect
    rw [sum_comm,Finset.sum_div]
    exact sum_congr rfl fun w _ => factor f w
  rw [ex]
  have zero (w) (hw : w∉surviving p n) : M w=0 := by
    obtain ⟨j,hj⟩ : ∃ j, mult w j=1 := by simpa [surviving] using hw
    apply prod_eq_zero (mem_univ j)
    simpa only [hj,pow_one] using hz
  rw [←sum_subset (subset_univ (surviving p n)) (fun w _ => zero w)]
  have hvar : 0≤expect (fun z => (f z)^2) := by unfold expect; positivity
  have each (w) (hw : w∈surviving p n) : M w≤expect (fun z => (f z)^2) := by
    let i : Fin (2*p) := ⟨0,by omega⟩
    let j := w i
    have gt : 0 < mult w j := card_pos.mpr ⟨i,by simp [j]⟩
    have hm : 2 ≤ mult w j := by have := (mem_filter.mp hw).2 j; omega
    apply (le_abs_self (M w)).trans
    rw [show |M w| = ∏ t,|expect (fun z => (f z)^(mult w t))| by simp [M,abs_prod]]
    calc
      _ ≤ ∏ t : Fin n, (if t=j then expect (fun z => (f z)^2) else 1) := by
        apply prod_le_prod₀ (fun t _ => abs_nonneg _)
        intro t _
        split_ifs with he
        · subst t; exact moment_var f hf hm
        · exact moment_norm f hf _
      _ = _ := by simp
  have tot := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at tot
  exact tot.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast surviving_card hn) hvar)


theorem choose_moment (p n : ℕ) :
    (n.choose p*p^(2*p):ℕ) ≤ (3*(p:ℝ)*n)^p := by
  have fac : (0:ℝ)<p.factorial := by exact_mod_cast p.factorial_pos
  have bin : (p.factorial:ℝ)*n.choose p≤(n:ℝ)^p := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n p ▸ Nat.descFactorial_le_pow n p)
  have ex := Real.pow_div_factorial_le_exp (p:ℝ) (by positivity : 0≤(p:ℝ)) p
  rw [show Real.exp (p:ℝ)=(Real.exp 1)^p by simpa using Real.exp_nat_mul 1 p] at ex
  have pe := (div_le_iff₀ fac).mp (ex.trans (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le p))
  push_cast
  rw [show 2*p=p+p by omega,pow_add]
  calc
    _ = (n.choose p:ℝ)*(p:ℝ)^p*(p:ℝ)^p := by ring
    _ ≤ (n.choose p:ℝ)*(3^p*p.factorial)*(p:ℝ)^p := by gcongr
    _ = ((p.factorial:ℝ)*n.choose p)*(3:ℝ)^p*(p:ℝ)^p := by ring
    _ ≤ (n:ℝ)^p*(3:ℝ)^p*(p:ℝ)^p := by gcongr
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem even_moment_bound [Nonempty Ω] {p n : ℕ} (hp : 0<p) (hn : p≤n)
    (f : Ω→ℝ) (hf : ∀ x, |f x|≤1) (hz : expect f=0) :
    expect (fun x : Fin n→Ω => (∑ j,f (x j))^(2*p)) ≤
      (3*(p:ℝ)*n)^p*expect (fun z => (f z)^2) :=
  (even_moment hp hn f hf hz).trans (mul_le_mul_of_nonneg_right (choose_moment p n)
    (by unfold expect; positivity))

end Erdos142EmpiricalMoment
