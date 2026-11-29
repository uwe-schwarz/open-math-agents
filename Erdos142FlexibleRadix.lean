import Erdos142InnerPolynomial

/-! Polynomial digit relations with a variable number of alternating modes. -/

namespace Erdos142FlexibleRadix

open Finset Polynomial Erdos142PolynomialShell Erdos142PolynomialRecurrence
  Erdos142InnerPolynomial Erdos142PolynomialRadix Erdos142StackCounting

/-- The number s of alternating coefficients may be zero. -/
def Fits (k D s : ℕ) (z : ℕ → ℝ) : Prop :=
  ∃ p q : ℝ[X], p.natDegree ≤ D ∧ q.degree < (s : WithBot ℕ) ∧
    ∀ j < k, z j = p.eval (j:ℝ) + (-1:ℝ)^j * q.eval (j:ℝ)

def Flat (k s : ℕ) (z : ℕ → ℕ) : Prop :=
  if s = 0 then ∀ j < k, z j = z 0 else ∀ j, j+2 < k → z (j+2) = z j

def Admits (k D s : ℕ) (A : Finset ℕ) : Prop :=
  ∀ z : ℕ → ℕ, Fits k D s (fun j => (z j : ℝ)) → (∀ j < k, z j∈A) → Flat k s z

theorem admits_singleton (k D s : ℕ) : Admits k D s {0} := by
  intro z _ hz
  have zero (j) (hj : j<k) : z j=0 := mem_singleton.mp (hz j hj)
  unfold Flat
  split
  · intro j hj
    rw [zero j hj,zero 0 (by omega)]
  · intro j hj
    rw [zero (j+2) hj,zero j (by omega)]

theorem admits_crop {k D s : ℕ} {A T : Finset ℕ} (t : ℕ) (hA : Admits k D s A)
    (hT : ∀ z∈T, z+t∈A) : Admits k D s T := by
  rintro z ⟨p,q,hp,hq,hw⟩ hz
  have fits : Fits k D s (fun j => ((z j+t : ℕ) : ℝ)) := by
    refine ⟨p+C (t:ℝ),q,(natDegree_add_le _ _).trans (max_le hp (by simp)),hq,?_⟩
    intro j hj
    push_cast
    dsimp only at hw
    rw [hw j hj,eval_add,eval_C]
    ring
  have h := hA (fun j => z j+t) fits (fun j hj => hT _ (hz j hj))
  unfold Flat at *
  split at h <;> rename_i e
  · simp only [e,ite_true]
    intro j hj
    exact Nat.add_right_cancel (h j hj)
  · simp only [e,ite_false]
    intro j hj
    exact Nat.add_right_cancel (h j hj)

noncomputable def coeffs (D s : ℕ) : Fin (D+1+s+1) → ℤ :=
  fun j => (((X-1 : ℤ[X])^(D+1))*(X+1)^s).coeff j.val

noncomputable def radix (D s : ℕ) : ℕ := max 2 <| max
  (∑ j, (coeffs D s j).toNat) (∑ j, (-(coeffs D s j)).toNat)

theorem one_lt_radix (D s : ℕ) : 1 < radix D s :=
  lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)

theorem kernel_coeff (D s : ℕ) (j : Fin (D+1+s+1)) :
    (kernel (D+1) s).coeff j.val = (coeffs D s j : ℝ) := by
  have h : kernel (D+1) s =
      (((X-1 : ℤ[X])^(D+1)*(X+1)^s).map (Int.castRingHom ℝ)) := by simp [kernel]
  rw [h,coeff_map]
  rfl

theorem lift_digits {k D a s n b : ℕ} (ha : a ≤ s) (hb : 0 < b)
    (x : ℕ → Fin n → ℕ) (z : ℕ → ℕ) (hz : Fits k D a (fun j => (z j:ℝ)))
    (hx : ∀ j < k, x j∈Behrend.box n b)
    (hw : ∀ j < k, Behrend.map (radix D s*b) (x j)=z j) :
    ∃ P Q : Fin n → ℝ[X], (∀ i, (P i).natDegree ≤ D) ∧
      (∀ i, (Q i).degree < (s:WithBot ℕ)) ∧
      ∀ j<k, ∀ i, (x j i : ℝ)=trajectory P Q j i := by
  obtain ⟨p,q,hp,hq,hz⟩ := hz
  have hrec := (represents_iff_recurrence (D+1) s k (fun j => (z j:ℝ))).mp
    ⟨p,q,(degree_lt_succ_iff p D).mpr hp,hq.trans_le (by exact_mod_cast ha),hz⟩
  have each (i : Fin n) : Fits k D s (fun j => (x j i:ℝ)) := by
    have digitrec (j) (hj : j+(D+1+s)<k) :
        ∑ u : Fin (D+1+s+1), (kernel (D+1) s).coeff u.val*(x (j+u.val) i:ℝ)=0 := by
      have local_eq (u : Fin (D+1+s+1)) := hw (j+u.val) (by have := u.isLt; omega)
      have scalar := hrec j hj
      simp only [kernel_coeff, ← local_eq] at scalar
      have hint : ∑ u : Fin (D+1+s+1), coeffs D s u *
          (Behrend.map (radix D s*b) (x (j+u.val)):ℤ)=0 := by exact_mod_cast scalar
      have lifted := Erdos142StencilRadix.reflect_signed hb
        (Nat.zero_lt_of_lt (one_lt_radix D s)) (coeffs D s)
        (fun u => x (j+u.val)) (fun u => hx _ (by have := u.isLt; omega))
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) hint i
      simp only [kernel_coeff]
      exact_mod_cast lifted
    obtain ⟨u,v,hu,hv,hfit⟩ :=
      (represents_iff_recurrence (D+1) s k (fun j => (x j i:ℝ))).mpr digitrec
    exact ⟨u,v,(degree_lt_succ_iff u D).mp hu,hv,hfit⟩
  choose P Q hp hq hh using each
  exact ⟨P,Q,hp,hq,fun j hj i => hh i j hj⟩

/-- The alternating degree of the energy depends on whether any alternating
component was present in the coordinate polynomials. -/
def nextAlt (D s : ℕ) : ℕ := if s = 0 then 0 else D+s

theorem energy_fit {n k D s : ℕ} (hs : s ≤ D+1) (P Q : Fin n → ℝ[X])
    (hp : ∀ i, (P i).natDegree ≤ D) (hq : ∀ i, (Q i).degree < (s:WithBot ℕ))
    (v : ℕ → ℕ) (c : ℝ)
    (hw : ∀ j < k, (v j:ℝ)=(∑ i, (trajectory P Q j i)^2)+c) :
    Fits k (2*D) (nextAlt D s) (fun j => (v j:ℝ)) := by
  let U := (∑ i, ((P i)^2+(Q i)^2))+C c
  let V := ∑ i, C (2:ℝ)*(P i*Q i)
  have hqD (i) : (Q i).natDegree ≤ D :=
    (degree_lt_succ_iff _ _).mp ((hq i).trans_le (by exact_mod_cast hs))
  have hU : U.natDegree ≤ 2*D := by
    apply (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hqD i))
  have hV : V.degree < (nextAlt D s : WithBot ℕ) := by
    cases s with
    | zero =>
      have zero (i) : Q i = 0 := by simpa using hq i
      simp [V,zero,nextAlt]
    | succ t =>
      have hd : V.natDegree ≤ D+t := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_C_mul_le 2 _).trans <| natDegree_mul_le.trans
          (Nat.add_le_add (hp i) ((degree_lt_succ_iff _ _).mp (hq i)))
      simpa [nextAlt,Nat.add_assoc] using (degree_lt_succ_iff V (D+t)).mpr hd
  refine ⟨U,V,hU,hV,?_⟩
  intro j hj
  have hsign : ((-1:ℝ)^j)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have sq (i) : (trajectory P Q j i)^2 =
      (P i).eval (j:ℝ)^2 + (Q i).eval (j:ℝ)^2 +
      (-1:ℝ)^j*(2*((P i).eval (j:ℝ)*(Q i).eval (j:ℝ))) := by
    unfold trajectory
    linear_combination ((Q i).eval (j:ℝ))^2 * hsign
  simp only [hw j hj,sq,U,V,eval_add,eval_finsetSum,eval_C,eval_pow,eval_mul,
    sum_add_distrib,← mul_sum]
  ring

theorem ordinary_sphere {n D k : ℕ} (hk : 2*D < k) (P : Fin n → ℝ[X])
    (hp : ∀ i, (P i).natDegree ≤ D) (R : ℝ)
    (h : ∀ j < k, ∑ i, (P i).eval (j:ℝ)^2 = R) :
    ∀ i, P i = C ((P i).coeff 0) := by
  let f := (∑ i, (P i)^2) - C R
  have hf : f.natDegree ≤ 2*D := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
  have hf0 : f=0 := zero_of_initial ((degree_lt_succ_iff f (2*D)).mpr hf)
    (fun j hj => by simpa only [f,eval_sub,eval_finsetSum,eval_C,eval_pow] using sub_eq_zero.mpr (h j (by omega)))
  have all (j : ℕ) : ∑ i, (P i).eval (j:ℝ)^2 = R := by
    have he := congrArg (eval (j:ℝ)) hf0
    simpa only [f,eval_sub,eval_finsetSum,eval_C,eval_pow,eval_zero,sub_eq_zero] using he
  intro i
  apply constant_of_bounded_sq (R:=R)
  intro j
  rw [← all j]
  exact single_le_sum (fun (l : Fin n) _ => sq_nonneg ((P l).eval (j:ℝ))) (mem_univ i)

theorem constant_even {k D : ℕ} (hk : 2*D<k) (z : ℕ → ℕ)
    (fits : Fits k D 0 (fun j => (z j:ℝ))) (per : ∀ j, j+2<k → z (j+2)=z j) :
    ∀ j<k, z j=z 0 := by
  obtain ⟨p,q,hp,hq,hz⟩ := fits
  have hq0 : q=0 := by simpa using hq
  simp only [hq0,eval_zero,mul_zero,add_zero] at hz
  have even_values (l : ℕ) (hl : 2*l<k) : z (2*l)=z 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ,per (2*l) hl,ih (by omega)]
  let f := p-C (z 0:ℝ)
  have hd : f.natDegree ≤ D := (natDegree_sub_le _ _).trans (max_le hp (by simp))
  have hf : f=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f:=fun l : Fin (D+1) => ((2*l.val:ℕ):ℝ))
    · intro i j he
      change ((2*i.val:ℕ):ℝ)=((2*j.val:ℕ):ℝ) at he
      have he' : 2*i.val=2*j.val := by exact_mod_cast he
      exact Fin.ext (by omega)
    · intro i
      have hi : 2*i.val < k := by have := i.isLt; omega
      simpa only [f,eval_sub,eval_C,← hz _ hi,sub_eq_zero] using
        (show (z (2*i.val):ℝ)-(z 0:ℝ)=0 by rw [even_values _ hi]; simp)
    · simp
      omega
  have hpoly : p=C (z 0:ℝ) := sub_eq_zero.mp hf
  intro j hj
  have he := hz j hj
  rw [hpoly,eval_C] at he
  exact_mod_cast he

/-- A plain layer needs 2D+1 samples. With s positive alternating coefficients,
3D+s+1 samples suffice. -/
def samples (D s : ℕ) : ℕ := if s=0 then 2*D+1 else 3*D+s+1

theorem packing_step {k D a s : ℕ} (ha : a ≤ s) (hs : s ≤ D)
    (hk : samples D s ≤ k) :
    Step (Admits k D a) (Admits k (2*D) (nextAlt D s)) (radix D s) := by
  classical
  apply counting_step (Nat.zero_lt_of_lt (one_lt_radix D s)) (admits_singleton _ _ _)
    (fun _ _ t hA hT => admits_crop t hA hT)
  intro n b t K S A hb hS data z hz hmem
  have witness (j : ℕ) : ∃ (x : Fin n → ℕ) (v : ℕ), j<k →
      x∈Behrend.box n b ∧ v∈S ∧ Behrend.map (radix D s*b) x=z j ∧
        (∑ i, (x i)^2)+K=t+v := by
    by_cases hj : j<k
    · obtain ⟨x,hx,v,hv,he,hw⟩ := data _ (hmem j hj)
      exact ⟨x,v,fun _ => ⟨hx,hv,he,hw⟩⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose x v hw using witness
  obtain ⟨P,Q,hP,hQ,hx⟩ := lift_digits ha hb x z hz (fun j hj => (hw j hj).1)
    (fun j hj => (hw j hj).2.2.1)
  let E (j : ℕ) : ℝ := ∑ i, (trajectory P Q j i)^2
  have shift (j : ℕ) (hj : j<k) : (v j:ℝ)=E j + ((K:ℝ)-t) := by
    have hv : (∑ i, (x j i:ℝ)^2)+(K:ℝ)=t+v j := by exact_mod_cast (hw j hj).2.2.2
    simp only [hx j hj] at hv
    dsimp [E]
    linarith
  have flat := hS v (energy_fit (by omega) P Q hP hQ v _ shift) (fun j hj => (hw j hj).2.1)
  have long : 2*D<k := by unfold samples at hk; split at hk <;> omega
  have pos : 0<k := by omega
  by_cases h0 : s=0
  · subst s
    have ha0 : a=0 := by omega
    subst a
    simp only [Flat,nextAlt,ite_true] at flat ⊢
    have hq0 (i) : Q i=0 := by simpa using hQ i
    have same := ordinary_sphere long P hP (E 0) (fun j hj => by
      have h := shift j hj
      rw [flat j hj] at h
      have he : E j = E 0 := by linarith [shift 0 pos]
      simpa only [E,trajectory,hq0,eval_zero,mul_zero,add_zero] using he)
    intro j hj
    have eqx : x j=x 0 := by
      funext i
      have he : (x j i:ℝ)=x 0 i := by
        rw [hx _ hj,hx _ pos]
        simp only [trajectory,hq0,eval_zero,mul_zero,add_zero]
        conv_lhs => rw [same i]
        conv_rhs => rw [same i]
        simp
      exact_mod_cast he
    rw [← (hw _ hj).2.2.1,← (hw _ pos).2.2.1,eqx]
  · have ed : nextAlt D s ≠ 0 := by simp [nextAlt,h0]
    simp only [Flat,ed,ite_false] at flat
    obtain ⟨R,T,hE⟩ := alternating_values E (fun j hj => by
      have h₁ := shift (j+2) hj
      rw [flat j hj] at h₁
      linarith [shift j (by omega)])
    have hd (i) : (Q i).natDegree ≤ s-1 := by
      have he : s=s-1+1 := by omega
      exact (degree_lt_succ_iff _ _).mp (he ▸ hQ i)
    have same := polynomial_shell_alternating P Q (by omega) hs hP hd
      (by simpa only [samples,h0,ite_false] using hk) hE
    have per (j : ℕ) (hj : j+2<k) : z (j+2)=z j := by
      have hj' : j<k := by omega
      have eqx : x (j+2)=x j := by
        funext i
        have he : (x (j+2) i:ℝ)=x j i := by
          rw [hx _ hj,hx _ hj']
          obtain ⟨h₁,h₂⟩ := same i
          unfold trajectory
          conv_lhs => rw [h₁,h₂]
          conv_rhs => rw [h₁,h₂]
          simp [pow_add]
        exact_mod_cast he
      rw [← (hw _ hj).2.2.1,← (hw _ hj').2.2.1,eqx]
    by_cases ha0 : a=0
    · subst a
      exact constant_even long z hz per
    · simpa only [Flat,ha0,ite_false] using per

end Erdos142FlexibleRadix
