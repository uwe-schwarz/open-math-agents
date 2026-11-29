import Erdos142CoprimeBoxes
import Erdos142RectifiedOrbit

/-! Counts for a Chinese-remainder packing whose first digit layer has density 5/9. -/

namespace Erdos142MaskedPacking

open Finset Erdos142CoprimeBoxes Erdos142RectifiedOrbit Erdos142FlexibleRadix Erdos142General

/-- Select a common tag and translate of a prescribed set of energy levels. -/
theorem select_levels {α : Type*} [DecidableEq α] (X : Finset α) (S : Finset ℕ)
    (K n : ℕ) (hK : 0<K) (hS : S⊆range K) (tag energy : α → ℕ)
    (htag : ∀ x∈X, tag x≤n) (he : ∀ x∈X, energy x<K) :
    ∃ H t : ℕ, ∃ Y : Finset α, Y⊆X ∧
      (∀ y∈Y, tag y=H ∧ ∃ r∈S, energy y+K=t+r) ∧
      X.card*S.card ≤ (n+1)*(2*K)*Y.card := by
  classical
  let keys := range (n+1) ×ˢ range (2*K)
  let V := X ×ˢ S
  let key (z : α × ℕ) := (tag z.1,energy z.1+K-z.2)
  let part (u : ℕ × ℕ) := V.filter (fun z => key z=u)
  have well (z) (hz : z∈V) : key z∈keys := by
    obtain ⟨hx,hr⟩ := mem_product.mp hz
    have ht := htag _ hx
    have hv := he _ hx
    have hs := mem_range.mp (hS hr)
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [key]; omega),mem_range.mpr (by dsimp [key]; omega)⟩
  obtain ⟨u,_,hu⟩ := keys.exists_max_image (fun u => (part u).card)
    (by exact nonempty_range_add_one.product (nonempty_range_iff.mpr (by omega)))
  let Y := (part u).image Prod.fst
  have data {z} (hz : z∈part u) :
      z.1∈X ∧ z.2∈S ∧ tag z.1=u.1 ∧ energy z.1+K=u.2+z.2 := by
    obtain ⟨hm,hw⟩ := mem_filter.mp hz
    obtain ⟨hx,hr⟩ := mem_product.mp hm
    have hh := congrArg Prod.fst hw
    have ht := congrArg Prod.snd hw
    have hv := mem_range.mp (hS hr)
    dsimp [key] at hh ht
    exact ⟨hx,hr,hh,by omega⟩
  have inj : (part u : Set (α × ℕ)).InjOn Prod.fst := by
    intro v hv w hw heq
    have h₁ := (data hv).2.2.2
    have h₂ := (data hw).2.2.2
    rw [heq] at h₁
    exact Prod.ext heq (by omega)
  refine ⟨u.1,u.2,Y,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (data hz).1
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨_,hr,ht,hw⟩ := data hz
    exact ⟨ht,z.2,hr,hw⟩
  · have hcard : Y.card=(part u).card := card_image_of_injOn inj
    calc
      _ = V.card := by simp [V]
      _ = ∑ j ∈ keys,(part j).card := card_eq_sum_card_fiberwise well
      _ ≤ ∑ _ ∈ keys,(part u).card := sum_le_sum hu
      _ = _ := by simp [keys,hcard]

noncomputable def alphabet (p : ℕ) : Finset (Fin p) := by
  classical
  exact univ.filter (fun j => Erdos142FourMask.Mem (readout p j.val))

theorem alphabet_lower (q : ℕ) : 5*q+1 ≤ (alphabet (9*q+1)).card := by
  classical
  let p := 9*q+1
  have hp : 0<p := by dsimp [p]; omega
  let f (j : Fin (5*q+1)) : Fin p :=
    if j.val≤3*q then ⟨j.val,by dsimp [p]; omega⟩ else ⟨j.val+2*q,by dsimp [p]; omega⟩
  have inside (j : Fin (5*q+1)) : f j∈alphabet p := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold readout
    rw [Nat.mod_eq_of_lt (f j).isLt]
    by_cases hj : j.val ≤ 3*q
    · left
      simp only [f,hj,ite_true]
      refine ⟨by positivity,?_⟩
      rw [div_lt_div_iff₀ (by exact_mod_cast hp) (by norm_num)]
      exact_mod_cast (show j.val*3<1*p by dsimp [p]; omega)
    · right
      simp only [f,hj,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      constructor
      · rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp)]
        exact_mod_cast (show 5*p≤(j.val+2*q)*9 by dsimp [p]; omega)
      · rw [div_lt_div_iff₀ (by exact_mod_cast hp) (by norm_num)]
        exact_mod_cast (show (j.val+2*q)*9<7*p by dsimp [p]; omega)
  have inj : Function.Injective f := by
    intro i j he
    have h := congrArg Fin.val he
    apply Fin.ext
    by_cases hi : i.val≤3*q <;> by_cases hj : j.val≤3*q <;>
      simp only [f,hi,hj,ite_true,ite_false] at h <;> omega
  simpa using card_le_card_of_injOn f (s:=univ) (fun j _ => inside j) inj.injOn

theorem masked_finite_moduli_sharp {k n b N : ℕ} (hk : 4≤k) (hfit : N≤b^n)
    (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (shape : ∀ i, ∃ q : ℕ, p i=9*q+1) (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Finset ℕ)
    (hsub : S⊆range (16*n*b^2+1)) (hS : Admits k 2 0 S) :
    (N:ℝ)*S.card ≤ 2*((if 5≤k then 0 else n)+1:ℕ)*(16*n*b^2+1:ℕ)*(9/5:ℝ)^n*r k N := by
  classical
  let P := ∏ i,p i
  have hP : 0<P := prod_pos (fun i _ => hp i)
  have hNP : N≤P := by
    apply hfit.trans
    simpa [P] using Finset.prod_le_prod (s:=univ) (f:=fun _ : Fin n => b) (g:=p)
      (fun i _ => (bounds i).1)
  let X := Fintype.piFinset (fun i => alphabet (p i))
  let K := 16*n*b^2+1
  let tags (w : (i:Fin n) → Fin (p i)) := ∑ i, flag (p i) (w i).val
  let energy (w : (i:Fin n) → Fin (p i)) := ∑ i, (digit (p i) (w i).val)^2
  have taglim (w) (_ : w∈X) : tags w≤n := by
    calc
      _ ≤ ∑ _ : Fin n, 1 := sum_le_sum (fun i _ => by unfold flag; split <;> omega)
      _ = _ := by simp
  have enlim (w) (_ : w∈X) : energy w < K := by
    have hd (i) : digit (p i) (w i).val ≤ 4*b := by
      have hv := Nat.mod_lt (w i).val (hp i)
      have hu := (bounds i).2
      unfold digit
      omega
    have le := sum_le_sum (s:=univ) (fun i _ => Nat.pow_le_pow_left (hd i) 2)
    calc
      _ ≤ ∑ _ : Fin n, (4*b)^2 := le
      _ = 16*n*b^2 := by simp; ring
      _ < K := Nat.lt_succ_self _
  obtain ⟨H,t,Y,hY,hy,hcount⟩ := select_levels X S K (if 5≤k then 0 else n) (by dsimp [K]; omega)
    hsub (fun w => if 5≤k then 0 else tags w) energy
    (fun w hw => by split <;> simp_all) enlim
  obtain ⟨shift,_,A,ha,hwords,hnum⟩ := exists_common_shift p hp hcop Y N
  have free : APFree k A := by
    intro a d hprog
    let a' := a+shift
    have word (j) (hj : j<k) : natResidues p hp (a'+j*d)∈Y := by
      simpa only [a',Nat.add_right_comm] using hwords _ (hprog j hj)
    have vals (j) (hj : j<k) := hy _ (word j hj)
    have reflag (x : ℕ) (i) : flag (p i) ((natResidues p hp x i).val)=flag (p i) x := by
      simp [natResidues,flag]
    have redigit (x : ℕ) (i) : digit (p i) ((natResidues p hp x i).val)=digit (p i) x := by
      simp [natResidues,digit,flag]
    have levels (j) (hj : j<k) : ∃ v∈S, (∑ i,(digit (p i) (a'+j*d))^2)+K=t+v := by
      simpa only [energy,redigit] using (vals j hj).2
    let v (j : ℕ) := if h : j<k then (levels j h).choose else 0
    have ok (j) (hj : j<k) : v j∈S ∧ (∑ i,(digit (p i) (a'+j*d))^2)+K=t+v j := by
      simpa only [v,hj,dite_true] using (levels j hj).choose_spec
    have eqres := residue_collapse_of_tag_or_length hk p hp a' d t K H v hS (fun j hj => (ok j hj).1)
      (fun j hj i => by
        have hz := (Fintype.mem_piFinset.mp (hY (word j hj))) i
        have hm : Erdos142FourMask.Mem (readout (p i) (natResidues p hp (a'+j*d) i).val) :=
          (mem_filter.mp hz).2
        simpa only [readout,natResidues,Nat.mod_mod] using hm)
      (by
        by_cases long : 5≤k
        · exact Or.inr long
        · exact Or.inl (fun j hj => by simpa only [long,ite_false,tags,reflag] using (vals j hj).1))
      (fun j hj => (ok j hj).2)
    have low : 2*d<P := by
      have hh := mem_range.mp (ha (hprog 2 (by omega)))
      omega
    let w : Fin P := ⟨2*d,low⟩
    let z : Fin P := ⟨0,hP⟩
    have same : residueEquiv p hp hcop w =
        residueEquiv p hp hcop z := by
      ext i
      have he : a'+2*d ≡ a'+0 [MOD p i] := by simpa only [Nat.ModEq,Nat.add_zero] using eqres i
      exact Nat.ModEq.add_left_cancel' a' he
    have hz := congrArg Fin.val ((residueEquiv p hp hcop).injective same)
    change 2*d=0 at hz
    omega
  have hcard : (P:ℝ) ≤ (9/5:ℝ)^n*X.card := by
    have each (i) : (p i:ℝ) ≤ (9/5:ℝ)*(alphabet (p i)).card := by
      obtain ⟨q,hq⟩ := shape i
      rw [hq]
      have hh : (5*q+1:ℕ) ≤ (alphabet (9*q+1)).card := alphabet_lower q
      push_cast
      linarith [show (5:ℝ)*q+1 ≤ (alphabet (9*q+1)).card by exact_mod_cast hh]
    simpa [P,X,prod_mul_distrib,div_pow] using
      prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (p i)) (fun i _ => each i)
  have hA : A.card≤r k N := le_r ha free
  have size : (N:ℝ)*Y.card ≤ P*A.card := by exact_mod_cast hnum
  have count : (X.card:ℝ)*S.card≤((if 5≤k then 0 else n)+1:ℕ)*(2*K:ℕ)*Y.card := by exact_mod_cast hcount
  have final : (P:ℝ)*((N:ℝ)*S.card) ≤ (P:ℝ)*(2*((if 5≤k then 0 else n)+1:ℕ)*K*(9/5:ℝ)^n*(r k N)) := calc
    _ ≤ ((9/5:ℝ)^n*X.card)*(N*S.card) := by gcongr
    _ = (9/5:ℝ)^n*N*(X.card*S.card) := by ring
    _ ≤ (9/5:ℝ)^n*N*(((if 5≤k then 0 else n)+1:ℕ)*(2*K:ℕ)*Y.card) := by gcongr
    _ = (2*((if 5≤k then 0 else n)+1:ℕ)*K*(9/5:ℝ)^n)*(N*Y.card) := by push_cast; ring
    _ ≤ (2*((if 5≤k then 0 else n)+1:ℕ)*K*(9/5:ℝ)^n)*(P*A.card) := by gcongr
    _ ≤ (P:ℝ)*(2*((if 5≤k then 0 else n)+1:ℕ)*K*(9/5:ℝ)^n*(r k N)) := by
      have ha' : (A.card:ℝ)≤r k N := by exact_mod_cast hA
      calc
        _ ≤ (2*((if 5≤k then 0 else n)+1:ℕ)*K*(9/5:ℝ)^n)*(P*(r k N:ℝ)) := by gcongr
        _ = _ := by ring
  exact le_of_mul_le_mul_left final (by exact_mod_cast hP : 0<(P:ℝ))

theorem masked_finite_moduli {k n b N : ℕ} (hk : 4≤k) (hfit : N≤b^n)
    (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (shape : ∀ i, ∃ q : ℕ, p i=9*q+1) (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Finset ℕ)
    (hsub : S⊆range (16*n*b^2+1)) (hS : Admits k 2 0 S) :
    (N:ℝ)*S.card ≤ 2*(n+1:ℕ)*(16*n*b^2+1:ℕ)*(9/5:ℝ)^n*r k N := by
  have he := masked_finite_moduli_sharp hk hfit p hp bounds shape hcop S hsub hS
  by_cases hl : 5≤k
  · simp only [hl,ite_true,zero_add,Nat.cast_one,mul_one] at he
    apply he.trans
    have h1 : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    calc
      _ = 2*(1:ℝ)*(16*n*b^2+1:ℕ)*(9/5:ℝ)^n*r k N := by ring
      _ ≤ _ := by gcongr
  · simpa only [hl,ite_false] using he

/-- At all large digit widths the prime number theorem supplies enough
distinct moduli in the residue class one modulo nine. -/
theorem eventually_masked {k : ℕ} (hk : 4≤k) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (16*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(n+1:ℕ)*(16*n*b^2+1:ℕ)*(9/5:ℝ)^n*r k N := by
  filter_upwards [eventually_prime_moduli 9 (by decide)] with b hprime n N hn hfit S hsub hS
  obtain ⟨p,hp,hcop⟩ := hprime n hn
  exact masked_finite_moduli hk hfit p (fun i => Nat.zero_lt_of_lt (hp i).1)
    (fun i => ⟨(hp i).1.le,(hp i).2.1⟩) (fun i => (hp i).2.2.2) hcop S hsub hS

/-- The original two-band outer density costs no tag when k≥5. -/
theorem eventually_masked_five {k : ℕ} (hk : 5≤k) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (16*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(16*n*b^2+1:ℕ)*(9/5:ℝ)^n*r k N := by
  filter_upwards [eventually_prime_moduli 9 (by decide)] with b hprime n N hn hfit S hsub hS
  obtain ⟨p,hp,hcop⟩ := hprime n hn
  simpa only [hk,ite_true,zero_add,Nat.cast_one,mul_one] using
    masked_finite_moduli_sharp (by omega : 4≤k) hfit p (fun i => Nat.zero_lt_of_lt (hp i).1)
      (fun i => ⟨(hp i).1.le,(hp i).2.1⟩) (fun i => (hp i).2.2.2) hcop S hsub hS

end Erdos142MaskedPacking
