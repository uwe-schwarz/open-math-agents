import Mathlib

/-! A prime cyclic orbit uniformly separated from zero in Euclidean torus distance. -/

namespace Erdos142SlopeSeparation
open Finset

/-- The unsigned distance from a residue to zero, before dividing by the modulus. -/
def centered {P : ℕ} (x : ZMod P) : ℕ := min x.val (P-x.val)

private noncomputable def mass (t a : ℕ) : ℝ := (1/2:ℝ)^(a/t)

private theorem mass_range {t : ℕ} (ht : 0<t) (m : ℕ) :
    ∑ a∈range m, mass t a ≤ 2*t := by
  have block (k : ℕ) : ∑ a∈range (k*t), mass t a =
      (t:ℝ)*(∑ a∈range k, (1/2:ℝ)^a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
      have part (i : ℕ) (hi : i∈range t) : mass t (k*t+i)=(1/2:ℝ)^k := by
        simp [mass,Nat.add_comm (k*t) i,Nat.add_mul_div_right,Nat.div_eq_of_lt (mem_range.mp hi),ht]
      simp only [sum_congr rfl part,sum_const,card_range,nsmul_eq_mul,mul_add]
  have geo : ∑ i∈range m, (1/2:ℝ)^i ≤ 2 := by
    have eq := geom_sum_mul (1/2:ℝ) m
    nlinarith [show (0:ℝ)≤(1/2:ℝ)^m by positivity]
  calc
    _ ≤ ∑ a∈range (m*t), mass t a := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_mul_of_pos_right m ht)) (fun _ _ _ => by unfold mass; positivity)
    _ = _ := block m
    _ ≤ (t:ℝ)*2 := mul_le_mul_of_nonneg_left geo (Nat.cast_nonneg _)
    _ = _ := mul_comm ..

private theorem mass_injection {α : Type*} [Fintype α] {t m : ℕ} (ht : 0<t)
    (f : α→ℕ) (hf : Function.Injective f) (h : ∀ x, f x < m) :
    ∑ x, mass t (f x) ≤ 2*t := by
  classical
  calc
    _ = ∑ a∈univ.image f, mass t a := (sum_image hf.injOn).symm
    _ ≤ ∑ a∈range m, mass t a := sum_le_sum_of_subset_of_nonneg
      (by intro a ha; obtain ⟨x,_,rfl⟩ := mem_image.mp ha; exact mem_range.mpr (h x))
      (fun _ _ _ => by unfold mass; positivity)
    _ ≤ _ := mass_range ht m

private theorem mass_center {P t : ℕ} [NeZero P] (ht : 0<t) (f : ZMod P→ZMod P)
    (hf : Function.Injective f) : ∑ x, 2*mass t (centered (f x)) ≤ 8*t := by
  classical
  have h1 := mass_injection ht (fun x => (f x).val) ((ZMod.val_injective P).comp hf)
    (fun x => (f x).val_lt)
  have hinj : Function.Injective (fun x => P-(f x).val) := by
    intro x y h
    change P-(f x).val=P-(f y).val at h
    apply hf
    apply ZMod.val_injective P
    have := (f x).val_lt
    have := (f y).val_lt
    omega
  have h2 := mass_injection (m:=P+1) ht _ hinj (fun x => by omega)
  have each (x) : mass t (centered (f x)) ≤ mass t (f x).val+mass t (P-(f x).val) := by
    have hpos (a) : 0 ≤ mass t a := by unfold mass; positivity
    unfold centered
    rcases le_total (f x).val (P-(f x).val) with h|h
    · rw [min_eq_left h]; linarith [hpos (P-(f x).val)]
    · rw [min_eq_right h]; linarith [hpos (f x).val]
  have hh := sum_le_sum (s:=univ) (fun x _ => each x)
  rw [sum_add_distrib] at hh
  rw [←mul_sum]
  linarith

private theorem small_bins {n t : ℕ} (x : Fin n→ℕ) (hlow : ∑ i,x i/t≤n) :
    1 ≤ ∏ i, 2*mass t (x i) := by
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)≤1) hlow
  calc
    (1:ℝ) = 2^n*(1/2:ℝ)^n := by rw [←mul_pow]; norm_num
    _ ≤ 2^n*(1/2:ℝ)^(∑ i,x i/t) := by gcongr
    _ = _ := by simp [mass,prod_mul_distrib,prod_pow_eq_pow_sum]

/-- Choose one prime modulus and one vector of slopes. The same vector
separates every nonzero step through N. -/
theorem exists_separated {n b N : ℕ} (hn : 0<n) (hb : 2≤b) (hN : N≤b^n) :
    ∃ P : ℕ, P.Prime ∧ N<P ∧ ∃ u : Fin n→ZMod P, ∀ h : ℕ, 0<h → h≤N →
      (n:ℝ)/(4096*(b:ℝ)^2) ≤ (∑ i, (centered ((h:ZMod P)*u i):ℝ)^2)/(P:ℝ)^2 := by
  classical
  obtain ⟨P,hP,hprime⟩ := Nat.exists_infinite_primes (max (32*b) (N+1))
  have hNP : N<P := by omega
  have hbig : 32*b≤P := by omega
  let _ : Fact P.Prime := ⟨hprime⟩
  let t := P/(16*b)
  have hden : 0<16*b := by omega
  have ht : 0<t := Nat.div_pos (by omega) hden
  have htP : t*(16*b)≤P := Nat.div_mul_le_self ..
  have hPt : P≤64*b*t := by
    have h := Nat.mod_lt P hden
    have e := Nat.div_add_mod P (16*b)
    change 16*b*t+P%(16*b)=P at e
    have hmul := Nat.mul_le_mul_left (16*b) ht
    nlinarith
  let score (u : Fin n→ZMod P) := ∑ h∈range N, ∏ i, 2*mass t (centered (((h+1:ℕ):ZMod P)*u i))
  have total : ∑ u,score u ≤ (N:ℝ)*(8*t)^n := by
    unfold score
    rw [sum_comm]
    calc
      _ ≤ ∑ _h∈range N, (8*(t:ℝ))^n := by
        apply sum_le_sum
        intro h hh
        have hnz : ((h+1:ℕ):ZMod P)≠0 := by
          intro he
          have hlt : h+1<P := by have := mem_range.mp hh; omega
          exact hlt.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp he))
        have inj : Function.Injective (fun z : ZMod P => ((h+1:ℕ):ZMod P)*z) :=
          fun _ _ he => mul_left_cancel₀ hnz he
        rw [←Fintype.prod_sum (fun (_ : Fin n) (z : ZMod P) => 2*mass t (centered (((h+1:ℕ):ZMod P)*z)))]
        calc
          _ ≤ ∏ _i : Fin n, 8*(t:ℝ) := prod_le_prod₀
            (fun i _ => sum_nonneg (fun x _ => by unfold mass; positivity))
            (fun _ _ => mass_center ht _ inj)
          _ = _ := by simp
      _ = _ := by simp
  have strict : (N:ℝ)*(8*t)^n < (P:ℝ)^n := by
    have hbase : b*(8*t)<P := by nlinarith
    calc
      _ ≤ ((b:ℝ)^n)*(8*t)^n := by gcongr; exact_mod_cast hN
      _ = ((b:ℝ)*(8*t))^n := (mul_pow ..).symm
      _ < _ := pow_lt_pow_left₀ (by exact_mod_cast hbase) (by positivity) hn.ne'
  have hex : ∃ u, score u<1 := by
    by_contra! hh
    have h := sum_le_sum (s:=(univ : Finset (Fin n→ZMod P))) (fun u _ => hh u)
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,
      mul_one,Nat.cast_pow] at h
    linarith
  obtain ⟨u,hu⟩ := hex
  refine ⟨P,hprime,hNP,u,?_⟩
  intro h hh hmax
  let x (i : Fin n) := centered ((h:ZMod P)*u i)
  have hscore : (∏ i,2*mass t (x i))<1 := by
    have hidx : h-1∈range N := mem_range.mpr (by omega)
    have sub := single_le_sum (s:=range N) (f:=fun h => ∏ i,2*mass t (centered (((h+1:ℕ):ZMod P)*u i)))
      (fun j _ => prod_nonneg (fun i _ => by unfold mass; positivity)) hidx
    simpa only [x,show h-1+1=h by omega] using sub.trans_lt hu
  have hbins : n≤∑ i,x i/t := by
    by_contra! hlt
    exact hscore.not_ge (small_bins x hlt.le)
  have hdist : n*t≤∑ i,x i := calc
    _ ≤ (∑ i,x i/t)*t := Nat.mul_le_mul_right _ hbins
    _ = _ := sum_mul ..
    _ ≤ _ := sum_le_sum fun i _ => Nat.div_mul_le_self ..
  have hlin : (n:ℝ)*P ≤ 64*(b:ℝ)*(∑ i,(x i:ℝ)) := by
    have h : n*P≤64*b*(∑ i,x i) := calc
      _ ≤ n*(64*b*t) := Nat.mul_le_mul_left _ hPt
      _ = 64*b*(n*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdist
    exact_mod_cast h
  have hs := mul_self_le_mul_self (by positivity : (0:ℝ)≤n*P) hlin
  have hcs : (∑ i,(x i:ℝ))^2 ≤ n*∑ i,(x i:ℝ)^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => (x i:ℝ))
  have hp' : (0:ℝ)<P := by exact_mod_cast hprime.pos
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb' : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ hn'
  change (n:ℝ)*(n*P^2) ≤ n*((∑ i,(x i:ℝ)^2)*(4096*b^2))
  nlinarith only [hs,mul_le_mul_of_nonneg_left hcs (by positivity : 0≤4096*(b:ℝ)^2)]

end Erdos142SlopeSeparation
