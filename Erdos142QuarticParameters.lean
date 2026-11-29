import Erdos142QuarticAlphabet
import Erdos142RealLayers
import Mathlib.NumberTheory.Bertrand

/-! Sizes of short digit spheres and the corresponding prime-field graph. -/

noncomputable section
namespace Erdos142QuarticParameters
open Filter Finset Real Erdos142FlexibleRadix

/-- A sphere construction of fixed dimension fills a short interval in a
prime field while meeting any prescribed exponent below one half after packing. -/
theorem general {Good : Finset ℕ → Prop} (H M J B τ : ℕ) (hJ : 0<J) (hB : 0<B)
    (finite : ∀ n b : ℕ, 0<b → ∃ U : Finset ℕ, U⊆range ((B*b)^n) ∧
      Good U ∧ b^n ≤ (n*(b-1)^2+1)*U.card)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s<1/2) :
    ∃ P : ℕ, P.Prime ∧ τ<P ∧ ∃ U : Finset ℕ, U⊆range (P/J) ∧
      Good U ∧ ((H*((M*P)^2):ℕ):ℝ)^s ≤ U.card := by
  have hden : 0<1-2*s := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2/(1-2*s))
  have hg : 0<(n:ℝ)-(2*(n:ℝ)*s+2) := by
    have h := (div_lt_iff₀ hden).mp hn
    linarith
  have hn0 : n≠0 := by rintro rfl; norm_num at hg
  let K : ℕ := H*(M*(2*J*B^n))^2
  have growth : Tendsto (fun b : ℕ => (b:ℝ)^((n:ℝ)-(2*(n:ℝ)*s+2))) atTop atTop :=
    (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb,cost⟩ := ((eventually_ge_atTop ((τ+1):ℕ)).and
    (growth.eventually_ge_atTop (((n:ℝ)+1)*(K:ℝ)^s))).exists
  have hb0 : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hl : τ+1≤(B*b)^n := hb.trans ((show b≤B*b from Nat.le_mul_of_pos_left _ hB).trans (Nat.le_self_pow hn0 _))
  have bn : 0 < b := by omega
  obtain ⟨P,hP,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (J*(B*b)^n) (by positivity)
  obtain ⟨U,sub,ok,count⟩ := finite n b (by omega)
  have low : (B*b)^n ≤ J*(B*b)^n := Nat.le_mul_of_pos_left _ hJ
  refine ⟨P,hP,by omega,U,sub.trans (range_mono ((Nat.le_div_iff_mul_le hJ).mpr (by
    simpa only [mul_comm] using lo.le))),ok,?_⟩
  have size₀ : H*(M*P)^2 ≤ K*b^(2*n) := calc
    _ ≤ H*(M*(2*(J*(B*b)^n)))^2 := by gcongr
    _ = _ := by rw [mul_pow,show 2*n=n*2 by omega,pow_mul]; dsimp [K]; ring
  have size : ((H*((M*P)^2):ℕ):ℝ)^s ≤ (K:ℝ)^s*(b:ℝ)^(2*(n:ℝ)*s) := calc
    _ ≤ ((K:ℝ)*(b:ℝ)^(2*n))^s := rpow_le_rpow (by positivity) (by exact_mod_cast size₀) hs
    _ = _ := by
      rw [mul_rpow (by positivity) (pow_nonneg hb0.le _), ← rpow_natCast_mul hb0.le]
      push_cast
      ring
  have mult : ((n:ℝ)+1)*(b:ℝ)^2 * (((H*((M*P)^2):ℕ):ℝ)^s) ≤ (b:ℝ)^n := calc
    _ ≤ ((n:ℝ)+1)*(b:ℝ)^2 * ((K:ℝ)^s*(b:ℝ)^(2*(n:ℝ)*s)) := by gcongr
    _ = (((n:ℝ)+1)*(K:ℝ)^s)*(b:ℝ)^(2*(n:ℝ)*s+2) := by rw [rpow_add hb0,rpow_two]; ring
    _ ≤ (b:ℝ)^((n:ℝ)-(2*(n:ℝ)*s+2))*(b:ℝ)^(2*(n:ℝ)*s+2) := by gcongr
    _ = _ := by rw [←rpow_add hb0,sub_add_cancel,rpow_natCast]
  have cost' : (b:ℝ)^n ≤ (((n:ℝ)+1)*(b:ℝ)^2)*U.card := by
    have cnt : b^n≤(n*b^2+b^2)*U.card :=
      count.trans (Nat.mul_le_mul_right _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (by omega)))))
    exact_mod_cast (show b^n≤(n+1)*b^2*U.card from by rwa [add_mul,one_mul])
  exact le_of_mul_le_mul_left (mult.trans cost') (by positivity)

theorem alphabet {s : ℝ} (hs : 0 ≤ s) (hs' : s<1/2) :
    ∃ P : ℕ, P.Prime ∧ 645120<P ∧ ∃ U : Finset ℕ, U⊆range (P/16) ∧
      Admits 8 2 0 U ∧ ThreeAPFree (U : Set ℕ) ∧
      ((16*((16*P)^2):ℕ):ℝ)^s ≤ U.card := by
  obtain ⟨P,prime,large,U,sub,⟨quad,three⟩,size⟩ :=
    general (Good:=fun U => Admits 8 2 0 U ∧ ThreeAPFree (U : Set ℕ))
      16 16 16 3 645120 (by decide) (by decide) (fun n b _ => by
        obtain ⟨U,sub,quad,three,size⟩ := Erdos142QuarticAlphabet.finite n b
        exact ⟨U,sub,⟨Erdos142QuarticAlphabet.admits quad,three⟩,size⟩) hs hs'
  exact ⟨P,prime,large,U,sub,quad,three,size⟩

end Erdos142QuarticParameters
