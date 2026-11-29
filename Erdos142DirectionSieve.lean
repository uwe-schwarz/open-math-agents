import Erdos142DirectionTests
import Erdos142PrimeDilation
import Erdos142KMResultSix

/-! A direction family may be large and still admit dense avoiding sets.
The estimate separates directions covered by prime digit positions from
the remaining directions, whose magnitudes are arbitrary. -/
namespace Erdos142DirectionSieve
open Finset Erdos142General Erdos142DirectionTests Erdos142PrimeDilation
open Filter Real

/-- The difference is divisible by the place but misses its next digit. -/
def Cuts (p q d : ℕ) : Prop := q∣d ∧ ¬ q*p∣d

/-- A set containing more points than the unrestricted bound must have
a progression whose difference survives every listed digit sieve. -/
theorem surviving_step {k p N : ℕ} (hp : p.Prime) (hpk : p≤k) (Q : Finset ℕ)
    (positive : ∀ q∈Q, 0<q) {A : Finset ℕ} (fit : A⊆range N)
    (large : p^Q.card*r k N<(p-1)^Q.card*A.card) :
    ∃ a d : ℕ, 0<d ∧ (∀j<k, a+j*d∈A) ∧ ∀q∈Q, ¬Cuts p q d := by
  classical
  obtain ⟨S,sub,mass,sieve⟩ := thin_family hp hpk Q positive A
  have nf : ¬ APFree k S := by
    intro free
    exact large.not_ge (mass.trans (Nat.mul_le_mul_left _ (le_r (sub.trans fit) free)))
  unfold APFree at nf
  push Not at nf
  obtain ⟨a,d,terms,ne⟩ := nf
  exact ⟨a,d,Nat.pos_of_ne_zero ne,fun j hj => sub (terms j hj),
    fun q hq cut => cut.2 (sieve a d terms q hq cut.1)⟩

/-- Cover any number of directions by digit places and pay separately
for the number of residual directions. -/
theorem mixed {k p m N : ℕ} (hk : 3≤k) (hp : p.Prime) (hpk : p≤k) (hm : 0 < m)
    (D Q E : Finset ℕ) (positive : ∀q∈Q, 0<q) (residual : E.card ≤ m)
    (cover : ∀d∈D, d∈E ∨ ∃q∈Q, Cuts p q d) :
    ∃ A⊆range N, FreeAt k D A ∧ (p-1)^Q.card*(N*r k m)≤p^Q.card*(4*m*A.card) := by
  obtain ⟨T,fit,free,sz⟩ := avoid_steps hk hm E residual N
  obtain ⟨A,sub,mass,sieve⟩ := thin_family hp hpk Q positive T
  refine ⟨A,sub.trans fit,?_,?_⟩
  · intro a d hd terms
    rcases cover d hd with he|⟨q,hq,h⟩
    · exact free a d he (fun j hj => sub (terms j hj))
    · exact (h.2 (sieve a d terms q hq h.1)).elim
  · calc
      _ ≤ (p-1)^Q.card*(4*m*T.card) := Nat.mul_le_mul_left _ sz
      _ = (4*m)*((p-1)^Q.card*T.card) := by ring
      _ ≤ (4*m)*(p^Q.card*A.card) := Nat.mul_le_mul_left _ mass
      _ = _ := by ring

/-- If every tested direction is cut, the density loss depends only on
the number of distinct places and is uniform over the interval length. -/
theorem covered {k p N : ℕ} (hp : p.Prime) (hpk : p≤k)
    (D Q : Finset ℕ) (positive : ∀q∈Q, 0<q)
    (cover : ∀d∈D, d≠0 → ∃q∈Q, Cuts p q d) :
    ∃ A⊆range N, FreeAt k D A ∧ (p-1)^Q.card*N≤p^Q.card*A.card := by
  obtain ⟨A,fit,mass,sieve⟩ := thin_family hp hpk Q positive (range N)
  refine ⟨A,fit,?_,by simpa only [card_range] using mass⟩
  intro a d hd terms
  by_contra ne
  obtain ⟨q,hq,h⟩ := cover d hd ne
  exact h.2 (sieve a d terms q hq h.1)

/-- At every sufficiently large interval, a successful three-term direction
test must require many prime-digit places. This conclusion allows lists
with arbitrarily many directions at each place. -/
theorem necessary_places {C : ℝ} (hc : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ D Q : Finset ℕ,
      (∀q∈Q, 0<q) → (∀d∈D, d≠0 → ∃q∈Q, Cuts 3 q d) →
      (∀A⊆range N, FreeAt 3 D A → (A.card:ℝ)≤C*r 3 N) →
      (log N/(1+log (log N)))^((6:ℝ)⁻¹)/(2*10^172)
          ≤ log C + Q.card*log (3/2) := by
  filter_upwards [Erdos142KMResultSix.eventually_interval,eventually_gt_atTop 0] with N cap hn
  intro D Q pos cut upper
  obtain ⟨A,sub,free,mass⟩ := covered (N:=N) (by decide : Nat.Prime 3) (k:=3) (by decide) D Q pos cut
  let t := (log N/(1+log (log N)))^((6:ℝ)⁻¹)/(2*10^172)
  have small := upper A sub free
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have sz : (2:ℝ)^Q.card*N ≤ (3:ℝ)^Q.card*A.card := by exact_mod_cast mass
  have l : (2:ℝ)^Q.card*N ≤ (3:ℝ)^Q.card*(C*((N:ℝ)*exp (-t))) := by
    apply sz.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply small.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    simpa only [neg_div,t] using cap
  have e : (2:ℝ)^Q.card*exp t ≤ (3:ℝ)^Q.card*C := by
    apply (mul_le_mul_iff_left₀ hn').mp
    have h := mul_le_mul_of_nonneg_right l (exp_pos t).le
    rwa [show (3:ℝ)^Q.card*(C*(N*exp (-t)))*exp t =
      (((3:ℝ)^Q.card*C)*N)*(exp (-t)*exp t) by ring,
      ←exp_add,neg_add_cancel,exp_zero,mul_one,
      show (2:ℝ)^Q.card*N*exp t = ((2:ℝ)^Q.card*exp t)*N by ring] at h
  have logs := log_le_log (by positivity : 0<(2:ℝ)^Q.card*exp t) e
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) hc.ne',
      log_pow,log_pow,log_exp] at logs
  change t≤_
  rw [log_div (by norm_num) (by norm_num),mul_sub]
  linarith

end Erdos142DirectionSieve
