import Erdos142PowerDilation
import Mathlib.Data.Nat.Fib.Basic

/-! Overlapping forbidden digit blocks can force prime-power divisibility
with a smaller density loss than independent one-digit deletions. -/
namespace Erdos142OverlappingDigits
open Finset Erdos142General

private theorem digit_mod {m v b P : ℕ} (hb : b*v∣P) :
    m%P/b%v = m/b%v := by
  obtain ⟨u,rfl⟩ := hb
  rw [Nat.mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

/-- Missing one specified pattern at each possible valuation below h forces
the step to be divisible by p^h. The restrictions may involve overlapping
blocks of digit positions. -/
theorem row_bound {k p e h P : ℕ} (hp : p.Prime) (pe : p^e≤k) (pp : 0<P)
    (period : ∀ j<h, p^j*p^e∣P) (U : Finset ℕ) (fit : U⊆range P)
    (b : ℕ→ℕ) (small : ∀ j<h, b j<p^e)
    (omitted : ∀ x∈U, ∀ j<h, x/p^j%p^e≠b j) (N : ℕ) :
    U.card * Erdos142PrimeDilation.rowEstimate k (p^h) N ≤ P*r k N := by
  classical
  let : NeZero P := ⟨pp.ne'⟩
  let V := U.image (fun x : ℕ => (x:ZMod P))
  have card : V.card=U.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (fit hx)),
      Nat.mod_eq_of_lt (mem_range.mp (fit hy))] using congrArg ZMod.val eq
  apply Erdos142PrimeDilation.row_lower_of_thin ((pow_pos hp.pos e).trans_le pe) (pow_pos hp.pos _)
  intro A
  obtain ⟨s,size⟩ := Erdos142PowerDilation.keep_translate A (fun x : ℕ => (x:ZMod P)) V
  rw [card] at size
  let S := A.filter (fun x : ℕ => (x:ZMod P)+s∈V)
  refine ⟨S,filter_subset ..,size,?_⟩
  intro a d all
  have inside (i) (hi : i<k) : (a+s.val+i*d)%P∈U := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp (all i hi)).2
    rw [←ZMod.natCast_zmod_val s,←Nat.cast_add] at he
    have hval := congrArg ZMod.val he
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (fit hx))] at hval
    rwa [show a+s.val+i*d=a+i*d+s.val by omega,←hval]
  have allv (j) (bound : j≤h) : p^j∣d := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lt : j<h := by omega
      obtain ⟨w,hw⟩ := ih (by omega)
      have pstep : p∣w := by
        apply Erdos142PowerDilation.step_dvd (a:=(a+s.val)/p^j) (b:=b j) hp pe
        intro i hi he
        have hbad := omitted _ (inside i hi) j lt
        rw [digit_mod (period j lt),hw,show i*(p^j*w)=p^j*(i*w) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hp.pos _)] at hbad
        apply hbad
        rw [←Nat.cast_mul,←Nat.cast_add] at he
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (small j lt)] using congrArg ZMod.val he
      rw [hw,pow_succ]
      exact Nat.mul_dvd_mul_left _ pstep
  exact allv h le_rfl

/-- The binary words of length n containing no consecutive ones, indexed by
the represented natural numbers. -/
def words : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => {0,1}
  | n+2 => (words (n+1)).image (fun x => 2*x) ∪
      (words n).image (fun x => 4*x+1)

private theorem word_count (n : ℕ) : (words n).card=Nat.fib (n+2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|n
    · decide
    · decide
    · rw [words,card_union_of_disjoint,card_image_of_injective _ (by intro x y eq; dsimp at eq; omega),
        card_image_of_injective _ (by intro x y eq; dsimp at eq; omega),ih (n+1) (by omega),ih n (by omega)]
      · rw [Nat.fib_add_two (n:=n+2)]
        ring_nf
      · apply disjoint_left.mpr
        intro _ h
        obtain ⟨a,_,rfl⟩ := mem_image.mp h
        intro hb
        obtain ⟨b,_,eq⟩ := mem_image.mp hb
        omega

private theorem word_lt {n x : ℕ} (hx : x∈words n) : x<2^n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _|_|n
    · simp [words] at hx; omega
    · simp [words] at hx; omega
    · rcases mem_union.mp hx with h|h
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        have h := ih (n+1) (by omega) hz
        rw [pow_succ]
        omega
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        have h := ih n (by omega) hz
        rw [pow_succ,pow_succ]
        omega

private theorem word_omit {n x : ℕ} (hx : x∈words n) (j : ℕ) : x/2^j%4≠3 := by
  induction n using Nat.strong_induction_on generalizing x j with
  | ind n ih =>
    rcases n with _|_|n
    · have h : x=0 := by simpa [words] using hx
      simp [h]
    · have h : x=0 ∨ x=1 := by simpa [words] using hx
      have le := Nat.div_le_self x (2^j)
      have lt : x/2^j<4 := by omega
      rw [Nat.mod_eq_of_lt lt]
      omega
    · rcases mem_union.mp hx with h|h
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        cases j with
        | zero => simp; omega
        | succ j =>
          rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide)]
          exact ih (n+1) (by omega) hz j
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        rcases j with _|_|j
        · simp
        · simp; omega
        · rw [show 2^(j+2)=4*2^j by rw [pow_add]; ring,←Nat.div_div_eq_div_mul]
          have hh : (4*z+1)/4=z := by omega
          rw [hh]
          exact ih n (by omega) hz j

/-- Fibonacci density retention across every binary scale for k≥4. -/
theorem fibonacci_rows {k : ℕ} (hk : 4≤k) (h N : ℕ) :
    Nat.fib (h+3)*Erdos142PrimeDilation.rowEstimate k (2^h) N ≤ 2^(h+1)*r k N := by
  have per (j : ℕ) (hj : j<h) : 2^j*2^2∣2^(h+1) := by
    rw [←pow_add]
    exact pow_dvd_pow 2 (by omega)
  have result := row_bound (p:=2) (e:=2) (h:=h) (P:=2^(h+1)) Nat.prime_two hk (by positivity)
    per (words (h+1)) (fun _ hx => mem_range.mpr (word_lt hx))
    (fun _ => 3) (fun _ _ => by decide) (fun _ hx j _ => word_omit hx j) N
  rwa [word_count] at result

theorem fibonacci {k : ℕ} (hk : 4≤k) (h N : ℕ) :
    Nat.fib (h+3)*r k N ≤ 2*r k (2^h*N) := by
  have result := fibonacci_rows hk h (2^h*N)
  have p : 0<2^h := pow_pos (by decide) h
  simp only [Erdos142PrimeDilation.rowEstimate,Nat.mul_div_cancel_left _ p,
    Nat.mul_mod_right,not_lt_zero,ite_false,Nat.add_zero,Finset.sum_const,
    Finset.card_range,smul_eq_mul] at result
  rw [pow_succ] at result
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using result) p

end Erdos142OverlappingDigits
