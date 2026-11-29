import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Kernel-checked grid certificates for the two-band circle masks.
Each integer bitset simultaneously records the admissible starting positions
for one step on a cyclic grid. -/

namespace Erdos142FoldGrid

/-- Every allowed progression on each of the finitely many grids unfolds
after multiplication by two. -/
def Certificate (L q a b c : ℕ) : Prop :=
  ∀ v A B : ℕ, 1 ≤ v → v ≤ 2*L → A < q*v → B < q*v →
    (∀ j < L, (A+j*B)%(q*v) < a*v ∨
      b*v ≤ (A+j*B)%(q*v) ∧ (A+j*B)%(q*v) < c*v) →
    ∀ j, j+2 < L →
      (2*((A+j*B)%(q*v)))%(q*v) + (2*((A+(j+2)*B)%(q*v)))%(q*v) =
      2*((2*((A+(j+1)*B)%(q*v)))%(q*v))

def ones (n : ℕ) := 2^n-1

def band (l r : ℕ) := ones (r-l) <<< l

theorem bit_band (l r i : ℕ) :
    (band l r).testBit i = true ↔ l ≤ i ∧ i < r := by
  simp [band,ones]
  omega

/-- Two periods suffice for every shifted index used in the verifier. -/
def twice (n w : ℕ) :=
  let t := w &&& ones n
  t ||| (t <<< n)

theorem bit_twice {n w i : ℕ} (hi : i < 2*n) :
    (twice n w).testBit i = w.testBit (i%n) := by
  by_cases h : i < n
  · simp [twice,ones,h,Nat.mod_eq_of_lt h,show ¬i≥n by omega]
  · have e : i%n = i-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp [twice,ones,h,e,show i≥n by omega,show i-n<n by omega]

def starts (m B w : ℕ) : ℕ → ℕ
  | 0 => ones m
  | j+1 => starts m B w j &&& (w >>> ((j*B)%m))

theorem bit_starts {m A B w L : ℕ} (hA : A < m)
    (h : ∀ j < L, w.testBit (((j*B)%m)+A) = true) :
    (starts m B w L).testBit A = true := by
  induction L with
  | zero => simp [starts,ones,hA]
  | succ L ih =>
    simp [starts,ih (fun i hi => h i (by omega)),h L (by omega)]

/-- A slope is checked by proving containment in the set of starts allowing
either a fully increasing or a fully decreasing unfolded progression. -/
private def noWrapStarts (n len step : ℕ) :=
  twice n (ones (n-len*step) ||| band (len*(n-step)) n)

private def pass (L a b c v n B : ℕ) : Bool :=
  let mask := ones (a*v) ||| band (b*v) (c*v)
  let ok := starts (2*n) B (twice (2*n) mask) L
  (ok &&& noWrapStarts n (L-1) (B%n)) == ok

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => (allBelow f i) && f i

theorem of_allBelow {n : ℕ} {f : ℕ → Bool} (hf : allBelow f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hf
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
    · exact ih h₁ e
    · exact h₂

private theorem directions {L t a b c v A B : ℕ}
    (hA : A < 2*(t*v))
    (h : ∀ j < L, (A+j*B)%(2*(t*v)) < a*v ∨
      b*v ≤ (A+j*B)%(2*(t*v)) ∧ (A+j*B)%(2*(t*v)) < c*v)
    (hp : pass L a b c v (t*v) B = true) :
    A%(t*v)+(L-1)*(B%(t*v)) < t*v ∨ (L-1)*((t*v)-B%(t*v)) ≤ A%(t*v) := by
  let n := t*v
  let m := 2*n
  let mask := ones (a*v) ||| band (b*v) (c*v)
  let ok := starts m B (twice m mask) L
  have hA' : A < m := hA
  have good : ok.testBit A = true := by
    apply bit_starts hA'
    intro j hj
    have e := Nat.mod_lt (j*B) (by omega : 0 < m)
    rw [bit_twice (by omega)]
    have eq : ((j*B)%m+A)%m = (A+j*B)%m := by rw [Nat.mod_add_mod,Nat.add_comm]
    rw [eq]
    have hx := h j hj
    change mask.testBit ((A+j*B)%m) = true
    simpa [mask,ones,Nat.testBit_or,bit_band] using hx
  have hp' : ok &&& noWrapStarts n (L-1) (B%n) = ok := by
    exact of_decide_eq_true hp
  have e := congrArg (fun w : ℕ => w.testBit A) hp'
  simp only [Nat.testBit_and,good,Bool.true_and] at e
  rw [noWrapStarts,bit_twice hA] at e
  simp only [Nat.testBit_or,Bool.or_eq_true,ones,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq,bit_band] at e
  change A%n+(L-1)*(B%n) < n ∨ (L-1)*(n-B%n) ≤ A%n
  rcases e with hf | hb
  · left
    exact Nat.add_lt_of_lt_sub hf
  · exact Or.inr hb.1

theorem unfolded {n L A B : ℕ} (hn : 0<n)
    (h : A%n+(L-1)*(B%n) < n ∨ (L-1)*(n-B%n) ≤ A%n)
    (j : ℕ) (hj : j+2 < L) :
    (2*((A+j*B)%(2*n)))%(2*n) + (2*((A+(j+2)*B)%(2*n)))%(2*n) =
      2*((2*((A+(j+1)*B)%(2*n)))%(2*n)) := by
  have dv : n ∣ 2*n := by exact dvd_mul_left _ _
  have red (z : ℕ) : (2*(z%(2*n)))%(2*n) = 2*(z%n) := by
    rw [Nat.mul_mod_mul_left,Nat.mod_mod_of_dvd _ dv]
  simp only [red]
  let x := A%n
  let d := B%n
  have xlt : x<n := Nat.mod_lt _ hn
  have dlt : d<n := Nat.mod_lt _ hn
  have cong (i : ℕ) : (A+i*B)%n = (x+i*d)%n :=
    ((Nat.mod_modEq A n).symm.add ((Nat.ModEq.refl i).mul (Nat.mod_modEq B n).symm))
  rcases h with hf|hb
  · have linear (i : ℕ) (hi : i < L) : (A+i*B)%n = x+i*d := by
      rw [cong,Nat.mod_eq_of_lt]
      have hle := Nat.mul_le_mul_right d (show i ≤ L-1 by omega)
      change x+(L-1)*d < n at hf
      omega
    rw [linear _ (by omega),linear _ hj,linear _ (by omega)]
    ring
  · have linear (i : ℕ) (hi : i < L) : (A+i*B)%n = x-i*(n-d) := by
      change (L-1)*(n-d) ≤ x at hb
      have hle := (Nat.mul_le_mul_right (n-d) (show i ≤ L-1 by omega)).trans hb
      have he : x+i*d = (x-i*(n-d)) + i*n := by
        have h₁ := Nat.sub_add_cancel hle
        have h₂ : i*(n-d)+i*d = i*n := by rw [← Nat.mul_add, Nat.sub_add_cancel dlt.le]
        omega
      rw [cong,he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    rw [linear _ (by omega),linear _ hj,linear _ (by omega)]
    change (L-1)*(n-d) ≤ x at hb
    have hle := (Nat.mul_le_mul_right (n-d) (show j+2 ≤ L-1 by omega)).trans hb
    simp only [Nat.add_mul,one_mul] at hle ⊢
    omega

/-- Verify the two-band mask with circle denominator `2*t`, enumerating each
slope on every witness grid of denominator multiplier `1 ≤ v ≤ 2*L`. -/
def check (L t a b c : ℕ) : Bool :=
  allBelow (fun i =>
    let v := i+1
    allBelow (pass L a b c v (t*v)) (2*(t*v))) (2*L)

/-- A successful bitset computation proves the stated grid certificate. -/
theorem of_check {L t a b c : ℕ} (hc : check L t a b c = true) :
    Certificate L (2*t) a b c := by
  intro v A B hv hvL hA hB h j hj
  rw [Nat.mul_assoc] at hA hB h ⊢
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have outer := of_allBelow hc (i:=i) (by omega)
  have inner := of_allBelow outer hB
  exact unfolded (by omega) (directions hA h inner) j hj

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The length-5 mask has density 7/12. -/
theorem five : Certificate 5 12 3 6 10 :=
  of_check (t := 6) (by decide +kernel)

/-- The length-6 mask has density 3/5. -/
theorem six : Certificate 6 30 8 16 26 :=
  of_check (t := 15) (by decide +kernel)

/-- The length-7 mask has density 9/14. -/
theorem seven : Certificate 7 28 9 16 25 :=
  of_check (t := 14) (by decide +kernel)

/-- The length-8 mask has density 31/48. -/
theorem eight : Certificate 8 48 15 27 43 :=
  of_check (t := 24) (by decide +kernel)

/-- The length-9 mask has density 2/3. -/
theorem nine : Certificate 9 12 4 7 11 :=
  of_check (t := 6) (by decide +kernel)

end Erdos142FoldGrid
