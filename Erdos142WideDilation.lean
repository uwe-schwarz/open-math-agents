import Erdos142RationalGrid

/-! # Fixed-length upper and lower interval comparisons

Two four-term interval layouts and subadditivity give a quadrupling bound.
A separate tripling bound uses the five-residue lift and two-band layouts.
-/

namespace Erdos142WideDilation
open Erdos142General Erdos142RationalGrid

private theorem four_bands {k q : ℕ} (hk : 4≤k) (hq : 0<q) (n : ℕ) :
    grid k q (6*n)+grid k q (n)+grid k q (2*n)+grid k q (6*n) ≤ grid k q (24*n) := by
  let L : Fin 4 → ℕ := ![0,10*n,12*n,18*n]
  let W : Fin 4 → ℕ := ![6*n,n,2*n,6*n]
  have fit (i : Fin 4) : L i+W i≤24*n := by
    fin_cases i <;> simp [L,W] <;> omega
  have apart (i j : Fin 4) (h : i≠j) : L i+W i≤L j ∨ L j+W j≤L i := by
    fin_cases i <;> fin_cases j <;> simp_all [L,W] <;> omega
  have one (x s : ℕ) (rows : ∀j<4, ∃i, L i≤x+j*s ∧ x+j*s<L i+W i) :
      ∃i, ∀j<4, L i≤x+j*s ∧ x+j*s<L i+W i := by
    have atRow (j : ℕ) (hj : j<4) :
        x+j*s<6*n ∨ (10*n≤x+j*s ∧ x+j*s<11*n) ∨ (12*n≤x+j*s ∧ x+j*s<14*n) ∨ (18*n≤x+j*s ∧ x+j*s<24*n) := by
      obtain ⟨i,h⟩ := rows j hj
      fin_cases i <;> simp [L,W] at h <;> omega
    have h0 := atRow 0 (by decide)
    have h1 := atRow 1 (by decide)
    have h2 := atRow 2 (by decide)
    have h3 := atRow 3 (by decide)
    have window : x+3*s<6*n ∨ (10*n≤x ∧ x+3*s<11*n) ∨ (12*n≤x ∧ x+3*s<14*n) ∨ (18*n≤x ∧ x+3*s<24*n) := by omega
    rcases window with h|h|h|h
    · refine ⟨0,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
    · refine ⟨1,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
    · refine ⟨2,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
    · refine ⟨3,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
  have h := Erdos142RationalGrid.pack (by decide : 2≤4) hk hq L W fit apart one
  simpa [W,Fin.sum_univ_succ,Nat.add_assoc] using h

private theorem three_bands {k q : ℕ} (hk : 4≤k) (hq : 0<q) (n : ℕ) :
    grid k q (6*n)+grid k q (4*n)+grid k q (6*n) ≤ grid k q (24*n) := by
  let L : Fin 3 → ℕ := ![0,10*n,18*n]
  let W : Fin 3 → ℕ := ![6*n,4*n,6*n]
  have fit (i : Fin 3) : L i+W i≤24*n := by
    fin_cases i <;> simp [L,W] <;> omega
  have apart (i j : Fin 3) (h : i≠j) : L i+W i≤L j ∨ L j+W j≤L i := by
    fin_cases i <;> fin_cases j <;> simp_all [L,W] <;> omega
  have one (x s : ℕ) (rows : ∀j<4, ∃i, L i≤x+j*s ∧ x+j*s<L i+W i) :
      ∃i, ∀j<4, L i≤x+j*s ∧ x+j*s<L i+W i := by
    have atRow (j : ℕ) (hj : j<4) :
        x+j*s<6*n ∨ (10*n≤x+j*s ∧ x+j*s<14*n) ∨ (18*n≤x+j*s ∧ x+j*s<24*n) := by
      obtain ⟨i,h⟩ := rows j hj
      fin_cases i <;> simp [L,W] at h <;> omega
    have h0 := atRow 0 (by decide)
    have h1 := atRow 1 (by decide)
    have h2 := atRow 2 (by decide)
    have h3 := atRow 3 (by decide)
    have window : x+3*s<6*n ∨ (10*n≤x ∧ x+3*s<14*n) ∨ (18*n≤x ∧ x+3*s<24*n) := by omega
    rcases window with h|h|h
    · refine ⟨0,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
    · refine ⟨1,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
    · refine ⟨2,fun j hj=>?_⟩
      have := Nat.mul_le_mul_right s (show j≤3 by omega)
      simp [L,W]; omega
  have h := Erdos142RationalGrid.pack (by decide : 2≤4) hk hq L W fit apart one
  simpa [W,Fin.sum_univ_succ,Nat.add_assoc] using h

private theorem four_rational {k q : ℕ} (hk : 4≤k) (hq : 0<q) (n : ℕ) :
    13*grid k q (6*n) ≤ 5*grid k q (24*n) := by
  have a := four_bands hk hq n
  have b := three_bands hk hq n
  have split (u v : ℕ) : grid k q ((u+v)*n)≤grid k q (u*n)+grid k q (v*n) := by
    simpa [Nat.add_mul] using subadd (k:=k) (by omega) hq (u*n) (v*n)
  have c := split 4 2
  have d := split 4 1
  have e := split 5 1
  norm_num only [one_mul] at c d e
  omega

private theorem five_rational {k q : ℕ} (hk : 5≤k) (hq : 0<q) (n : ℕ) :
    300*grid k q (60*n) ≤ 137*grid k q (180*n) := by
  have split (u v : ℕ) : grid k q ((u+v)*n)≤grid k q (u*n)+grid k q (v*n) := by
    simpa [Nat.add_mul] using subadd (k:=k) (by omega) hq (u*n) (v*n)
  have five (u : ℕ) : 4*grid k q (u*n)≤grid k q ((5*u)*n) := by
    simpa [Nat.mul_assoc] using prime (k:=k) Nat.prime_five hk hq (u*n)
  have a := split 36 24
  have b := split 72 3
  have c := split 117 3
  have d := five 3
  have e := five 15
  have f := five 24
  have g := five 36
  have hh := Erdos142RationalGrid.two (k:=k) (u:=72*n) (v:=72*n) (g:=36*n)
    (i:=2) (j:=2) hq (by omega) (by omega) (by omega) (by omega)
  have ii := Erdos142RationalGrid.two (k:=k) (u:=117*n) (v:=24*n) (g:=39*n)
    (i:=3) (j:=1) hq (by omega) (by omega) (by omega) (by omega)
  rw [show 72*n+72*n+36*n=180*n by omega] at hh
  rw [show 117*n+24*n+39*n=180*n by omega] at ii
  norm_num only at a b c d e f g
  omega

private theorem double_rational {k q : ℕ} (hk : 5≤k) (hq : 0<q) (n : ℕ) :
    84*grid k q (30*n)≤55*grid k q (60*n) := by
  have split (u v : ℕ) : grid k q ((u+v)*n)≤grid k q (u*n)+grid k q (v*n) := by
    simpa [Nat.add_mul] using subadd (k:=k) (by omega) hq (u*n) (v*n)
  have five (u : ℕ) : 4*grid k q (u*n)≤grid k q ((5*u)*n) := by
    simpa [Nat.mul_assoc] using prime (k:=k) Nat.prime_five hk hq (u*n)
  have a := split 18 12
  have b := split 28 2
  have c := split 25 5
  have d := five 2
  have e := five 5
  have f := five 12
  have z := Erdos142IndependentBands.five_chart_of (grid k q) (5*n)
    (fun L W => Erdos142RationalGrid.pack (by decide) hk hq L W)
  have g := Erdos142RationalGrid.two (k:=k) (u:=28*n) (v:=18*n) (g:=14*n)
    (i:=2) (j:=2) hq (by omega) (by omega) (by omega) (by omega)
  rw [show 28*n+18*n+14*n=60*n by omega] at g
  simp only [←Nat.mul_assoc] at z
  norm_num only at a b c d e f z
  omega

theorem doubling_exact {k : ℕ} (hk : 5≤k) (N : ℕ) :
    84*r k N≤55*r k (2*N) := by
  have result := double_rational hk (by decide : 0<30) N
  rw [show 60*N=30*(2*N) by omega,exact_mul k (by decide),exact_mul k (by decide)] at result
  omega

theorem four_grid {k : ℕ} (hk : 4≤k) (n : ℕ) :
    13*r k (6*n)≤5*r k (24*n) := by simpa using four_rational hk (Nat.zero_lt_one) n

theorem five_grid {k : ℕ} (hk : 5≤k) (n : ℕ) :
    300*r k (60*n)≤137*r k (180*n) := by simpa using five_rational hk (Nat.zero_lt_one) n

theorem four_exact {k : ℕ} (hk : 4≤k) (N : ℕ) :
    13*r k N≤5*r k (4*N) := by
  have result := four_rational hk (by decide : 0<6) N
  rw [show 24*N=6*(4*N) by omega,exact_mul k (by decide),exact_mul k (by decide)] at result
  omega

theorem five_exact {k : ℕ} (hk : 5≤k) (N : ℕ) :
    300*r k N≤137*r k (3*N) := by
  have result := five_rational hk (by decide : 0<60) N
  rw [show 180*N=60*(3*N) by omega,exact_mul k (by decide),exact_mul k (by decide)] at result
  omega

theorem four {k : ℕ} (hk : 4≤k) (N : ℕ) :
    13*r k N ≤ 5*r k (4*N)+13*r k (N%6) := by
  exact (four_exact hk N).trans (Nat.le_add_right ..)

theorem five {k : ℕ} (hk : 5≤k) (N : ℕ) :
    300*r k N ≤ 137*r k (3*N)+300*r k (N%60) := by
  exact (five_exact hk N).trans (Nat.le_add_right ..)

end Erdos142WideDilation
