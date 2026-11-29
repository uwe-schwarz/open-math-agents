import Erdos142LongDoubling

/-! # Packing independent integer extremizers in several intervals

A finite window certificate that all points belong to a single band
propagates along the whole progression by overlapping consecutive windows.
-/

namespace Erdos142IndependentBands
open Erdos142General Finset

theorem pack {m k l N : ℕ} (ll : 2≤l) (lk : l≤k) (lo width : Fin m → ℕ)
    (fit : ∀ i, lo i+width i≤N)
    (apart : ∀i j, i≠j → lo i+width i≤lo j ∨ lo j+width j≤lo i)
    (one : ∀ a d : ℕ, (∀ t<l, ∃i, lo i≤a+t*d ∧ a+t*d<lo i+width i) →
      ∃i, ∀t<l, lo i≤a+t*d ∧ a+t*d<lo i+width i) :
    ∑i : Fin m, r k (width i) ≤ r k N := by
  classical
  choose A sub free sz using fun i => r_spec (k:=k) (by omega) (width i)
  let P (i : Fin m) := (A i).image (lo i+·)
  have band {i b} (h : b∈P i) : lo i≤b ∧ b<lo i+width i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have := mem_range.mp (sub i hv)
    omega
  have unique {x i j} (h : lo i≤x ∧ x<lo i+width i) (g : lo j≤x ∧ x<lo j+width j) : i=j := by
    by_contra ne
    rcases apart _ _ ne with a|a <;> omega
  let S := univ.biUnion P
  have dis : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun x hi hj=>ne (unique (band hi) (band hj)))
  have card : S.card=∑i : Fin m, r k (width i) := by
    dsimp [S]
    rw [card_biUnion dis]
    apply sum_congr rfl
    intro i _
    exact (card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)).trans (sz i)
  rw [←card]
  apply le_r
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_range.mpr (lt_of_lt_of_le (band hi).2 (fit i))
  · intro a d h
    have collect (j) (hj : j<k) : ∃i, a+j*d∈P i := by
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp (h j hj)
      exact ⟨i,hit⟩
    obtain ⟨base,hbase⟩ := collect 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at hbase
    have all (j) (hj : j<k) : a+j*d∈P base := by
      induction j with
      | zero => simpa using hbase
      | succ j ih =>
        let s := min j (k-l)
        have w (u) (hu : u<l) : ∃i, lo i≤a+s*d+u*d ∧ a+s*d+u*d<lo i+width i := by
          obtain ⟨i,hi⟩ := collect (s+u) (by dsimp [s]; omega)
          refine ⟨i,?_⟩
          simpa only [Nat.add_mul,Nat.add_assoc] using band hi
        obtain ⟨i,win⟩ := one (a+s*d) d w
        have within (u) (hn : s≤u) (ht : u<s+l) : lo i≤a+u*d ∧ a+u*d<lo i+width i := by
          have e := win (u-s) (by omega)
          have rew : a+s*d+(u-s)*d=a+u*d := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le hn]
          rwa [rew] at e
        have k0 : i=base := unique (within j (by dsimp [s]; omega) (by dsimp [s]; omega)) (band (ih (by omega)))
        obtain ⟨z,hz⟩ := collect (j+1) hj
        have kz : i=z := unique (within (j+1) (by dsimp [s]; omega) (by dsimp [s]; omega)) (band hz)
        rwa [←kz,k0] at hz
    apply free base (a-lo base) d
    intro j hj
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all j hj)
    have := (band hbase).1
    have e : a-lo base+j*d=x := by omega
    rwa [e]

private theorem six_chart (N : ℕ) :
    r 6 (N/3)+r 6 (N/3-N/3/5)+r 6 N ≤ r 6 (2*N) := by
  let a := N/3
  let d := a/5
  let v := a-d
  let g := (v-1)/2
  let p := a+g
  let L : Fin 3 → ℕ := ![0,p,N]
  let W : Fin 3 → ℕ := ![a,v,N]
  have pa : a≤p := by dsimp [p]; omega
  have qi : p+v≤N := by dsimp [p,g,v,d,a]; omega
  have fit (i : Fin 3) : L i+W i≤2*N := by
    fin_cases i <;> simp [L,W] <;> omega
  have sep (i j : Fin 3) (ne : i≠j) : L i+W i≤L j ∨ L j+W j≤L i := by
    fin_cases i <;> fin_cases j <;> simp_all [L,W] <;> omega
  have c1 : a≤3*(g+1) := by dsimp [g,v,d,a]; omega
  have c2 : v≤2*(g+1) := by dsimp [g]; omega
  have c3 : v≤N-(p+v)+1 := by dsimp [p,g,v,d,a]; omega
  have c4 : N≤4*(N-(p+v)+1) := by dsimp [p,g,v,d,a]; omega
  have c5 : a≤2*(N-(p+v)+1) := by dsimp [p,g,v,d,a]; omega
  have third : 3*a≤N := by dsimp [a]; omega
  have one (x s : ℕ) (rows : ∀j<6, ∃i, L i≤x+j*s ∧ x+j*s<L i+W i) :
      ∃i, ∀j<6, L i≤x+j*s ∧ x+j*s<L i+W i := by
    have atRow (j : ℕ) (hj : j<6) :
        x+j*s<a ∨ (p≤x+j*s ∧ x+j*s<p+v) ∨ (N≤x+j*s ∧ x+j*s<2*N) := by
      obtain ⟨i,h⟩ := rows j hj
      fin_cases i <;> simp [L,W] at h <;> omega
    have h0 := atRow 0 (by decide)
    have h1 := atRow 1 (by decide)
    have h2 := atRow 2 (by decide)
    have h3 := atRow 3 (by decide)
    have h4 := atRow 4 (by decide)
    have h5 := atRow 5 (by decide)
    have endcases : x+5*s<a ∨ (p≤x ∧ x+5*s<p+v) ∨ (N≤x ∧ x+5*s<2*N) := by
      dsimp [p] at *
      omega
    rcases endcases with h|h|h
    · refine ⟨0,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤5 by omega)
      simp [L,W]; omega
    · refine ⟨1,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤5 by omega)
      simp [L,W]; omega
    · refine ⟨2,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤5 by omega)
      simp [L,W]; omega
  have h := pack (k:=6) (l:=6) (by decide) (by decide) L W fit sep one
  simpa [W,a,v,d,Fin.sum_univ_succ,Nat.add_assoc] using h

theorem six (N : ℕ) : 18*r 6 N≤11*r 6 (2*N) := by
  let a := N/3
  let d := a/5
  have h := six_chart N
  have p := Erdos142LongDoubling.six_step (le_refl 6) N
  have s := r_add_le 6 (N-a) a (by decide)
  have t := r_add_le 6 (a-d) d (by decide)
  rw [show N-a+a=N by dsimp [a]; omega] at s
  rw [show a-d+d=a by dsimp [d]; omega] at t
  have q := (Erdos142PrimeDilation.prime_dilation (k:=6) Nat.prime_five (by decide) d).trans
    (r_mono 6 (show 5*d≤a by dsimp [d]; omega))
  norm_num at q
  dsimp [a,d] at s t q
  omega

theorem six_and_longer {k : ℕ} (hk : 6≤k) (N : ℕ) : 18*r k N≤11*r k (2*N) := by
  by_cases h : k=6
  · exact h ▸ six N
  · have g := Erdos142PrimeDilation.smaller_dilation (p:=7) (by decide) (show 7≤k by omega) 2 N
    norm_num at g
    omega

set_option maxHeartbeats 1000000 in
/-- A five-term three-band certificate for any interval-size functional
admitting independent-band packing. -/
theorem five_chart_of (F : ℕ→ℕ) (n : ℕ) (apply_chart : ∀ L W : Fin 3 → ℕ,
    (∀ i, L i+W i≤12*n) → (∀i j,i≠j → L i+W i≤L j ∨ L j+W j≤L i) →
    (∀ a d : ℕ, (∀t<5,∃i,L i≤a+t*d ∧ a+t*d<L i+W i) →
        ∃i,∀t<5,L i≤a+t*d ∧ a+t*d<L i+W i) →
      ∑i : Fin 3,F (W i)≤F (12*n)) :
    2*F (2*n)+F (5*n)≤F (12*n) := by
  let L : Fin 3 → ℕ := ![0,3*n,7*n]
  let W : Fin 3 → ℕ := ![2*n,2*n,5*n]
  have fit (i : Fin 3) : L i+W i≤12*n := by fin_cases i <;> simp [L,W] <;> omega
  have sep (i j : Fin 3) (ne : i≠j) : L i+W i≤L j ∨ L j+W j≤L i := by
    clear apply_chart
    fin_cases i <;> fin_cases j <;> simp_all [L,W] <;> omega
  have one (x s : ℕ) (rows : ∀j<5, ∃i, L i≤x+j*s ∧ x+j*s<L i+W i) :
      ∃i, ∀j<5, L i≤x+j*s ∧ x+j*s<L i+W i := by
    clear apply_chart
    have atRow (j : ℕ) (hj : j<5) : x+j*s<2*n ∨
        (3*n≤x+j*s ∧ x+j*s<5*n) ∨ (7*n≤x+j*s ∧ x+j*s<12*n) := by
      obtain ⟨i,h⟩ := rows j hj
      fin_cases i <;> simp [L,W] at h <;> omega
    have h0 := atRow 0 (by decide)
    have h1 := atRow 1 (by decide)
    have h2 := atRow 2 (by decide)
    have h3 := atRow 3 (by decide)
    have h4 := atRow 4 (by decide)
    have cases' : x+4*s<2*n ∨ (3*n≤x ∧ x+4*s<5*n) ∨
        (7*n≤x ∧ x+4*s<12*n) := by omega
    rcases cases' with h|h|h
    · refine ⟨0,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤4 by omega)
      simp [L,W]; omega
    · refine ⟨1,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤4 by omega)
      simp [L,W]; omega
    · refine ⟨2,fun j hj=>?_⟩
      have le := Nat.mul_le_mul_right s (show j≤4 by omega)
      simp [L,W]; omega
  have h := apply_chart L W fit sep one
  simpa [W,Fin.sum_univ_succ,two_mul,Nat.add_assoc] using h

private theorem five_chart (n : ℕ) : 2*r 5 (2*n)+r 5 (5*n)≤r 5 (12*n) :=
  five_chart_of (r 5) n (fun L W => pack (k:=5) (l:=5) (by decide) le_rfl L W)

/-- The coefficient 84/55 at every input divisible by thirty. -/
theorem five_grid (n : ℕ) : 84*r 5 (30*n)≤55*r 5 (60*n) := by
  have split (u v : ℕ) : r 5 ((u+v)*n)≤r 5 (u*n)+r 5 (v*n) := by
    simpa [Nat.add_mul] using r_add_le 5 (u*n) (v*n) (by decide)
  have s₁ := split 18 12
  have s₂ := split 28 2
  have s₃ := split 25 5
  have p := Erdos142LongDoubling.pack (k:=5) (u:=28*n) (v:=18*n) (g:=14*n) (i:=2) (j:=2)
    (by decide) (by decide) (by omega) (by omega)
  rw [show 28*n+18*n+14*n=60*n by omega] at p
  have z := five_chart (5*n)
  have prime (u : ℕ) : 4*r 5 (u*n)≤r 5 ((5*u)*n) := by
    simpa [Nat.mul_assoc] using Erdos142PrimeDilation.prime_dilation (k:=5) Nat.prime_five le_rfl (u*n)
  have q₁ := prime 2
  have q₂ := prime 5
  have q₃ := prime 12
  norm_num only at s₁ s₂ s₃ q₁ q₂ q₃
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at z
  norm_num only at z
  omega

theorem five_all {k : ℕ} (hk : 5≤k) (N : ℕ) :
    84*r k N≤55*r k (2*N)+84*r k (N%30) := by
  by_cases length : k=5
  · subst k
    have h := five_grid (N/30)
    have small := r_add_le 5 (30*(N/30)) (N%30) (by decide)
    rw [Nat.div_add_mod] at small
    have cmp := r_mono 5 (show 60*(N/30)≤2*N by omega)
    omega
  · have h := six_and_longer (k:=k) (by omega) N
    omega

end Erdos142IndependentBands
