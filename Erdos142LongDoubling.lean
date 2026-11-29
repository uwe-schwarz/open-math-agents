import Erdos142PrimeDilation

/-! # Doubling for longer progression lengths

Two arbitrary extremizers separated by g empty sites can contribute at
most i and j terms to a crossing progression if their respective widths
are at most i(g+1) and j(g+1).
-/

namespace Erdos142LongDoubling
open Finset Erdos142General

theorem pack {k u v g i j : ℕ} (hk : 0<k) (count : i+j<k)
    (left : u ≤ i *(g+1)) (right : v ≤ j *(g+1)) :
    r k u+r k v ≤ r k (u+v+g) := by
  obtain ⟨A,hA,ha,cardA⟩ := r_spec hk u
  obtain ⟨B,hB,hb,cardB⟩ := r_spec hk v
  let C := B.image (fun x => u+g+x)
  have low {x} (hx : x∈A) : x<u := mem_range.mp (hA hx)
  have high {x} (hx : x∈C) : u+g≤x ∧ x<u+g+v := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hB hb)
    omega
  have dis : Disjoint A C := disjoint_left.mpr (fun _ hu hv => by
    have := low hu; have := high hv; omega)
  have free : APFree k (A∪C) := by
    intro a d h
    have casesAt (t) (ht : t<k) := mem_union.mp (h t ht)
    by_cases start : u+g≤a
    · apply hb (a-(u+g)) d
      intro t ht
      rcases casesAt t ht with hlow|hhigh
      · have := low hlow; omega
      · obtain ⟨z,hz,eq⟩ := mem_image.mp hhigh
        have : a-(u+g)+t*d=z := by omega
        rwa [this]
    · have aA : a∈A := by
        rcases casesAt 0 hk with hlow|hhigh
        · simpa using hlow
        · have := high hhigh; simp at this; omega
      by_cases small : d≤g
      · apply ha a d
        intro t ht
        induction t with
        | zero => simpa using aA
        | succ t ih =>
          rcases casesAt (t+1) ht with hlow|hhigh
          · exact hlow
          · have hl := low (ih (by omega))
            have hh := high hhigh
            rw [Nat.succ_mul] at hh
            omega
      · have big : g+1≤d := by omega
        have hi := Nat.mul_le_mul_left i big
        have hj := Nat.mul_le_mul_left j big
        have mid : u+g≤a+i*d := by
          rcases casesAt i (by omega) with hlow|hhigh
          · have := low hlow; omega
          · exact (high hhigh).1
        have last : a+(i+j)*d<u+g+v := by
          rcases casesAt (i+j) count with hlow|hhigh
          · have := low hlow; omega
          · exact (high hhigh).2
        rw [Nat.add_mul] at last
        omega
  have sub : A∪C ⊆ range (u+v+g) := by
    intro b hb
    apply mem_range.mpr
    rcases mem_union.mp hb with h|h
    · have := low h; omega
    · have := high h; omega
  have cardC : C.card=B.card := card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)
  simpa only [card_union_of_disjoint dis,cardC,cardA,cardB] using le_r sub free

/-- A short source half and the original extremizer fit together in double
the length when a crossing progression needs six terms. -/
theorem six_step {k : ℕ} (hk : 6≤k) (N : ℕ) :
    r k N+r k (N-N/3) ≤ r k (2*N) := by
  have h := pack (k:=k) (u:=N) (v:=N-N/3) (g:=N/3) (i:=3) (j:=2)
    (by omega) (by omega) (by omega) (by omega)
  rwa [show N+(N-N/3)+N/3=2*N by omega] at h

/-- The golden ratio is a lower bound at every integer length, including
small intervals and lengths indivisible by three. -/
theorem golden {k : ℕ} (hk : 6≤k) (N : ℕ) :
    ((1+Real.sqrt 5)/2)*(r k N:ℝ) ≤ r k (2*N) := by
  let c : ℝ := (1+Real.sqrt 5)/2
  have pos : 0<c := by dsimp [c]; positivity
  have cf : c*(c-1)=1 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  change c*(r k N:ℝ) ≤ _
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases nz : N=0
    · subst N
      obtain ⟨A,sub,_,sz⟩ := r_spec (k:=k) (by omega) 0
      have emp : A=∅ := by simpa using sub
      simp [←sz,emp]
    have hprev := ih (N/3) (by omega)
    let X : ℝ := r k N
    let A : ℝ := r k (N/3)
    let B : ℝ := r k (N-N/3)
    let Y : ℝ := r k (2*N)
    have hmono : c*A ≤ B := hprev.trans (by
      dsimp [B]; exact_mod_cast r_mono k (show 2*(N/3)≤N-N/3 by omega))
    have split : X ≤ A+B := by
      dsimp [X,A,B]
      exact_mod_cast (show r k N≤r k (N/3)+r k (N-N/3) from by
        have h := r_add_le k (N/3) (N-N/3) (by omega)
        rwa [Nat.add_sub_of_le (Nat.div_le_self N 3)] at h)
    have gain : X+B≤Y := by dsimp [X,B,Y]; exact_mod_cast six_step hk N
    change c*X≤Y
    have coeff : c-1≤1 := by
      dsimp [c]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    have cp : 0≤c-1 := by
      dsimp [c]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    have bound := mul_le_mul_of_nonneg_left split cp
    have hb := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr coeff)
    have one : (1-(c-1))*c=c-1 := by nlinarith only [cf]
    rw [←mul_assoc,one] at hb
    linarith

private theorem ambient {k : ℕ} (hk : 0<k) (N : ℕ) : r k N≤N := by
  obtain ⟨A,sub,_,sz⟩ := r_spec hk N
  simpa [sz] using card_le_card sub

private theorem five_upper (N : ℕ) : r 5 N≤N-N/5 := by
  have h5 : r 5 5≤4 := by
    obtain ⟨A,sub,free,sz⟩ := r_spec (by decide : 0<5) 5
    by_contra! h
    have eq := eq_of_subset_of_card_le sub (by rw [sz,card_range]; omega)
    rw [eq] at free
    exact (by simpa using free 0 1 (by simp))
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N<5
    · simpa [Nat.div_eq_of_lt h] using ambient (by decide : 0<5) N
    · have s := r_add_le 5 5 (N-5) (by decide)
      rw [show 5+(N-5)=N by omega] at s
      have prev := ih (N-5) (by omega)
      omega

private theorem five_small (h : ℕ) (N : ℕ) (hn : 2*N≤4*5^h) :
    4^h*(2*N) ≤ 5^h*r 5 (2*N) := by
  obtain ⟨S,sub,sz,avoid⟩ := Erdos142PrimeDilation.thin (k:=5) Nat.prime_five le_rfl h (range (2*N))
  have fr : APFree 5 S := by
    intro a d terms
    by_contra hd
    have dv := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (avoid a d terms)
    have last := mem_range.mp (sub (terms 4 (by decide)))
    omega
  simpa using sz.trans (Nat.mul_le_mul_left _ (le_r sub fr))

/-- Two complementary cuts and the prime five give a further exact
doubling estimate for length five. -/
theorem five {k : ℕ} (hk : 5≤k) (N : ℕ) :
    32*r k N ≤ 21*r k (2*N) := by
  by_cases long : 6≤k
  · have g := golden long N
    have coef : (32:ℝ)/21 ≤ (1+Real.sqrt 5)/2 := by
      nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    exact_mod_cast (show (32:ℝ)*(r k N:ℝ) ≤ 21*(r k (2*N):ℝ) from by
      linarith [mul_le_mul_of_nonneg_right coef (show (0:ℝ)≤r k N by positivity)])
  have eqk : k=5 := by omega
  subst k
  let b := 2*N/5
  let d := b/5
  by_cases fits : N≤2*b+3*d+2
  · have hpack := pack (k:=5) (u:=N-d) (v:=N-b) (g:=b+d) (i:=2) (j:=2)
        (by decide) (by decide) (by dsimp [b,d] at *; omega) (by dsimp [b,d] at *; omega)
    rw [show N-d+(N-b)+(b+d)=2*N by dsimp [b,d]; omega] at hpack
    have sb := r_add_le 5 (N-b) b (by decide)
    have sd := r_add_le 5 (N-d) d (by decide)
    rw [show N-b+b=N by dsimp [b]; omega] at sb
    rw [show N-d+d=N by dsimp [b,d]; omega] at sd
    have p₁ := (Erdos142PrimeDilation.prime_dilation (k:=5) Nat.prime_five le_rfl d).trans
      (r_mono 5 (show 5*d≤b by dsimp [d]; omega))
    have p₂ := (Erdos142PrimeDilation.prime_dilation (k:=5) Nat.prime_five le_rfl b).trans
      (r_mono 5 (show 5*b≤2*N by dsimp [b]; omega))
    norm_num at p₁ p₂
    omega
  · dsimp [b,d] at fits
    by_cases nn : N≤10
    · have sm := five_small 1 N (by norm_num; omega)
      norm_num at sm
      have up := ambient (by decide : 0<5) N
      omega
    · have sm := five_small 2 N (by norm_num; omega)
      norm_num at sm
      have up := five_upper N
      by_cases hn : 20≤N
      · have cf : 25*(N/5)≥4*N := by omega
        omega
      · interval_cases N <;> norm_num at * <;> omega

end Erdos142LongDoubling
