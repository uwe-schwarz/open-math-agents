import Erdos142Stability

/-!
# Uniform growth of the Roth number under doubling

Progression-free modular digit sets and unequal disjoint intervals give lower
growth bounds at every rational dilation above `15/8`. The lower limit on
doubling is at least `10/9`. The exterior-hole estimate also constrains the
difference set `2*A-A` when an extension of the interval gives little growth.
-/

open Finset Filter

namespace Erdos142Partial

/-- Insert a low digit from a set that has only constant modular progressions. -/
theorem roth_modular_digits (q : ℕ) (D : Finset ℕ) (hD : D ⊆ range q)
    (hfree : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      (a + c) % q = (b + b) % q → a = b ∧ c = b) (m : ℕ) :
    D.card * rothNumberNat m ≤ rothNumberNat (q * m) := by
  obtain ⟨A, hA, hcard, hAP⟩ := rothNumberNat_spec m
  let pack (p : ℕ × ℕ) := p.1 + q * p.2
  let S := (D ×ˢ A).image pack
  have low {a : ℕ} (ha : a ∈ D) := mem_range.mp (hD ha)
  have inj : Set.InjOn pack (↑(D ×ˢ A)) := by
    rintro ⟨a,x⟩ hax ⟨b,y⟩ hby h
    obtain ⟨ha,hx⟩ := mem_product.mp hax
    obtain ⟨hb,hy⟩ := mem_product.mp hby
    change a + q*x = b + q*y at h
    have hab : a = b := by
      simpa [Nat.mod_eq_of_lt (low ha), Nat.mod_eq_of_lt (low hb)] using congrArg (· % q) h
    have hq := Nat.zero_lt_of_lt (low ha)
    have hxy := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel (hab ▸ h))
    exact Prod.ext hab hxy
  have hs : ThreeAPFree (S : Set ℕ) := by
    intro u hu v hv w hw heq
    obtain ⟨⟨a,x⟩,hax,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨b,y⟩,hby,rfl⟩ := mem_image.mp hv
    obtain ⟨⟨c,z⟩,hcz,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hx⟩ := mem_product.mp hax
    obtain ⟨hb,hy⟩ := mem_product.mp hby
    obtain ⟨hc,hz⟩ := mem_product.mp hcz
    have h : a + c + q * (x+z) = b + b + q * (y+y) := by
      simpa only [pack, Nat.mul_add, add_assoc, add_left_comm, add_comm] using heq
    obtain ⟨rfl,rfl⟩ := hfree a ha b hb c hc (by simpa using congrArg (· % q) h)
    have he := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (low ha)) (Nat.add_left_cancel h)
    exact congrArg pack (Prod.ext rfl (hAP hx hy hz he))
  apply ThreeAPFree.le_rothNumberNat S hs
  · intro n hn
    obtain ⟨⟨a,x⟩, hax, rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hx⟩ := mem_product.mp hax
    change a + q*x < q*m
    calc
      _ < q*(x+1) := by rw [Nat.mul_succ]; have := low ha; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.mp (hA hx))
  · rw [Finset.card_image_of_injOn inj, Finset.card_product, hcard]

/-- The two ternary digits `0` and `1` are progression-free modulo three. -/
theorem roth_ternary_digits (n : ℕ) : 2 * rothNumberNat n ≤ rothNumberNat (3*n) := by
  apply roth_modular_digits 3 (range 2) (by decide)
  decide

/-- Split off the first two thirds, then apply the same argument to the remainder. -/
theorem roth_ternary_split (k n : ℕ) :
    2^k * rothNumberNat (3^k*n) ≤
      (2^k-1) * rothNumberNat (2*(3^k*n)) + 2^k * rothNumberNat n := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := 3^k*n
    let s := 2^k
    change s * rothNumberNat m ≤
      (s-1)*rothNumberNat (2*m) + s*rothNumberNat n at ih
    have hs : 0 < s := by dsimp [s]; positivity
    have hadd := rothNumberNat_add_le (2*m) m
    rw [show 2*m+m=3*m by omega] at hadd
    have hter := roth_ternary_digits (2*m)
    rw [show 3*(2*m)=2*(3*m) by ring] at hter
    have h₁ := Nat.mul_le_mul_left (2*s) hadd
    have h₂ := Nat.mul_le_mul_left (s-1) hter
    have h₃ := Nat.mul_le_mul_left s hter
    have hlen : 3^(k+1)*n=3*m := by dsimp [m]; ring
    rw [hlen, pow_succ']
    change 2*s*rothNumberNat (3*m) ≤ (2*s-1)*rothNumberNat (2*(3*m)) +
      2*s*rothNumberNat n
    have hcoef : (s-1)+s = 2*s-1 := by omega
    rw [← hcoef, Nat.add_mul]
    nlinarith only [h₁,h₂,h₃,ih]

private theorem seven_digits (n : ℕ) : 3 * rothNumberNat n ≤ rothNumberNat (7*n) := by
  let D : Finset ℕ := {0,1,3}
  exact roth_modular_digits 7 D (by decide) (by decide) n

private theorem twentyfive_digits (n : ℕ) : 7 * rothNumberNat n ≤ rothNumberNat (25*n) := by
  let D : Finset ℕ := {0,2,6,7,9,13,15}
  exact roth_modular_digits 25 D (by decide) (by decide) n

private theorem thirtyseven_digits (n : ℕ) : 10 * rothNumberNat n ≤ rothNumberNat (37*n) := by
  let D : Finset ℕ := {0,4,6,7,9,15,16,19,20,27}
  exact roth_modular_digits 37 D (by decide) (by decide) n

private theorem split_three (a b c n : ℕ) : rothNumberNat ((a+b+c)*n) ≤
    rothNumberNat (a*n) + rothNumberNat (b*n) + rothNumberNat (c*n) := by
  simpa only [Nat.add_mul] using (rothNumberNat_add_le (a*n+b*n) (c*n)).trans
    (Nat.add_le_add_right (rothNumberNat_add_le (a*n) (b*n)) _)

/-- Three unequal intervals cover `391*n`; their three digit bounds have the common target `777*n`. -/
theorem roth_growth_777 (n : ℕ) : 15 * rothNumberNat (391*n) ≤ 14 * rothNumberNat (777*n) := by
  have h := split_three 259 111 21 n
  have h₁ := roth_ternary_digits (259*n)
  have h₂ := seven_digits (111*n)
  have h₃ := thirtyseven_digits (21*n)
  norm_num [← Nat.mul_assoc] at h h₁ h₂ h₃
  omega

/-- A shorter dilation with a smaller growth factor. -/
theorem roth_growth_525 (n : ℕ) : 42 * rothNumberNat (271*n) ≤ 41 * rothNumberNat (525*n) := by
  have h := split_three 175 75 21 n
  have h₁ := roth_ternary_digits (175*n)
  have h₂ := seven_digits (75*n)
  have h₃ := twentyfive_digits (21*n)
  norm_num [← Nat.mul_assoc] at h h₁ h₂ h₃
  omega

/-- Rounding only costs a fixed additive error, uniformly in the interval length. -/
theorem roth_growth_round {a b p q : ℕ} (hb : 0 < b)
    (h : ∀ n, p * rothNumberNat (b*n) ≤ q * rothNumberNat (a*n)) (N : ℕ) :
    p * rothNumberNat N ≤ q * rothNumberNat (a*N/b) + p * rothNumberNat b := by
  have h₁ := rothNumberNat_add_le (b*(N/b)) (N%b)
  rw [Nat.div_add_mod N b] at h₁
  have h₂ := rothNumberNat.monotone (Nat.mod_lt N hb).le
  have h₃ := h (N/b)
  have hscaled : a*(N/b) ≤ a*N/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    calc
      _ = a*(b*(N/b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le N b)
  have h₄ := Nat.mul_le_mul_left q (rothNumberNat.monotone hscaled)
  calc
    _ ≤ p*(rothNumberNat (b*(N/b))+rothNumberNat b) :=
      Nat.mul_le_mul_left _ (h₁.trans (Nat.add_le_add_left h₂ _))
    _ ≤ _ := by rw [Nat.mul_add]; omega

/-- Every constant strictly below the certified ratio holds at all large lengths. -/
theorem roth_growth_eventually {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (h : ∀ n, p * rothNumberNat (b*n) ≤ q * rothNumberNat (a*n))
    {c : ℝ} (hc : c < (p : ℝ)/q) :
    ∀ᶠ N : ℕ in atTop, c * rothNumberNat N ≤ rothNumberNat (a*N/b) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc' : 0 < (p : ℝ) - c*q := by have := (lt_div_iff₀ hq').mp hc; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((p : ℝ)*rothNumberNat b / (p-c*q))
  filter_upwards [rothNumber_tendsto.eventually (eventually_ge_atTop K)] with N hN
  have hKR : (K : ℝ) ≤ rothNumberNat N := by exact_mod_cast hN
  have hlarge := (div_lt_iff₀ hc').mp (hK.trans_le hKR)
  have hbound : (p : ℝ)*rothNumberNat N ≤ (q : ℝ)*rothNumberNat (a*N/b) + p*rothNumberNat b := by
    exact_mod_cast roth_growth_round hb h N
  apply (le_of_mul_le_mul_right · hq')
  nlinarith only [hlarge, hbound]

/-- The lower limit under doubling is at least `15/14`. -/
theorem roth_doubling_growth {c : ℝ} (hc : c < 15/14) :
    ∀ᶠ N : ℕ in atTop, c * rothNumberNat N ≤ rothNumberNat (2*N) := by
  filter_upwards [roth_growth_eventually (by decide) (by decide) roth_growth_777 hc] with N hN
  exact hN.trans (by exact_mod_cast rothNumberNat.monotone (by omega : 777*N/391 ≤ 2*N))

/-- The lower limit at the smaller dilation `525/271` is at least `42/41`. -/
theorem roth_shorter_growth {c : ℝ} (hc : c < 42/41) :
    ∀ᶠ N : ℕ in atTop, c * rothNumberNat N ≤ rothNumberNat (525*N/271) :=
  roth_growth_eventually (by decide) (by decide) roth_growth_525 hc

/-- Two outer copies and a shorter middle interval fit without mixed progressions. -/
theorem roth_three_clusters (a b : ℕ) (hba : b ≤ a) :
    2 * rothNumberNat a + rothNumberNat b ≤ rothNumberNat (5*a+2*b) := by
  obtain ⟨A,hA,cardA,freeA⟩ := rothNumberNat_spec a
  obtain ⟨B,hB,cardB,freeB⟩ := rothNumberNat_spec b
  let C := B.image (fun x => 2*a+x)
  let D := A.image (fun x => 4*a+2*b+x)
  let S := A ∪ C ∪ D
  have lowA {x} (hx : x ∈ A) := mem_range.mp (hA hx)
  have lowB {x} (hx : x ∈ B) := mem_range.mp (hB hx)
  have inC {x} (hx : x ∈ C) : 2*a ≤ x ∧ x < 2*a+b := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := lowB hy
    omega
  have inD {x} (hx : x ∈ D) : 4*a+2*b ≤ x ∧ x < 5*a+2*b := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := lowA hy
    omega
  have freeC : ThreeAPFree (C : Set ℕ) := by
    intro x hx y hy z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have he' := freeB hi hj hk (by omega)
    omega
  have freeD : ThreeAPFree (D : Set ℕ) := by
    intro x hx y hy z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have he' := freeA hi hj hk (by omega)
    omega
  have hs : ThreeAPFree (S : Set ℕ) := by
    intro x hx y hy z hz he
    have split {t} (ht : t ∈ S) : t ∈ A ∨ t ∈ C ∨ t ∈ D := by
      simpa only [S, mem_union, or_assoc] using ht
    rcases split hx with hx|hx|hx <;> rcases split hy with hy|hy|hy <;>
      rcases split hz with hz|hz|hz
    all_goals first
      | exact freeA hx hy hz he
      | exact freeC hx hy hz he
      | exact freeD hx hy hz he
      | first | have hx' := lowA hx | have hx' := inC hx | have hx' := inD hx
        first | have hy' := lowA hy | have hy' := inC hy | have hy' := inD hy
        first | have hz' := lowA hz | have hz' := inC hz | have hz' := inD hz
        omega
  apply ThreeAPFree.le_rothNumberNat S hs
  · intro x hx
    have hsplit : x ∈ A ∨ x ∈ C ∨ x ∈ D := by
      simpa only [S, mem_union, or_assoc] using hx
    rcases hsplit with hx|hx|hx
    · have := lowA hx; omega
    · have := inC hx; omega
    · exact (inD hx).2
  · have hd₁ : Disjoint A C := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have := lowA hx; have := inC hy; omega
    have hd₂ : Disjoint (A ∪ C) D := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have := inD hy
      rcases mem_union.mp hx with hx|hx
      · have := lowA hx; omega
      · have := inC hx; omega
    have cc := card_image_of_injective B (f := fun x => 2*a+x) (by intro x y h; exact Nat.add_left_cancel h)
    have cd := card_image_of_injective A (f := fun x => 4*a+2*b+x) (by intro x y h; exact Nat.add_left_cancel h)
    dsimp only [S]
    rw [card_union_of_disjoint hd₂, card_union_of_disjoint hd₁]
    change #A + #(B.image _) + #(A.image _) = 2*rothNumberNat a + rothNumberNat b
    rw [cc, cd, cardA, cardB]; omega

private theorem cover_equal_blocks (k n : ℕ) : rothNumberNat (k*n) ≤ k*rothNumberNat n := by
  induction k with
  | zero => simp [rothNumberNat_zero]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

/-- The dilations `(15*k+6)/(8*k+2)` decrease to `15/8`. Each forces a
uniform growth factor `(4*k+2)/(4*k+1)` apart from rounding the lengths. -/
theorem roth_cluster_growth (k n : ℕ) (hk : 0 < k) :
    (4*k+2) * rothNumberNat ((8*k+2)*n) ≤ (4*k+1) * rothNumberNat ((15*k+6)*n) := by
  let a := k*(3*n)
  let u := (5*k+2)*n
  let M := (15*k+6)*n
  have hlen : 3*u = M := by dsimp [u,M]; ring
  have hlen' : 5*a+2*(3*n) = M := by dsimp [a,M]; ring
  have h₁ := roth_ternary_digits u
  rw [hlen] at h₁
  have h₂ := roth_three_clusters a (3*n) (by dsimp [a]; exact Nat.le_mul_of_pos_left _ hk)
  rw [hlen'] at h₂
  have h₃ : rothNumberNat a ≤ k * rothNumberNat (3*n) := cover_equal_blocks k (3*n)
  have h₄ := rothNumberNat_add_le u a
  rw [show u+a=(8*k+2)*n by dsimp [u,a]; ring] at h₄
  change (4*k+2)*_ ≤ (4*k+1)*rothNumberNat M
  have g₁ := Nat.mul_le_mul_left (2*k+1) h₁
  have g₂ := Nat.mul_le_mul_left (2*k) h₂
  have g₃ := Nat.mul_le_mul_left 2 h₃
  have g₄ := Nat.mul_le_mul_left (4*k+2) h₄
  nlinarith only [g₁,g₂,g₃,g₄]

/-- In particular, the lower limit of `r(2N)/r(N)` is at least `10/9`. -/
theorem roth_doubling_cluster_growth {c : ℝ} (hc : c < 10/9) :
    ∀ᶠ N : ℕ in atTop, c * rothNumberNat N ≤ rothNumberNat (2*N) := by
  have h := roth_growth_eventually (b := 18) (a := 36) (p := 10) (q := 9)
    (by decide) (by decide) (fun n => roth_cluster_growth 2 n (by decide)) hc
  filter_upwards [h] with N hN
  exact hN.trans (by exact_mod_cast rothNumberNat.monotone (by omega : 36*N/18 ≤ 2*N))

/-- Every rational dilation strictly above `15/8` increases the Roth number by a
fixed positive fraction at every sufficiently large length. -/
theorem roth_strict_growth_above {A B : ℕ} (hB : 0 < B) (hab : 15*B < 8*A) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ N : ℕ in atTop, c*rothNumberNat N ≤ rothNumberNat (A*N/B) := by
  let k := 6*B+1
  have hk : 0 < k := by dsimp [k]; omega
  have hcompare : (15*k+6)*B ≤ A*(8*k+2) := by
    have hplus : 15*B+1 ≤ 8*A := by omega
    have h := Nat.mul_le_mul_right k hplus
    have hsize : 6*B ≤ k := by dsimp [k]; omega
    nlinarith only [h,hsize]
  have hden : (0 : ℝ) < (4*k+1 : ℕ) := by positivity
  have hratio : (1 : ℝ) < ((4*k+2 : ℕ) : ℝ)/(4*k+1 : ℕ) := by
    apply (lt_div_iff₀ hden).mpr
    push_cast; linarith
  obtain ⟨c,hc,hc'⟩ := exists_between hratio
  refine ⟨c,hc,?_⟩
  filter_upwards [roth_growth_eventually (by omega) (by omega) (fun n => roth_cluster_growth k n hk) hc'] with N hN
  have hd : 0 < 8*k+2 := by omega
  have hleft := Nat.mul_div_le ((15*k+6)*N) (8*k+2)
  have hmul : (((15*k+6)*N/(8*k+2))*B)*(8*k+2) ≤ (A*N)*(8*k+2) := by
    calc
      _ = B*((8*k+2)*((15*k+6)*N/(8*k+2))) := by ring
      _ ≤ B*((15*k+6)*N) := Nat.mul_le_mul_left B hleft
      _ = ((15*k+6)*B)*N := by ring
      _ ≤ (A*(8*k+2))*N := Nat.mul_le_mul_right N hcompare
      _ = _ := by ring
  have hlen := (Nat.le_div_iff_mul_le hB).mpr (Nat.le_of_mul_le_mul_right hmul hd)
  exact hN.trans (by exact_mod_cast rothNumberNat.monotone hlen)

/-- If exterior points `H` have no representation `2*y-x` from `A`, then a
translate of an extremal set supplies additional points for `A`. Thus a small
increase on extending the interval forces near-complete exterior coverage by
`2*A-A`, even after deletions that leave `A` near optimal. -/
theorem roth_exterior_holes (N u : ℕ) (A H : Finset ℕ)
    (hA : A ⊆ range N) (freeA : ThreeAPFree (A : Set ℕ))
    (hH : H ⊆ Ico (N+u) (N+2*u))
    (holes : ∀ p ∈ H, ∀ x ∈ A, ∀ y ∈ A, x+p ≠ y+y) :
    H.card * rothNumberNat N ≤ (N+u-1)*(rothNumberNat (N+2*u)-A.card) := by
  obtain ⟨D,hD,cardD,freeD⟩ := rothNumberNat_spec N
  let pairs := H ×ˢ D
  let offset (p : ℕ × ℕ) := p.1-p.2
  let offsets := Ico (u+1) (N+2*u)
  have lowA {x} (hx : x ∈ A) := mem_range.mp (hA hx)
  have lowD {x} (hx : x ∈ D) := mem_range.mp (hD hx)
  have high {x} (hx : x ∈ H) := mem_Ico.mp (hH hx)
  have omaps : (pairs : Set (ℕ × ℕ)).MapsTo offset offsets := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hx' := high hx
    have hy' := lowD hy
    apply mem_Ico.mpr
    change u+1 ≤ x-y ∧ x-y < N+2*u
    omega
  have fiberbound (t : ℕ) : #(pairs.filter fun p => offset p = t) ≤
      rothNumberNat (N+2*u)-A.card := by
    let F := pairs.filter fun p => offset p = t
    let B := F.image Prod.fst
    have info {x y} (hxy : (x,y) ∈ F) : x ∈ H ∧ y ∈ D ∧ x=t+y := by
      obtain ⟨hm,he⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      have hx' := high hx
      have hy' := lowD hy
      change x-y=t at he
      exact ⟨hx,hy,by omega⟩
    have inj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (F : Set (ℕ × ℕ)) := by
      rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' he
      obtain ⟨_,_,hab⟩ := info hxy
      obtain ⟨_,_,hab'⟩ := info hxy'
      change x=x' at he
      exact Prod.ext he (by omega)
    have blift {x} (hx : x ∈ B) : x ∈ H ∧ ∃ y ∈ D, x=t+y := by
      obtain ⟨⟨z,y⟩,hzy,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,hy,he⟩ := info hzy
      exact ⟨hz,y,hy,he⟩
    have boundB {x} (hx : x ∈ B) := high (blift hx).1
    have freeB : ThreeAPFree (B : Set ℕ) := by
      intro x hx y hy z hz he
      obtain ⟨_,i,hi,ex⟩ := blift hx
      obtain ⟨_,j,hj,ey⟩ := blift hy
      obtain ⟨_,k,hk,ez⟩ := blift hz
      have := freeD hi hj hk (by omega)
      omega
    have disjoint : Disjoint A B := by
      apply disjoint_left.mpr
      intro x hx hy
      have := lowA hx; have := boundB hy; omega
    have free : ThreeAPFree ((A ∪ B : Finset ℕ) : Set ℕ) := by
      intro x hx y hy z hz he
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
        rcases mem_union.mp hz with hz|hz
      · exact freeA hx hy hz he
      · exact False.elim (holes _ (blift hz).1 _ hx _ hy he)
      · have := lowA hx; have := boundB hy; have := lowA hz; omega
      · have := lowA hx; have := boundB hy; have := boundB hz; omega
      · exact False.elim (holes _ (blift hx).1 _ hz _ hy (by omega))
      · have := boundB hx; have := lowA hy; have := boundB hz; omega
      · have := boundB hx; have := boundB hy; have := lowA hz; omega
      · exact freeB hx hy hz he
    have hsize := ThreeAPFree.le_rothNumberNat (n := N+2*u) (A ∪ B) free (by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · have := lowA hx; omega
      · exact (boundB hx).2) (card_union_of_disjoint disjoint)
    have hc : B.card = F.card := card_image_of_injOn inj
    change F.card ≤ _
    omega
  calc
    _ = pairs.card := by simp [pairs, cardD]
    _ = _ := card_eq_sum_card_fiberwise omaps
    _ ≤ ∑ _t ∈ offsets, (rothNumberNat (N+2*u)-A.card) := sum_le_sum (fun t _ => fiberbound t)
    _ = _ := by simp [offsets, show N+2*u-(u+1)=N+u-1 by omega]

end Erdos142Partial
