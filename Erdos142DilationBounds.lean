import Erdos142GeneralPacking

/-! # Quantitative lower bounds for the relative growth under doubling

For any progression length at least three, compare an extremal set of length
54n with unions of two extremal sets inside an interval of length 108n. A small
difference between the two cardinalities bounds several increments at shorter
lengths. Rounding subdivisions to their nearest integer preserves the finite
certificate, giving a doubling ratio of at least 160/137 at every length.
-/

namespace Erdos142General

open Filter

/-- A finite family of complementary splits and two-interval packings
forces a quantitative increase between scales 54 and 108. -/
private theorem doubling_certificate (R : ℕ → ℕ) (mono : Monotone R)
    (split : ∀ i j, i+j=54 → R 54 ≤ R i+R j)
    (pack : ∀ i j, j ≤ i → R i+R j ≤ R (i+i+j)) : 160*R 54 ≤ 137*R 108 := by
  let D := R 108 - R 54
  have hD : R 54 + D = R 108 := Nat.add_sub_of_le (mono (by decide : 54 ≤ 108))
  -- The pieces at complementary lengths account for R 54. Enlarging just one
  -- piece until the pair fits inside 108 costs at most D.
  have increment (i u : ℕ) (hi : i ≤ 54)
      (hfit : u+(54-i)+max u (54-i) ≤ 108) : R u ≤ R i + D := by
    have hs := split i (54-i) (Nat.add_sub_of_le hi)
    have hp : R u + R (54-i) ≤ R 108 := by
      rcases le_total (54-i) u with h | h
      · rw [max_eq_left h] at hfit
        exact (pack u (54-i) h).trans (mono (by omega))
      · rw [max_eq_right h] at hfit
        have hh := (pack (54-i) u h).trans (mono (show 54-i+(54-i)+u ≤ 108 by omega))
        simpa only [Nat.add_comm] using hh
    omega
  have twice (i : ℕ) (hi : i ≤ 18) : R (2*i) ≤ R i + D :=
    increment _ _ (by omega) (by omega)
  have shifted (i : ℕ) (hl : 9 ≤ i) (hr : i ≤ 18) : R (27+i) ≤ R i + 2*D := by
    have h := increment (2*i) (27+i) (by omega) (by omega)
    have hs := twice i hr
    omega
  have chain (j : ℕ) (hl : 9 ≤ j) (hr : j ≤ 11) : R 14 + R j ≤ R (j+1) + 2*D := by
    have hp := pack 14 j (by omega)
    have hs := shifted (j+1) (by omega) (by omega)
    rw [show 14+14+j=27+(j+1) by omega] at hp
    exact hp.trans hs
  have h12 := (pack 12 12 (by decide)).trans (shifted 9 (by decide) (by decide))
  have h13 := (pack 13 13 (by decide)).trans (shifted 12 (by decide) (by decide))
  have h9 := chain 9 (by decide) (by decide)
  have h10 := chain 10 (by decide) (by decide)
  have h11 := chain 11 (by decide) (by decide)
  have h54 := split 28 26 (by decide)
  have h28 := twice 14 (by decide)
  have h26 := twice 13 (by decide)
  have h36 := pack 12 12 (by decide)
  have h108 := pack 36 36 (by decide)
  norm_num only at h12 h13 h9 h10 h11 h54 h28 h26 h36 h108
  change 160*R 54 ≤ 137*R 108
  omega

/-- Two copies of lengths n and 2n fit inside 4n if k is at least four. -/
theorem doubling_three_halves {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    3*r k (2*n) ≤ 2*r k (4*n) := by
  have hh := r_pack (k := k) (by omega) n (2*n) n le_rfl
    (Nat.mul_le_mul_right n (show 2 ≤ k-2 by omega))
  have hs := r_add_le k n n (by omega)
  rw [show n+n=2*n by omega] at hs
  rw [show n+2*n+n=4*n by omega] at hh
  omega

/-- The lower doubling ratio is at least 3/2 when k ≥ 4, with an explicit
rounding correction applying even to the smallest interval lengths. -/
theorem doubling_three_halves_all {k : ℕ} (hk : 4 ≤ k) (N : ℕ) :
    3*r k N ≤ 2*r k (2*N)+3*r k (N%2) := by
  have hs := r_add_le k (2*(N/2)) (N%2) (by omega)
  rw [Nat.div_add_mod] at hs
  have h := doubling_three_halves hk (N/2)
  have hm := r_mono k (show 4*(N/2) ≤ 2*N by omega)
  omega

open Finset

/-- A gap g stops every progression of step at most g from crossing between
the two pieces. If the entire span is short enough, larger steps cannot occur. -/
theorem pack_of_gap {k : ℕ} (hk : 3 ≤ k) (u v g : ℕ)
    (hfit : u+v+g ≤ (k-1)*(g+1) ∨ (u ≤ g+1 ∧ v ≤ (k-2)*(g+1))) : r k u+r k v ≤ r k (u+v+g) := by
  obtain ⟨A,hA,ha,cardA⟩ := r_spec (by omega : 0 < k) u
  obtain ⟨B,hB,hb,cardB⟩ := r_spec (by omega : 0 < k) v
  let C := B.image (fun x => u+g+x)
  have low {x} (hx : x ∈ A) : x < u := mem_range.mp (hA hx)
  have high {x} (hx : x ∈ C) : u+g ≤ x ∧ x < u+g+v := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hB ht)
    omega
  have hbound : A ∪ C ⊆ range (u+v+g) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_range.mpr (by have := low hx; omega)
    · exact mem_range.mpr (by have := high hx; omega)
  have hfree : APFree k (A ∪ C) := by
    intro a d h
    have last := mem_range.mp (hbound (h (k-1) (by omega)))
    by_cases start : a < u
    · have step : d ≤ g := by
        by_contra! hbig
        rcases hfit with hspan | ⟨hu,hv⟩
        · have he := Nat.mul_le_mul_left (k-1) (show g+1 ≤ d by omega)
          omega
        · have first : u+g ≤ a+d := by
            rcases mem_union.mp (h 1 (by omega)) with hl | hr
            · have := low hl; simp at this; omega
            · simpa using (high hr).1
          have he := Nat.mul_le_mul_left (k-2) (show g+1 ≤ d by omega)
          rw [show k-1=(k-2)+1 by omega,Nat.succ_mul] at last
          omega
      apply ha a d
      intro j hj
      induction j with
      | zero =>
        rcases mem_union.mp (h 0 (by omega)) with hl | hr
        · exact hl
        · have := high hr; simp at this; omega
      | succ j ih =>
        rcases mem_union.mp (h (j+1) hj) with hl | hr
        · exact hl
        · have := low (ih (by omega))
          have hh := high hr
          rw [Nat.succ_mul] at hh
          omega
    · have ar : u+g ≤ a := by
        rcases mem_union.mp (h 0 (by omega)) with hl | hr
        · have := low hl; simp at this; omega
        · simpa using (high hr).1
      apply hb (a-(u+g)) d
      intro j hj
      rcases mem_union.mp (h j hj) with hl | hr
      · have := low hl; omega
      · obtain ⟨t,ht,he⟩ := mem_image.mp hr
        rwa [show a-(u+g)+j*d=t by omega]
  have hdisj : Disjoint A C := disjoint_left.mpr (fun _ hl hr => by
    have := low hl; have := high hr; omega)
  have hcard : C.card = B.card := card_image_of_injective _ (f := fun x => u+g+x)
    (fun _ _ h => Nat.add_left_cancel h)
  simpa only [card_union_of_disjoint hdisj,hcard,cardA,cardB] using le_r hbound hfree

/-- If all potential crossing steps have too large a span, the two extremizers
can be combined in one interval. -/
theorem pack_of_span {k : ℕ} (hk : 3 ≤ k) (u v g : ℕ)
    (hspan : u+v+g ≤ (k-1)*(g+1)) : r k u+r k v ≤ r k (u+v+g) :=
  pack_of_gap hk u v g (Or.inl hspan)

/-- Every integer interval length enjoys the doubling estimate, without an
additive error. Rounding each of the 54 subdivisions to its nearest integer
preserves both the complementary splits and the required two-piece packings. -/
theorem doubling_160_137_exact {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    160*r k N ≤ 137*r k (2*N) := by
  let round54 (x : ℕ) := (2*x+54)/108
  let T (j : ℕ) := round54 (j*N)
  have h54 : T 54=N := by dsimp [T,round54]; omega
  have h108 : T 108=2*N := by dsimp [T,round54]; omega
  have mono : Monotone T := fun _ _ h => Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N h)) 54)
  have hsplit (i j : ℕ) (h : i+j=54) : r k (T 54) ≤ r k (T i)+r k (T j) := by
    have hh : i*N+j*N=54*N := by rw [← Nat.add_mul,h]
    have hn : N ≤ T i+T j := by dsimp [T,round54]; omega
    rw [h54]
    exact (r_mono k hn).trans (r_add_le k _ _ (by omega))
  have hpack (i j : ℕ) (h : j ≤ i) : r k (T i)+r k (T j) ≤ r k (T (i+i+j)) := by
    have hj := mono h
    by_cases hz : T i=0
    · have h0 : r k 0=0 := by
        obtain ⟨S,hS,_,hc⟩ := r_spec (by omega : 0<k) 0
        have he : S=∅ := Finset.subset_empty.mp (by simpa using hS)
        simpa only [he,Finset.card_empty] using hc.symm
      rw [hz,show T j=0 by omega,h0]
      omega
    have hh : T i ≤ (k-2)*(T i-1+1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hp := pack_of_gap hk (T j) (T i) (T i-1) (Or.inr ⟨by omega,hh⟩)
    have hlen : T j+T i+(T i-1) ≤ T (i+i+j) := by
      simp only [T,round54,Nat.add_mul]
      omega
    simpa only [Nat.add_comm] using hp.trans (r_mono k hlen)
  simpa only [h54,h108] using doubling_certificate (fun i => r k (T i)) ((r_mono k).comp mono) hsplit hpack

/-- An integer-scale form of the doubling inequality. -/
theorem doubling_160_137 {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    160*r k (54*n) ≤ 137*r k (108*n) := by
  simpa only [← Nat.mul_assoc] using doubling_160_137_exact hk (54*n)

/-- A form that allows the remainder from tiling by blocks of length 54. -/
theorem doubling_160_137_all {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    160*r k N ≤ 137*r k (2*N) + 160*r k (N % 54) :=
  (doubling_160_137_exact hk N).trans (Nat.le_add_right _ _)

/-- The lower limit of the doubling ratio is at least 160/137 for every k ≥ 3. -/
theorem doubling_eventually_160_137 {k : ℕ} (hk : 3 ≤ k) {c : ℝ}
    (hc : c < 160/137) : ∀ᶠ N : ℕ in atTop, c*r k N ≤ r k (2*N) := by
  apply Filter.Eventually.of_forall
  intro N
  have hs : (160:ℝ)*r k N ≤ 137*r k (2*N) := by exact_mod_cast doubling_160_137_exact hk N
  have hh := mul_le_mul_of_nonneg_right hc.le (show 0 ≤ (r k N:ℝ) by positivity)
  linarith

/-- At all integer lengths, including odd lengths, the doubling ratio is at
least three halves whenever the progression length is at least four. -/
theorem doubling_three_halves_exact {k : ℕ} (hk : 4 ≤ k) (N : ℕ) :
    3*r k N ≤ 2*r k (2*N) := by
  let u := (N+1)/2
  let g := N/2
  have hv : N ≤ (k-2)*(g+1) :=
    (show N ≤ 2*(g+1) by dsimp [g]; omega).trans
      (Nat.mul_le_mul_right (g+1) (by omega))
  have hp := pack_of_gap (k := k) (by omega) u N g (Or.inr ⟨by dsimp [u,g]; omega,hv⟩)
  rw [show u+N+g=2*N by dsimp [u,g]; omega] at hp
  have hs := (r_mono k (show N ≤ u+u by dsimp [u]; omega)).trans (r_add_le k u u (by omega))
  omega

/-- The additive defect of any split is bounded by the extremal number of a
single gap, with no rounding term. -/
theorem split_gap_bound {k : ℕ} (hk : 3 ≤ k) (u v : ℕ) :
    r k u+r k v ≤ r k (u+v)+r k ((u+v)/(k-1)) := by
  let g := (u+v)/(k-1)
  change r k u+r k v ≤ r k (u+v)+r k g
  by_cases hu : g ≤ u
  · have hw : u-g+v+g=u+v := by omega
    have hlen : u-g+v+g ≤ (k-1)*(g+1) := by
      rw [hw,Nat.mul_add,Nat.mul_one]
      have := Nat.mod_lt (u+v) (show 0 < k-1 by omega)
      have := Nat.div_add_mod (u+v) (k-1)
      dsimp [g]
      omega
    have hp := pack_of_span hk (u-g) v g hlen
    rw [hw] at hp
    have hs := r_add_le k (u-g) g (by omega)
    rw [Nat.sub_add_cancel hu] at hs
    omega
  · have := r_mono k (show u ≤ g by omega)
    have := r_mono k (show v ≤ u+v by omega)
    omega

/-- Up to k/2 copies of an extremizer of length g can be separated by gaps
of length g inside an interval of length (2m−1)g. -/
theorem pack_equal_gaps {k : ℕ} (hk : 3 ≤ k) (m g : ℕ) (hm : 0 < m) (hkm : 2*m ≤ k) :
    m*r k g ≤ r k ((2*m-1)*g) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m; simp
    have prev := ih (by omega) (by omega)
    have he : (2*m-1)*g+g+g=(2*(m+1)-1)*g := by
      rw [show 2*(m+1)-1=(2*m-1)+1+1 by omega,Nat.add_mul,Nat.add_mul,one_mul]
    have hs : (2*m-1)*g+g+g ≤ (k-1)*(g+1) := by
      rw [he]
      exact (Nat.mul_le_mul_right g (show 2*(m+1)-1 ≤ k-1 by omega)).trans
        (Nat.mul_le_mul_left _ (by omega))
    have hp := pack_of_span hk ((2*m-1)*g) g g hs
    rw [he] at hp
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right prev _).trans hp

/-- The extremal number is approximately additive at all integer scales, with
a relative error of order 1/k independent of how the interval is split. -/
theorem split_relative_bound {k : ℕ} (hk : 3 ≤ k) (u v : ℕ) :
    (k/2)*(r k u+r k v) ≤ (k/2+1)*r k (u+v) := by
  let m := k/2
  let g := (u+v)/(k-1)
  have hmg := pack_equal_gaps hk m g (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hlen : (2*m-1)*g ≤ u+v := by
    exact (Nat.mul_le_mul_right g (show 2*m-1 ≤ k-1 by dsimp [m]; omega)).trans
      (Nat.mul_div_le _ _)
  have hp := hmg.trans (r_mono k hlen)
  have hs := Nat.mul_le_mul_left m (split_gap_bound hk u v)
  change m*(r k u+r k v) ≤ (m+1)*r k (u+v)
  change m*(r k u+r k v) ≤ m*(r k (u+v)+r k g) at hs
  rw [Nat.mul_add m (r k (u+v)) (r k g)] at hs
  rw [Nat.add_mul,one_mul]
  exact hs.trans (Nat.add_le_add_left hp _)

/-- At every integer scale the doubling ratio is at least 2m/(m+1), where
m is the integer part of k/2. In particular the ratio approaches two uniformly
in the interval length as the forbidden progression length increases. -/
theorem doubling_relative_bound {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (2*(k/2))*r k N ≤ (k/2+1)*r k (2*N) := by
  have hs := split_relative_bound hk N N
  rw [← two_mul,← two_mul] at hs
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs

/-- Tiling by q equal intervals loses at most q−1 copies of a single gap
in the largest interval. -/
theorem multiple_gap_bound {k : ℕ} (hk : 3 ≤ k) (q n : ℕ) (hq : 0 < q) :
    q*r k n ≤ r k (q*n)+(q-1)*r k ((q*n)/(k-1)) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hz : q=0
    · subst q; simp
    have hp := ih (by omega)
    have hs := split_gap_bound hk (q*n) n
    rw [← Nat.succ_mul] at hs
    have hm := r_mono k (Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ q)) :
      q*n/(k-1) ≤ (q+1)*n/(k-1))
    have hmul := Nat.mul_le_mul_left (q-1) hm
    have hq' : q-1+1=q := by omega
    rw [Nat.succ_mul q (r k n),Nat.succ_sub_one]
    calc
      q*r k n + r k n ≤ (r k (q*n)+r k n)+(q-1)*r k ((q*n)/(k-1)) := by omega
      _ ≤ (r k ((q+1)*n)+r k ((q+1)*n/(k-1)))+(q-1)*r k ((q+1)*n/(k-1)) :=
        Nat.add_le_add hs hmul
      _ = _ := by
        have regroup (z : ℕ) : z+(q-1)*z=q*z := by
          calc _ = (q-1+1)*z := by rw [Nat.add_mul,one_mul,Nat.add_comm]
               _ = _ := by rw [hq']
        rw [Nat.add_assoc,regroup]

private theorem r_multiple_upper {k : ℕ} (hk : 3 ≤ k) (q n : ℕ) (hq : 0 < q) :
    r k (q*n) ≤ q*r k n := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : q=0
    · subst q; simp
    have hh := r_add_le k (q*n) n (by omega)
    rw [Nat.succ_mul,Nat.succ_mul]
    exact hh.trans (Nat.add_le_add_right (ih (by omega)) _)

/-- Relative to q copies of a length-n interval, the loss in an interval of
length qn is at most (q−1)/floor(k/2) times its total extremal cardinality. -/
theorem multiple_relative_bound {k : ℕ} (hk : 3 ≤ k) (q n : ℕ) (hq : 0 < q) :
    ((k/2)*q)*r k n ≤ (k/2+(q-1))*r k (q*n) := by
  let m := k/2
  let g := q*n/(k-1)
  have hp := pack_equal_gaps hk m g (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hs : (2*m-1)*g ≤ q*n :=
    (Nat.mul_le_mul_right g (show 2*m-1 ≤ k-1 by dsimp [m]; omega)).trans (Nat.mul_div_le _ _)
  have hg := hp.trans (r_mono k hs)
  have hgap := Nat.mul_le_mul_left m (multiple_gap_bound hk q n hq)
  change m*(q*r k n) ≤ m*(r k (q*n)+(q-1)*r k g) at hgap
  change m*q*r k n ≤ (m+(q-1))*r k (q*n)
  have hmul := Nat.mul_le_mul_left (q-1) hg
  calc
    _ = m*(q*r k n) := Nat.mul_assoc _ _ _
    _ ≤ _ := hgap
    _ = m*r k (q*n)+(q-1)*(m*r k g) := by ring
    _ ≤ m*r k (q*n)+(q-1)*r k (q*n) := Nat.add_le_add_left hmul _
    _ = _ := by ring

/-- Rational dilations on a common integer grid have a two-sided comparison
whose relative errors tend to zero as k increases, uniformly in n. -/
theorem rational_dilation_grid {k : ℕ} (hk : 3 ≤ k) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ((k/2)*a)*r k (b*n) ≤ b*(k/2+(a-1))*r k (a*n) ∧
    ((k/2)*b)*r k (a*n) ≤ a*(k/2+(b-1))*r k (b*n) := by
  have side (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
      ((k/2)*x)*r k (y*n) ≤ y*(k/2+(x-1))*r k (x*n) := by
    calc
      _ ≤ ((k/2)*x)*(y*r k n) := Nat.mul_le_mul_left _ (r_multiple_upper hk y n hy)
      _ = y*(((k/2)*x)*r k n) := by ring
      _ ≤ y*((k/2+(x-1))*r k (x*n)) := Nat.mul_le_mul_left _ (multiple_relative_bound hk x n hx)
      _ = _ := by ring
  exact ⟨side a b ha hb,side b a hb ha⟩

/-- The rational-dilation comparison for unrestricted integer lengths. The
additive errors involve only intervals of lengths at most b and a. -/
theorem rational_dilation_all {k : ℕ} (hk : 3 ≤ k) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ((k/2)*a)*r k N ≤ b*(k/2+(a-1))*r k (a*N/b)+((k/2)*a)*r k (N%b) ∧
    ((k/2)*b)*r k (a*N/b) ≤ a*(k/2+(b-1))*r k N+((k/2)*b)*r k a := by
  obtain ⟨hl,hu⟩ := rational_dilation_grid hk ha hb (N/b)
  have hsplit := r_add_le k (b*(N/b)) (N%b) (by omega)
  rw [Nat.div_add_mod N b] at hsplit
  have hN := Nat.mul_div_le N b
  have hlow : a*(N/b) ≤ a*N/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    calc _ = a*(b*(N/b)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hN
  have hhi : a*N/b ≤ a*(N/b)+a := by
    have he : N ≤ b*(N/b+1) := by
      rw [Nat.mul_add,Nat.mul_one]; have := Nat.div_add_mod N b; have := Nat.mod_lt N hb; omega
    calc _ ≤ a*(b*(N/b+1))/b := Nat.div_le_div_right (Nat.mul_le_mul_left a he)
         _ = _ := by rw [show a*(b*(N/b+1))=a*(N/b+1)*b by ring,Nat.mul_div_cancel _ hb]; ring
  have hsum := (r_mono k hhi).trans (r_add_le k _ _ (by omega))
  constructor
  · calc
      _ ≤ ((k/2)*a)*(r k (b*(N/b))+r k (N%b)) := Nat.mul_le_mul_left _ hsplit
      _ = _ := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_right (hl.trans (Nat.mul_le_mul_left _ (r_mono k hlow))) _
  · calc
      _ ≤ ((k/2)*b)*(r k (a*(N/b))+r k a) := Nat.mul_le_mul_left _ hsum
      _ = _ := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_right (hu.trans (Nat.mul_le_mul_left _ (r_mono k hN))) _

/-- On the whole interval [0,N], the departure from the line through its two
endpoints is bounded by the extremal number of one gap at scale 2N. -/
theorem linear_profile_gap {k : ℕ} (hk : 3 ≤ k) {u N : ℕ} (hu : u ≤ N) :
    |(N:ℝ)*r k u-(u:ℝ)*r k N| ≤ (N:ℝ)*r k (2*N/(k-1)) := by
  classical
  let f (i : ℕ) := (r k i : ℝ)
  let H := f (2*N/(k-1))
  let D (i : ℕ) := (N:ℝ)*f i-(i:ℝ)*f N
  have defect (i j : ℕ) (hij : i+j ≤ 2*N) :
      0 ≤ f i+f j-f (i+j) ∧ f i+f j-f (i+j) ≤ H := by
    have hlow := r_add_le k i j (by omega)
    have hhi := split_gap_bound hk i j
    have hg := r_mono k (Nat.div_le_div_right hij : (i+j)/(k-1) ≤ 2*N/(k-1))
    have h1 : f (i+j) ≤ f i+f j := by dsimp [f]; exact_mod_cast hlow
    have h2 : f i+f j ≤ f (i+j)+H := by dsimp [f,H]; exact_mod_cast (by omega :
      r k i+r k j ≤ r k (i+j)+r k (2*N/(k-1)))
    constructor <;> linarith
  have step (i : ℕ) (hi : i ≤ N) : ∃ t ≤ N, |2*D i-D t| ≤ (N:ℝ)*H := by
    have hh := defect i i (by omega)
    by_cases h : i+i ≤ N
    · refine ⟨i+i,h,?_⟩
      have he : 2*D i-D (i+i)=(N:ℝ)*(f i+f i-f (i+i)) := by simp only [D,Nat.cast_add]; ring
      rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ N),abs_of_nonneg hh.1]
      exact mul_le_mul_of_nonneg_left hh.2 (by positivity)
    · let t := i+i-N
      have ht : N+t=i+i := Nat.add_sub_of_le (by omega)
      have hcast : (N:ℝ)+(t:ℝ)=(i:ℝ)+(i:ℝ) := by exact_mod_cast ht
      have hs := defect N t (by omega)
      rw [ht] at hs
      have bd : |f i+f i-f N-f t| ≤ H := by apply abs_le.mpr; constructor <;> linarith [hs.1,hs.2,hh.1,hh.2]
      refine ⟨t,by dsimp [t]; omega,?_⟩
      have he : 2*D i-D t=(N:ℝ)*(f i+f i-f N-f t) := by
        dsimp only [D]
        linear_combination (f N)*hcast
      rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ N)]
      exact mul_le_mul_of_nonneg_left bd (by positivity)
  obtain ⟨i,hi,hmax⟩ := (range (N+1)).exists_max_image (fun z => |D z|) (by simp)
  obtain ⟨t,ht,he⟩ := step i (by have := mem_range.mp hi; omega)
  have htmax := hmax t (mem_range.mpr (show t < N+1 by omega))
  have humax := hmax u (mem_range.mpr (show u < N+1 by omega))
  have htri : |2*D i| ≤ |2*D i-D t|+|D t| := by
    simpa only [sub_add_cancel] using abs_add_le (2*D i-D t) (D t)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
  change |D u| ≤ (N:ℝ)*H
  linarith

/-- At every pair of integer lengths the relative error in linear scaling is
at most 2/floor(k/2) times the larger interval's cardinality. -/
theorem linear_profile_relative {k : ℕ} (hk : 3 ≤ k) {u N : ℕ} (hu : u ≤ N) :
    ((k/2 : ℕ):ℝ)*|(N:ℝ)*r k u-(u:ℝ)*r k N| ≤ 2*(N:ℝ)*r k N := by
  let m := k/2
  let g := 2*N/(k-1)
  have hp := pack_equal_gaps hk m g (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hs : (2*m-1)*g ≤ 2*N :=
    (Nat.mul_le_mul_right g (show 2*m-1 ≤ k-1 by dsimp [m]; omega)).trans (Nat.mul_div_le _ _)
  have h := r_add_le k N N (by omega)
  rw [← two_mul,← two_mul] at h
  have hsize : (m:ℝ)*r k g ≤ 2*r k N := by exact_mod_cast (hp.trans ((r_mono k hs).trans h))
  have hg := mul_le_mul_of_nonneg_left (linear_profile_gap hk hu) (by positivity : 0 ≤ (m:ℝ))
  change (m:ℝ)*_ ≤ _
  calc
    _ ≤ (m:ℝ)*((N:ℝ)*r k g) := hg
    _ = (N:ℝ)*((m:ℝ)*r k g) := by ring
    _ ≤ (N:ℝ)*(2*r k N) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by ring

/-- Uniform bounds on the doubling deficits alone bound the error in linear
interpolation at every site of the interval. -/
theorem linear_profile_of_doubling_deficit {k : ℕ} (hk : 0<k) {N u H : ℕ} (hu : u≤N)
    (h : ∀ v ≤ N, 2*r k v ≤ r k (2*v)+H) :
    |(N:ℝ)*r k u-(u:ℝ)*r k N| ≤ (N:ℝ)*H := by
  classical
  let D (i : ℕ) := (N:ℝ)*r k i-(i:ℝ)*r k N
  have step (i : ℕ) (hi : i≤N) : ∃ t ≤ N, 2*D i ≤ D t+(N:ℝ)*H := by
    have hdouble : (2:ℝ)*r k i ≤ r k (2*i)+H := by exact_mod_cast h i hi
    by_cases hl : 2*i≤N
    · refine ⟨2*i,hl,?_⟩
      have hh := mul_le_mul_of_nonneg_left hdouble (by positivity : (0:ℝ)≤N)
      dsimp [D]; push_cast; linarith
    · let t := 2*i-N
      have ht : N+t=2*i := Nat.add_sub_of_le (by omega)
      have hsplit := r_add_le k N t hk
      rw [ht] at hsplit
      have hboth : (2:ℝ)*r k i ≤ r k N+r k t+H := hdouble.trans (by exact_mod_cast Nat.add_le_add_right hsplit H)
      have hN := mul_le_mul_of_nonneg_left hboth (by positivity : (0:ℝ)≤N)
      have hcast : (N:ℝ)+(t:ℝ)=2*(i:ℝ) := by exact_mod_cast ht
      have he := congrArg (fun x : ℝ => x*(r k N:ℝ)) hcast
      refine ⟨t,by dsimp [t]; omega,?_⟩
      dsimp [D]; linarith
  obtain ⟨i,hi,hmax⟩ := (range (N+1)).exists_max_image D (by simp)
  obtain ⟨t,ht,he⟩ := step i (by have := mem_range.mp hi; omega)
  have hbt := hmax t (mem_range.mpr (show t<N+1 by omega))
  have upper (v : ℕ) (hv : v≤N) : D v ≤ (N:ℝ)*H := by
    have := hmax v (mem_range.mpr (show v<N+1 by omega)); linarith
  have hs := r_add_le k u (N-u) hk
  rw [Nat.add_sub_of_le hu] at hs
  have hs' : (r k N:ℝ) ≤ r k u+r k (N-u) := by exact_mod_cast hs
  have hh := mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ)≤N)
  have hup := upper (N-u) (Nat.sub_le _ _)
  have hcast : ((N-u:ℕ):ℝ)=(N:ℝ)-u := Nat.cast_sub hu
  change |D u| ≤ (N:ℝ)*H
  apply abs_le.mpr
  refine ⟨?_,upper u hu⟩
  dsimp only [D] at hup ⊢
  rw [hcast] at hup
  linarith

end Erdos142General
