import Erdos142FoldTransfer
import Erdos142DilationBounds

/-! Ordinary midpoint equations under repeated doubling modulo q. -/

namespace Erdos142General.Folds

open Finset
variable {q : ℕ} [NeZero q]

/-- Representatives of successive powers of the doubling map. -/
def digitRotate (i : ℕ) (x : ZMod q) : ℕ := ((2:ZMod q)^i*x).val

omit [NeZero q] in
private theorem rotate_zero (x : ZMod q) : digitRotate 0 x=x.val := by simp [digitRotate]
omit [NeZero q] in
private theorem rotate_succ (i : ℕ) (x : ZMod q) :
    digitRotate (i+1) x=digitRotate i (2*x) := by simp [digitRotate,pow_succ,mul_assoc]

private theorem sum_val (x y : ZMod q) :
    (x+y).val=if x.val+y.val<q then x.val+y.val else x.val+y.val-q := by
  rw [ZMod.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : q≤x.val+y.val)]
    exact Nat.mod_eq_of_lt (by have := x.val_lt; have := y.val_lt; omega)

private theorem alternatives {a b c : ZMod q} (h : a+c=b+b) :
    a.val+c.val=2*b.val ∨ a.val+c.val=2*b.val+q ∨ a.val+c.val+q=2*b.val := by
  have hh := congrArg ZMod.val h
  rw [sum_val,sum_val] at hh
  split_ifs at hh <;> omega

private theorem val_twice (x : ZMod q) :
    (2*x).val=if 2*x.val<q then 2*x.val else 2*x.val-q := by
  simpa [two_mul] using sum_val x x

/-- If the midpoint lies in the lower half and its triples stay wrapped, its
ordinary representative doubles without crossing the cut. -/
private theorem positive_end (B : ℕ) {a b c : ZMod q} (h : a+c=b+b)
    (lower : 2*b.val≤a.val+c.val)
    (none : ∀ i<B, digitRotate i a+digitRotate i c≠2*digitRotate i b) :
    2^B*b.val<q := by
  induction B generalizing a b c with
  | zero => simpa using b.val_lt
  | succ B ih =>
    have ne := none 0 (by omega)
    simp only [rotate_zero] at ne
    have hp : a.val+c.val=2*b.val+q := by
      have := alternatives h
      have := NeZero.pos q
      omega
    have low : 2*b.val<q := by have := a.val_lt; have := c.val_lt; omega
    have by2 : (2*b).val=2*b.val := by rw [val_twice,ite_eq_left low]
    have h' : 2*a+2*c=2*b+2*b := by rw [← mul_add,← mul_add,h]
    have lower' : 2*(2*b).val≤(2*a).val+(2*c).val := by
      rw [by2,val_twice,val_twice]
      split_ifs <;> omega
    have n' : ∀ i<B, digitRotate i (2*a)+digitRotate i (2*c)≠2*digitRotate i (2*b) := by
      intro i hi
      simpa only [rotate_succ] using none (i+1) (by omega)
    have out := ih h' lower' n'
    simpa only [by2,pow_succ,Nat.mul_assoc] using out

private theorem negative_end (B : ℕ) {a b c : ZMod q} (h : a+c=b+b)
    (upper : a.val+c.val≤2*b.val)
    (none : ∀ i<B, digitRotate i a+digitRotate i c≠2*digitRotate i b) :
    2^B*(q-b.val)≤q := by
  induction B generalizing a b c with
  | zero => simp
  | succ B ih =>
    have ne := none 0 (by omega)
    simp only [rotate_zero] at ne
    have hn : a.val+c.val+q=2*b.val := by
      have := alternatives h
      have := NeZero.pos q
      omega
    have by2 : (2*b).val=2*b.val-q := by rw [val_twice,ite_eq_right (by omega)]
    have h' : 2*a+2*c=2*b+2*b := by rw [← mul_add,← mul_add,h]
    have upper' : (2*a).val+(2*c).val≤2*(2*b).val := by
      rw [by2,val_twice,val_twice]
      split_ifs <;> omega
    have n' : ∀ i<B, digitRotate i (2*a)+digitRotate i (2*c)≠2*digitRotate i (2*b) := by
      intro i hi
      simpa only [rotate_succ] using none (i+1) (by omega)
    have out := ih h' upper' n'
    have dist : q-(2*b).val=2*(q-b.val) := by rw [by2]; have := b.val_lt; omega
    simpa only [dist,pow_succ,Nat.mul_assoc] using out

/-- Every modular midpoint relation acquires an ordinary representative among
the first B doublings unless its center belongs to two explicit end intervals. -/
theorem unwrap_or_ends (B : ℕ) {a b c : ZMod q} (h : a+c=b+b) :
    (∃ i<B, digitRotate i a+digitRotate i c=2*digitRotate i b) ∨
      2^B*b.val<q ∨ 2^B*(q-b.val)≤q := by
  by_cases hx : ∃ i<B, digitRotate i a+digitRotate i c=2*digitRotate i b
  · exact Or.inl hx
  · right
    push Not at hx
    rcases le_total (2*b.val) (a.val+c.val) with he|he
    · exact Or.inl (positive_end B h he hx)
    · exact Or.inr (negative_end B h he hx)

private theorem midpoint_eq {U : Finset ℕ} (hf : APFree 3 U) {a b c : ℕ}
    (ha : a∈U) (hb : b∈U) (hc : c∈U) (h : a+c=2*b) : a=b := by
  have incr (x z : ℕ) (hx : x∈U) (hz : z∈U) (le : x≤b) (eq : x+z=2*b) : x=b := by
    have zero := hf x (b-x) (by
      intro i hi
      interval_cases i <;> try simp only [zero_mul,add_zero,one_mul]
      · exact hx
      · rwa [show x+(b-x)=b by omega]
      · rwa [show x+2*(b-x)=z by omega])
    omega
  rcases le_total a b with hh|hh
  · exact incr a c ha hc hh h
  · have := incr c a hc ha (by omega) (by omega)
    omega

/-- Away from the two end intervals it is enough to certify ordinary
progression-freeness under a bounded list of powers of two. -/
theorem free_of_rotations {B R : ℕ} (odd : Nat.Coprime 2 q) (scale : q≤2^B*R)
    {S : Finset (ZMod q)} (inside : ∀ x∈S, R≤x.val ∧ R<q-x.val)
    (tests : ∀ i<B, APFree 3 (S.image (digitRotate i))) : Free 3 S := by
  classical
  intro a d terms
  let b := a+d
  let c := a+2*d
  have ha : a∈S := by simpa using terms 0 (by decide)
  have hb : b∈S := by simpa [b] using terms 1 (by decide)
  have hc : c∈S := by simpa [c] using terms 2 (by decide)
  have line : a+c=b+b := by dsimp [b,c]; ring
  rcases unwrap_or_ends B line with h|l|r
  · obtain ⟨i,hi,he⟩ := h
    have same := midpoint_eq (tests i hi) (mem_image_of_mem (digitRotate i) ha)
      (mem_image_of_mem (digitRotate i) hb) (mem_image_of_mem (digitRotate i) hc) he
    have unit : IsUnit (2:ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr odd
    have ab := (unit.pow i).mul_right_inj.mp ((ZMod.val_injective q) same)
    dsimp [b] at ab
    linear_combination -ab
  · have lo := Nat.mul_le_mul_left (2^B) (inside b hb).1
    omega
  · have up := Nat.mul_lt_mul_of_pos_left (inside b hb).2 (by positivity : 0<2^B)
    omega

private theorem end_count (A : Finset (ZMod q)) (hf : APFree 3 (A.image ZMod.val)) (R : ℕ) :
    (A.filter (fun x => x.val<R ∨ q-x.val≤R)).card≤2*r 3 R := by
  classical
  let L := A.filter (fun x => x.val<R)
  let U := A.filter (fun x => q-x.val≤R)
  have lh : L.image ZMod.val⊆range R := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hx).2
  have lf : APFree 3 (L.image ZMod.val) := by
    intro a d h
    exact hf a d (fun i hi => image_subset_image (filter_subset _ _) (h i hi))
  have lc := le_r lh lf
  rw [card_image_of_injective _ (ZMod.val_injective q)] at lc
  let move (x : ZMod q) := x.val-(q-R)
  have hh {x : ZMod q} (hx : x∈U) : q-R≤x.val := by
    have := (mem_filter.mp hx).2
    omega
  have uc : U.image move⊆range R := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have := x.val_lt
    have := hh hx
    apply mem_range.mpr
    dsimp [move]
    omega
  have uf : APFree 3 (U.image move) := by
    intro a d hj
    apply hf ((q-R)+a) d
    intro i hi
    obtain ⟨x,hx,he⟩ := mem_image.mp (hj i hi)
    refine mem_image.mpr ⟨x,(mem_filter.mp hx).1,?_⟩
    have := hh hx
    dsimp [move] at he
    omega
  have ui : Set.InjOn move (U : Set (ZMod q)) := by
    intro a ha b hb eq
    apply ZMod.val_injective q
    have := hh ha
    have := hh hb
    dsimp [move] at eq
    omega
  have ur := le_r uc uf
  rw [card_image_of_injOn ui] at ur
  have eq : A.filter (fun x => x.val<R ∨ q-x.val≤R)=L∪U := by
    ext x
    simp only [L,U,mem_filter,mem_union]
    tauto
  rw [eq]
  have := card_union_le L U
  omega

/-- The loss from a common cover on the first B ordinary doublings and two
end intervals gives a lower bound for the unrestricted interval extremum. -/
theorem rotation_cover_transfer {M B R : ℕ} (hM : M≤2*q) (odd : Nat.Coprime 2 q)
    (scale : q≤2^B*R) (A D : Finset (ZMod q)) (original : APFree 3 (A.image ZMod.val))
    (tests : ∀ i<B, APFree 3 ((A \ D).image (digitRotate i))) :
    M*A.card≤q*r 3 M+M*(D.card+2*r 3 R) := by
  classical
  let E := A.filter (fun x => x.val<R ∨ q-x.val≤R)
  let S := A \ (D∪E)
  have sf : Free 3 S := by
    apply free_of_rotations odd scale
    · intro x hx
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
      have no : x∉E := fun he => hn (mem_union_right D he)
      dsimp [E] at no
      have hno : ¬(x.val<R ∨ q-x.val≤R) := fun h => no (mem_filter.mpr ⟨ha,h⟩)
      omega
    · intro i hi a d h
      apply tests i hi a d
      intro j hj
      apply image_subset_image (show S⊆A \ D from ?_) (h j hj)
      intro x hx
      obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨ha,fun hd => hn (mem_union_left E hd)⟩
  have bound := sf.interval (by decide) (by simpa using hM)
  have size := end_count A original R
  have cost : A.card≤S.card+(D.card+2*r 3 R) := by
    have sub : A⊆S∪(D∪E) := by intro x hx; by_cases h : x∈D∪E <;> simp [S,h,hx]
    have hu := card_union_le D E
    have hs := card_union_le S (D∪E)
    have ha := card_le_card sub
    change E.card≤_ at size
    omega
  calc
    M*A.card ≤ M*(S.card+(D.card+2*r 3 R)) := Nat.mul_le_mul_left M cost
    _ = M*S.card+M*(D.card+2*r 3 R) := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_right bound _

/-- The one-step escape count for the doubling action controls the loss in
extending an ordinary cap to any interval of length at most twice q. -/
theorem rotation_invariance_transfer {M B R : ℕ} (hM : M≤2*q) (odd : Nat.Coprime 2 q)
    (scale : q≤2^B*R) (A : Finset (ZMod q)) (original : APFree 3 (A.image ZMod.val)) :
    M*A.card≤q*r 3 M+M*(B*(A.filter (fun x => 2*x∉A)).card+2*r 3 R) := by
  classical
  let bad := A.filter (fun x => 2*x∉A)
  let move (i : ℕ) (x : ZMod q) := (2:ZMod q)^i*x
  let lift (i : ℕ) := A.filter (fun x => move i x∈bad)
  let D := (range B).biUnion lift
  have unit : IsUnit (2:ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr odd
  have per (i : ℕ) : (lift i).card≤bad.card := by
    apply card_le_card_of_injOn (move i) (fun x hx => (mem_filter.mp hx).2)
    exact (fun _ _ _ _ eq => (unit.pow i).mul_right_inj.mp eq)
  have size : D.card≤B*bad.card := by
    calc
      D.card ≤ ∑ i∈range B,(lift i).card := card_biUnion_le
      _ ≤ ∑ _i∈range B,bad.card := sum_le_sum fun i _ => per i
      _ = _ := by simp
  have stay {x : ZMod q} (hx : x∈A \ D) (i : ℕ) (hi : i≤B) : move i x∈A := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    induction i with
    | zero => simpa [move] using ha
    | succ i ih =>
      have prev := ih (by omega)
      have good : move i x∉bad := fun hb => hn
        (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨ha,hb⟩⟩)
      have next : 2*move i x∈A := by
        by_contra h
        exact good (mem_filter.mpr ⟨prev,h⟩)
      simpa [move,pow_succ',mul_assoc] using next
  have bound := rotation_cover_transfer hM odd scale A D original (by
    intro i hi a d h
    apply original a d
    intro j hj
    obtain ⟨x,hx,he⟩ := mem_image.mp (h j hj)
    exact mem_image.mpr ⟨move i x,stay hx i hi.le,he⟩)
  exact bound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left M (Nat.add_le_add_right size (2*r 3 R))) _)

private theorem iterated_density (B R : ℕ) :
    (r 3 R:ℝ)≤(137/160:ℝ)^B*r 3 (2^B*R) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have step : (r 3 (2^B*R):ℝ)≤(137/160:ℝ)*r 3 (2*(2^B*R)) := by
      have h : (160:ℝ)*r 3 (2^B*R)≤137*r 3 (2*(2^B*R)) := by
        exact_mod_cast doubling_160_137_exact (k:=3) (by decide) (2^B*R)
      linarith
    have out := ih.trans (mul_le_mul_of_nonneg_left step (by positivity))
    simpa only [pow_succ' 2, Nat.mul_assoc,pow_succ,mul_assoc] using out

/-- A near-maximizer with small relative one-step escape gives nearly linear
lower growth simultaneously at every length up to twice the nearby odd modulus. -/
theorem uniform_linear_of_small_escape {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ q : ℕ, ∀ [NeZero q],
      N≤q → q≤N+1 → Nat.Coprime 2 q →
      ∀ A : Finset (ZMod q), APFree 3 (A.image ZMod.val) →
        (1-δ)*r 3 N≤(A.card:ℝ) →
        ((A.filter (fun x => 2*x∉A)).card:ℝ)≤δ*r 3 N →
        ∀ M≤2*q, (1-ε)*(M:ℝ)*r 3 N≤(q:ℝ)*r 3 M := by
  obtain ⟨B,hB⟩ := exists_pow_lt_of_lt_one (show 0<ε/8 by positivity)
    (by norm_num : (137/160:ℝ)<1)
  let δ := ε/(2*((B:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have cost : ((B:ℝ)+1)*δ=ε/2 := by
    dsimp [δ]
    field_simp
  refine ⟨δ,hδ,2^B,?_⟩
  intro N nlarge q _ _ qnear odd A orig big esc M hM
  let R := N/(2^B)+1
  have two : 0<2^B := by positivity
  have remainder := Nat.mod_lt N two
  have id := Nat.mod_add_div N (2^B)
  have scale : q≤2^B*R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have up : 2^B*R≤N+2^B := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have rn : r 3 (2^B*R)≤r 3 N+r 3 N :=
    ((r_mono 3 up).trans (r_add_le 3 N (2^B) (by decide))).trans
      (Nat.add_le_add_left (r_mono 3 nlarge) _)
  have rr : (r 3 (2^B*R):ℝ)≤2*r 3 N := by exact_mod_cast (show _≤2*r 3 N by omega : r 3 (2^B*R)≤_)
  have ep := (iterated_density B R).trans (mul_le_mul_of_nonneg_left rr (by positivity))
  have p := mul_le_mul_of_nonneg_right hB.le (show (0:ℝ)≤2*r 3 N by positivity)
  have per : (1-ε)*r 3 N≤(A.card:ℝ)-((B:ℝ)*(A.filter (fun x => 2*x∉A)).card+2*r 3 R) := by
    have cc := congrArg (fun x : ℝ => x*r 3 N) cost
    have ee := mul_le_mul_of_nonneg_left esc (Nat.cast_nonneg (α:=ℝ) B)
    linarith only [big,ee,ep,p,cc]
  have hh := rotation_invariance_transfer hM odd scale A orig
  have hhR : (M:ℝ)*A.card≤(q:ℝ)*r 3 M+M*((B:ℝ)*(A.filter (fun x => 2*x∉A)).card+2*r 3 R) := by
    exact_mod_cast hh
  have mul := mul_le_mul_of_nonneg_left per (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [mul,hhR]

end Erdos142General.Folds
