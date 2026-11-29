import Erdos142GeneralUpper

/-! A repeated row pattern translated by an affine phase can carry only
a vanishing proportion of its sites in an unrestricted cap as the number
of rows grows. The bound is uniform in row width, pattern, and phase slope. -/
namespace Erdos142AffineRows
open Finset Erdos142General Filter
open scoped Classical Topology

def residue {q : ℕ} (u v : ZMod q) (i : ℕ) := (v+(i:ZMod q)*u).val
def site {q : ℕ} (u v : ZMod q) (i : ℕ) := q*i+residue u v i

private theorem one_arc {k J q : ℕ} [NeZero q] (hk : 2≤k)
    (u v : ZMod q) (base : ℕ) (I A : Finset ℕ) (free : APFree k A)
    (rows : I⊆range J) (keep : ∀i∈I, site u v i∈A)
    (arc : ∀i∈I, base≤residue u v i ∧ 2*(residue u v i-base)<q) :
    I.card≤r k J := by
  apply le_r rows
  intro a d hits
  by_contra nz
  let idx (j : ℕ) := a+j*d
  let w (j : ℕ) := residue u v (idx j)-base
  let z (j : ℕ) := site u v (idx j)
  have take (j : ℕ) (hj : j<k) := arc (idx j) (hits j hj)
  have restore (j : ℕ) (hj : j<k) : base+w j=residue u v (idx j) := by
    exact Nat.add_sub_of_le (take j hj).1
  have repr (j : ℕ) (hj : j<k) :
      (base:ZMod q)+(w j:ZMod q) = v + (idx j:ZMod q)*u := by
    rw [←Nat.cast_add,restore j hj]
    exact ZMod.natCast_zmod_val ..
  have idstep (j : ℕ) (hj : j+1<k) : w (j+1)+w 0=w j+w 1 := by
    have field : (↑(w (j+1)+w 0 : ℕ):ZMod q) = ↑(w j+w 1 : ℕ) := by
      push_cast
      have a₀ := repr 0 (by omega)
      have a₁ := repr 1 (by omega)
      have aj := repr j (by omega)
      have an := repr (j+1) hj
      dsimp [idx] at a₀ a₁ aj an
      push_cast at a₀ a₁ aj an
      linear_combination an+a₀-aj-a₁
    have h (n : ℕ) (hn : n<k) : 2*w n<q := (take n hn).2
    have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    have hj₀ := h j (by omega)
    have hj₁ := h (j+1) hj
    simpa only [ZMod.val_natCast_of_lt (by omega : w (j+1)+w 0<q),
      ZMod.val_natCast_of_lt (by omega : w j+w 1<q)] using congrArg ZMod.val field
  have zform (j : ℕ) (hj : j<k) : z j=q*(a+j*d)+base+w j := by
    rw [Nat.add_assoc,restore j hj]; rfl
  have r0 : residue u v (idx 0)<q := ZMod.val_lt _
  have next : z 0<z 1 := by
    have gain := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero nz)
    dsimp [z,site,idx] at *
    simp only [zero_mul,add_zero,one_mul,Nat.mul_add] at *
    omega
  let step := z 1-z 0
  have expand (j : ℕ) (hj : j<k) : z 0+j*step=z j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have aa := idstep j hj
      have hh : z (j+1)+z 0=z j+z 1 := by
        rw [zform (j+1) hj,zform 0 (by omega),zform j (by omega),zform 1 (by omega)]
        simp only [zero_mul,one_mul,add_zero,Nat.add_mul,Nat.mul_add]
        omega
      rw [Nat.succ_mul,←Nat.add_assoc,ih (by omega)]
      dsimp [step]; omega
  have dead := free (z 0) step (fun j hj => (expand j hj).symm ▸ keep (idx j) (hits j hj))
  dsimp [step] at dead
  omega

/-- A single cyclically drifting residue meets a k-free interval set in at
most two short interval maxima, regardless of how often the residue wraps. -/
theorem track {k q : ℕ} [NeZero q] (hk : 2≤k) (J : ℕ) (u v : ZMod q)
    (A : Finset ℕ) (free : APFree k A) :
    ((range J).filter (fun i => site u v i∈A)).card≤2*r k J := by
  let B := (range J).filter (fun i => site u v i∈A)
  let lo := B.filter (fun i => 2*residue u v i<q)
  let hi := B.filter (fun i => ¬2*residue u v i<q)
  have count (L : Finset ℕ) (sub : L⊆B) (b : ℕ)
      (arc : ∀i∈L, b≤residue u v i ∧ 2*(residue u v i-b)<q) : L.card≤r k J :=
    one_arc hk u v b L A free (sub.trans (filter_subset ..))
      (fun i h => (mem_filter.mp (sub h)).2) arc
  have l := count lo (filter_subset ..) 0 (fun i h => ⟨Nat.zero_le _,by
    simpa only [Nat.sub_zero] using (mem_filter.mp h).2⟩)
  have h := count hi (filter_subset ..) ((q+1)/2) (fun i hh => by
    have z := (mem_filter.mp hh).2
    have bound : residue u v i<q := ZMod.val_lt _
    omega)
  have cover : B ⊆ lo∪hi := by
    intro i hh
    by_cases c : 2*residue u v i<q
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,c⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,c⟩)
  have n := (card_le_card cover).trans (card_union_le ..)
  change B.card≤_
  omega

/-- For a library of row patterns with independently chosen affine slopes,
count every site of a cap that can be represented by at least one pattern. -/
theorem patterns {k q : ℕ} [NeZero q] (hk : 2≤k) (J : ℕ)
    (P : Finset (ZMod q × ZMod q)) (A : Finset ℕ) (free : APFree k A) :
    (P.biUnion (fun v => (((range J).filter (fun i => site v.1 v.2 i∈A)).image
      (site v.1 v.2)))).card ≤ P.card*(2*r k J) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v∈P, 2*r k J := sum_le_sum (fun v _ => card_image_le.trans (track hk J v.1 v.2 A free))
    _ = _ := by simp

/-- Different affine slopes and arbitrary cyclic moduli still give a
vanishing average occupied fraction of the prescribed tracks. -/
theorem vanishing {k : ℕ} (hk : 3≤k) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ J : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (P : Finset (ZMod q × ZMod q))
      (A : Finset ℕ), APFree k A →
      ((P.biUnion (fun v => (((range J).filter (fun i => site v.1 v.2 i∈A)).image
        (site v.1 v.2)))).card:ℝ) ≤ ε*(J*P.card) := by
  filter_upwards [eventually_ge_atTop (ack (4*k+1) (k+⌈1/(ε/2)⌉₊))] with J big
  intro q _ P A fr
  have dense := density_lt_of_ack hk (by positivity : 0<ε/2) big
  have pm := mul_le_mul_of_nonneg_right dense.le (Nat.cast_nonneg P.card)
  have bound := patterns (by omega : 2≤k) J P A fr
  exact (Nat.cast_le.mpr bound : (_:ℝ)≤_).trans (by push_cast; linarith only [pm])

/-- A quadratic row shift behaves differently. The integers qi+i² for
i<J form a full J-site unrestricted three-term cap if q>2J². -/
theorem quadratic (q J : ℕ) (big : 2*J^2<q) :
    let A := (range J).image (fun i : ℕ => q*i+i^2)
    A⊆range (q*J) ∧ APFree 3 A ∧ A.card=J := by
  let f := fun i : ℕ => q*i+i^2
  have sq (i : ℕ) (hi : i<J) : i^2≤J^2 := Nat.pow_le_pow_left hi.le _
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun i => by dsimp [f]; nlinarith)
  refine ⟨?_,?_,?_⟩
  · rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have bound := Nat.mul_le_mul_left q (show i+1≤J from mem_range.mp hi)
    rw [Nat.mul_succ] at bound
    exact mem_range.mpr (by have := sq i (mem_range.mp hi); omega)
  · intro a d terms
    obtain ⟨i,hi,ei⟩ := mem_image.mp (terms 0 (by decide))
    obtain ⟨j,hj,ej⟩ := mem_image.mp (terms 1 (by decide))
    obtain ⟨l,hl,el⟩ := mem_image.mp (terms 2 (by decide))
    have p : 0<q := by omega
    have wrap : q*(i+l)+(i^2+l^2)=q*(2*j)+(2*j^2) := by
      simp only [zero_mul,add_zero,one_mul] at ei ej el
      nlinarith only [ei,ej,el]
    have div := congrArg (·/q) wrap
    rw [Nat.mul_add_div p,Nat.mul_add_div p,
      Nat.div_eq_of_lt (by have := sq i (mem_range.mp hi); have := sq l (mem_range.mp hl); omega),
      Nat.div_eq_of_lt (by have := sq j (mem_range.mp hj); omega)] at div
    simp only [Nat.add_zero] at div
    rw [div] at wrap
    have sums := Nat.add_left_cancel wrap
    have lin : (i:ℤ)+l=2*j := by exact_mod_cast div
    have quad : (i:ℤ)^2+l^2=2*j^2 := by exact_mod_cast sums
    have zero : ((i:ℤ)-l)^2=0 := by
      nlinarith only [quad,congrArg (fun z : ℤ => z^2) lin]
    have eq : (i:ℤ)=l := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp zero)
    have di : i=j := by omega
    subst j
    simp only [zero_mul,one_mul,add_zero] at ei ej
    omega
  · change ((range J).image f).card=J
    rw [card_image_of_injective _ inc.injective,card_range]

end Erdos142AffineRows
