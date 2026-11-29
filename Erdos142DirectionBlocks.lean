import Erdos142DirectionTests
import Erdos142Erasure
import Mathlib.Analysis.SpecificLimits.Basic

/-! Gluing interval caps while avoiding a short range of common differences
and arbitrary exceptional differences, independently of the number of blocks. -/
namespace Erdos142DirectionBlocks
open Finset Erdos142General Erdos142DirectionTests
open scoped Classical

private lemma candidate {w i x L : ℕ} (wpos : 0<w) (hx : x<w)
    (lower : L ≤ i*w+x) (upper : i*w+x<L+w) : i=L/w ∨ i=L/w+1 := by
  have hq := Nat.div_mul_le_self L w
  have up := Nat.lt_mul_div_succ L wpos
  rw [Nat.mul_comm w (L/w+1),Nat.succ_mul] at up
  by_cases low : i<L/w
  · have hi := Nat.mul_le_mul_right w (show i+1≤L/w by omega)
    rw [Nat.succ_mul] at hi
    omega
  by_cases high : L/w+2 ≤ i
  · have hi := Nat.mul_le_mul_right w high
    rw [show (L/w+2)*w=L/w*w+w+w by ring] at hi
    omega
  omega

/-- Each selected block is an ordinary cap. Across different blocks no pair
has difference in the exceptional list. The loss per block is independent of J. -/
theorem build_blocks {k n : ℕ} (hk : 0<k) (hn : 0<n) (H J : ℕ) (D : Finset ℕ) :
    ∃ F : ℕ→Finset ℕ,
      (∀ i, F i⊆range n ∧ APFree k (F i)) ∧
      (∀ i<J, r k n≤(F i).card+2*r k (2*D.card*r k n)) ∧
      ∀ i j, i<j → j<J → ∀ x∈F i, ∀ y∈F j, ∀ d∈D,
        i*(n+H)+x+d≠j*(n+H)+y := by
  classical
  let w := n+H
  have wp : 0<w := by dsimp [w]; omega
  induction J with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => ⟨empty_subset _,?_⟩,by simp,by simp⟩
    intro a d hit
    exact (notMem_empty _ (hit 0 hk)).elim
  | succ J ih =>
    obtain ⟨F,fit,size,old⟩ := ih
    let q d := (J*w-d)/w
    let targets (d i : ℕ) := (F i).image (fun x => i*w+x+d-J*w)
    let X := D.biUnion fun d => targets d (q d) ∪ targets d (q d+1)
    have few (d i : ℕ) : (targets d i).card≤r k n := card_image_le.trans (le_r (fit i).1 (fit i).2)
    have budget : X.card≤2*D.card*r k n := calc
      _ ≤ ∑d∈D, (targets d (q d) ∪ targets d (q d+1)).card := card_biUnion_le
      _ ≤ ∑_d∈D, (r k n+r k n) := sum_le_sum (fun d _ =>
        (card_union_le _ _).trans (Nat.add_le_add (few d _) (few d _)))
      _ = _ := by simp; ring
    obtain ⟨B,sub,free,loss⟩ := Erdos142Erasure.erase (N:=n) hk X
    let G i := if i=J then B else F i
    have GJ : G J=B := by simp [G]
    have before {i} (hi : i≠J) : G i=F i := by simp [G,hi]
    refine ⟨G,?_,?_,?_⟩
    · intro i
      by_cases e : i=J
      · subst i; exact GJ ▸ ⟨sub.trans sdiff_subset,free⟩
      · rw [before e]; exact fit i
    · intro i hi
      by_cases e : i=J
      · subst i; rw [GJ]
        exact loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (r_mono k budget)) _)
      · rw [before e]; exact size i (by omega)
    · intro i j hij hj x hx y hy d hd eqn
      rw [before (by omega : i≠J)] at hx
      by_cases ej : j=J
      · subst j
        rw [GJ] at hy
        have hxn := mem_range.mp ((fit i).1 hx)
        have hyn := mem_range.mp (mem_sdiff.mp (sub hy)).1
        change i*w+x+d=J*w+y at eqn
        have possibilities := candidate wp (by dsimp [w]; omega : x<w)
          (show J*w-d ≤ i*w+x by omega) (show i*w+x<J*w-d+w by dsimp [w] at *; omega)
        change i=q d ∨ i=q d+1 at possibilities
        have target : y∈targets d i := mem_image.mpr ⟨x,hx,by omega⟩
        apply (mem_sdiff.mp (sub hy)).2
        apply mem_biUnion.mpr
        refine ⟨d,hd,mem_union.mpr ?_⟩
        rcases possibilities with hl|hr
        · exact Or.inl (show y∈targets d (q d) by rwa [←hl])
        · exact Or.inr (show y∈targets d (q d+1) by rwa [←hr])
      · rw [before ej] at hy
        exact old i j hij (by omega) x hx y hy d hd eqn

/-- J blocks of width n with a guard of H sites between successive blocks
can simultaneously avoid every step at most H and every step in D. -/
theorem exceptional_blocks {k n : ℕ} (hk : 0<k) (hn : 0<n) (H J : ℕ) (D : Finset ℕ) :
    ∃ A⊆range (J*(n+H)), FreeAt k (range (H+1) ∪ D) A ∧
      J*r k n ≤ A.card+2*J*r k (2*D.card*r k n) := by
  classical
  let w := n+H
  have wp : 0<w := by dsimp [w]; omega
  obtain ⟨F,fit,size,cross⟩ := build_blocks hk hn H J D
  let B i := (F i).image (fun x => i*w+x)
  let A := (range J).biUnion B
  have split {z} (hz : z∈A) : ∃ i<J, ∃x∈F i, i*w+x=z := by
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,e⟩ := mem_image.mp mem
    exact ⟨i,mem_range.mp hi,x,hx,e⟩
  have earlier {i j} (h : i<j) : i*w+w≤j*w := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w h
  have low {i x} (hx : x∈F i) : x<n := mem_range.mp ((fit i).1 hx)
  have upper {i x} (hi : i<J) (hx : x∈F i) : i*w+x<J*w := by
    have := earlier hi; have := low hx; dsimp [w] at *; omega
  have uniq {i j x y} (hx : x∈F i) (hy : y∈F j) (e : i*w+x=j*w+y) : i=j := by
    rcases lt_trichotomy i j with l|eqn|l
    · have := earlier l; have := low hx; dsimp [w] at *; omega
    · exact eqn
    · have := earlier l; have := low hy; dsimp [w] at *; omega
  refine ⟨A,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,x,hx,rfl⟩ := split hz
    exact mem_range.mpr (upper hi hx)
  · intro a d test hit
    obtain ⟨i,hi,x,hx,initial⟩ := split (by simpa using hit 0 hk : a∈A)
    apply (fit i).2 x d
    intro j hj
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨l,hl,y,hy,eqn⟩ := split (hit (j+1) hj)
      rw [Nat.succ_mul] at eqn
      have nxt : i*w+(x+j*d)+d=l*w+y := by omega
      have same : i=l := by
        rcases lt_trichotomy i l with forward|e|back
        · rcases mem_union.mp test with short|long
          · have := mem_range.mp short
            have := earlier forward
            have := low prev
            dsimp [w] at *; omega
          · exact (cross i l forward hl (x+j*d) prev y hy d long nxt).elim
        · exact e
        · have := earlier back; have := low hy; dsimp [w] at *; omega
      subst l
      rw [Nat.succ_mul,show x+(j*d+d)=y by omega]
      exact hy
  · have disj : (↑(range J) : Set ℕ).PairwiseDisjoint B := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro z zi zj
      obtain ⟨x,hx,ex⟩ := mem_image.mp zi
      obtain ⟨y,hy,ey⟩ := mem_image.mp zj
      exact ne (uniq hx hy (ex.trans ey.symm))
    have count : A.card=∑i∈range J, (F i).card := by
      change ((range J).biUnion B).card=_
      rw [card_biUnion disj]
      apply sum_congr rfl
      intro i _
      exact card_image_of_injective _ (fun x y e => Nat.add_left_cancel e)
    have total := sum_le_sum (s:=range J) (fun i hi => size i (mem_range.mp hi))
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at total
    rw [count]
    nlinarith only [total]

/-- An explicit relative error of 2/2^s, uniform in the number of blocks. -/
theorem exceptional_relative {k n : ℕ} (hk : 3≤k) (hn : 0<n) (H J s : ℕ) (D : Finset ℕ)
    (small : 3^s*(2*D.card*r k n)≤n) :
    ∃ A⊆range (J*(n+H)), FreeAt k (range (H+1) ∪ D) A ∧
      2^s*(J*r k n-A.card)≤2*J*r k n := by
  obtain ⟨A,sub,free,high⟩ := exceptional_blocks (by omega : 0<k) hn H J D
  have growth (i m : ℕ) : 2^i*r k m≤r k (3^i*m) := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*m))
  have size := (growth s (2*D.card*r k n)).trans (r_mono k small)
  have diff : J*r k n-A.card≤2*J*r k (2*D.card*r k n) := by omega
  refine ⟨A,sub,free, (Nat.mul_le_mul_left (2^s) diff).trans ?_⟩
  nlinarith only [Nat.mul_le_mul_left (2*J) size]

open Filter
open scoped Topology

/-- Arbitrary exceptional directions preserve the component density whenever
`|D| * r_k(L)/L` tends to zero and the guarded cores cover almost all sites. -/
theorem exceptional_density {k : ℕ} (hk : 3≤k) (N L H J : ℕ→ℕ) (D : ℕ→Finset ℕ)
    (positive : ∀i, 0<L i ∧ 0<N i) (fit : ∀i, J i*(L i+H i)≤N i)
    (coverage : Tendsto (fun i => (J i:ℝ)*L i/N i) atTop (𝓝 1))
    (sparse : Tendsto (fun i => ((D i).card:ℝ)*r k (L i)/L i) atTop (𝓝 0))
    (ε : ℝ) (he : 0<ε) : ∀ᶠ i : ℕ in atTop, ∃ A⊆range (N i),
      FreeAt k (range (H i+1)∪D i) A ∧ (1-ε)*((r k (L i):ℝ)/(L i))≤(A.card:ℝ)/(N i) := by
  obtain ⟨s,hs⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop (2/ε)).exists
  let p := (2:ℝ)^s
  have pp : 0<p := by dsimp [p]; positivity
  have shr : 2/p<ε := (div_lt_iff₀ pp).mpr (by linarith only [(div_lt_iff₀ he).mp hs] : 2<ε*p)
  have limit := (tendsto_const_nhds (x:=1-2/p)).mul coverage
  have adequate := limit.eventually_const_lt (show 1-ε<(1-2/p)*1 by linarith)
  have below := sparse.eventually_lt_const (show (0:ℝ)<1/(2*3^s) by positivity)
  filter_upwards [adequate,below] with i almost feasible
  have lp : (0:ℝ)<L i := by exact_mod_cast (positive i).1
  have np : (0:ℝ)<N i := by exact_mod_cast (positive i).2
  have natbound : 3^s*(2*(D i).card*r k (L i))≤L i := by
    have h := (div_lt_div_iff₀ lp (show (0:ℝ)<2*3^s by positivity)).mp feasible
    exact_mod_cast (by nlinarith only [h] : (3:ℝ)^s*(2*(D i).card*r k (L i))≤L i)
  obtain ⟨A,sa,fr,loss⟩ := exceptional_relative hk (positive i).1 (H i) (J i) s (D i) natbound
  refine ⟨A,sa.trans (range_mono (fit i)),fr,?_⟩
  let R := r k (L i)
  have low : (1-2/p)*(J i:ℝ)*R≤A.card := by
    by_cases le : A.card≤J i*R
    · have cast : ((2^s*(J i*R-A.card):ℕ):ℝ)≤((2*J i*R:ℕ):ℝ) := by exact_mod_cast loss
      push_cast [Nat.cast_sub le] at cast
      change p*((J i:ℝ)*R-A.card)≤2*J i*R at cast
      apply le_of_mul_le_mul_right (a:=p) _ pp
      field_simp [pp.ne']
      nlinarith only [cast]
    · have b : (J i:ℝ)*R≤A.card := by exact_mod_cast Nat.le_of_not_ge le
      nlinarith only [b,mul_nonneg (show 0≤2/p by positivity) (show (0:ℝ)≤(J i:ℝ)*R by positivity)]
  change 1-ε<(1-2/p)*((J i:ℝ)*L i/N i) at almost
  calc _ ≤ (1-2/p)*((J i:ℝ)*L i/N i)*((r k (L i):ℝ)/L i) :=
            mul_le_mul_of_nonneg_right almost.le (by positivity)
       _ = ((1-2/p)*(J i:ℝ)*R)/N i := by dsimp [R]; field_simp
       _ ≤ _ := div_le_div_of_nonneg_right low np.le

end Erdos142DirectionBlocks
