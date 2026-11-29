import Erdos142GeneralPacking
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Large prescribed finite patterns can be removed from an arbitrary set
while retaining almost all its points. The loss depends on the size of a
pattern and on the number of available patterns per point. -/
namespace Erdos142PatternThinning
open Finset Real Erdos142General
open scoped Classical

private theorem choose_vertex {α : Type*} [DecidableEq α] (A : Finset α)
    (ha : A.Nonempty) (F : Finset (Finset α)) (L : ℕ)
    (fit : ∀s∈F, s⊆A) (long : ∀s∈F, L≤s.card) :
    ∃ x∈A, L*F.card≤A.card*(F.filter (fun s => x∈s)).card := by
  classical
  let hits (x : α) := (F.filter (fun s => x∈s)).card
  obtain ⟨x,hx,maximal⟩ := A.exists_max_image hits ha
  refine ⟨x,hx,?_⟩
  calc
    _ = ∑ _s∈F,L := by simp [Nat.mul_comm]
    _ ≤ ∑ s∈F,s.card := sum_le_sum long
    _ = ∑ s∈F,∑ x∈A, (if x∈s then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro s hs
      simp [inter_eq_right.mpr (fit s hs)]
    _ = ∑ x∈A,hits x := by rw [sum_comm]; simp [hits]
    _ ≤ ∑ _y∈A,hits x := sum_le_sum maximal
    _ = _ := by simp [hits]

private theorem greedy {α : Type*} [DecidableEq α] (A : Finset α)
    (ha : A.Nonempty) (F : Finset (Finset α)) (L : ℕ) (hl : L≤A.card)
    (fit : ∀s∈F, s⊆A) (long : ∀s∈F, L≤s.card) (n : ℕ) :
    ∃ X⊆A, X.card≤n ∧
      ((F.filter (Disjoint X)).card:ℝ)≤F.card*(1-(L:ℝ)/A.card)^n := by
  classical
  have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
  have small : (L:ℝ)/A.card≤1 := (div_le_one ap).mpr (by exact_mod_cast hl)
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨X,xsub,xsize,left⟩ := ih
    let G := F.filter (Disjoint X)
    obtain ⟨x,hx,cost⟩ := choose_vertex A ha G L (fun s hs => fit s (mem_filter.mp hs).1)
      (fun s hs => long s (mem_filter.mp hs).1)
    let K := G.filter (fun s => x∈s)
    have part := card_sdiff_add_card_eq_card (show K⊆G from filter_subset ..)
    have eq : F.filter (Disjoint (insert x X))=G\K := by
      ext s
      simp [G,K,disjoint_insert_left]
      tauto
    have c : (L:ℝ)*G.card≤A.card*K.card := by exact_mod_cast cost
    have ps : ((G\K).card:ℝ)+K.card=G.card := by exact_mod_cast part
    have g : ((G\K).card:ℝ)≤G.card*(1-(L:ℝ)/A.card) := by
      field_simp
      nlinarith only [c,mul_nonneg ap.le (Nat.cast_nonneg K.card),congrArg (fun z : ℝ => z*A.card) ps]
    refine ⟨insert x X,insert_subset hx xsub,(card_insert_le ..).trans (by omega),?_⟩
    rw [eq,pow_succ,←mul_assoc]
    exact g.trans (mul_le_mul_of_nonneg_right left (sub_nonneg.mpr small))

/-- The number of surviving patterns after n deterministic choices is no
larger than under independent uniform sampling. One final removal per
surviving pattern gives a simultaneous transversal. -/
theorem hit {α : Type*} [DecidableEq α] (A : Finset α) (ha : A.Nonempty)
    (F : Finset (Finset α)) {L : ℕ} (pos : 0<L) (hl : L≤A.card)
    (fit : ∀s∈F, s⊆A) (long : ∀s∈F, L≤s.card) (n : ℕ) :
    ∃ X⊆A, (∀s∈F, ¬Disjoint X s) ∧
      (X.card:ℝ)≤n+F.card*exp (-(n:ℝ)*L/A.card) := by
  classical
  obtain ⟨T,subT,count,remain⟩ := greedy A ha F L hl fit long n
  let G := F.filter (Disjoint T)
  have nonempty (s : Finset α) (hs : s∈G) : s.Nonempty :=
    card_pos.mp (pos.trans_le (long s (mem_filter.mp hs).1))
  let pick (s : Finset α) := if hs : s∈G then (nonempty s hs).choose else ha.choose
  let Y := G.image pick
  have inside (s : Finset α) (hs : s∈G) : pick s∈s := by simp [pick,hs,(nonempty s hs).choose_spec]
  refine ⟨T∪Y,union_subset subT (fun y hy => ?_),?_,?_⟩
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    exact fit s (mem_filter.mp hs).1 (inside s hs)
  · intro s hs dis
    have ds := dis.mono_left (subset_union_left (s₂:=Y))
    have mem : s∈G := mem_filter.mpr ⟨hs,ds⟩
    exact disjoint_left.mp dis (mem_union_right _ (mem_image_of_mem pick mem)) (inside s mem)
  · have yc : Y.card≤G.card := card_image_le
    have ct := (card_union_le T Y).trans (Nat.add_le_add count yc)
    have one := Real.add_one_le_exp (-(L:ℝ)/A.card)
    have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
    have nonneg : 0≤1-(L:ℝ)/A.card := sub_nonneg.mpr ((div_le_one ap).mpr (by exact_mod_cast hl))
    have pow := pow_le_pow_left₀ nonneg (show 1-(L:ℝ)/A.card≤exp (-(L:ℝ)/A.card) by simpa only [neg_div,sub_eq_add_neg,add_comm] using one) n
    rw [←exp_nat_mul] at pow
    have e : (n:ℝ)*(-(L:ℝ)/A.card)= -n*L/A.card := by ring
    rw [e] at pow
    exact (show ((T∪Y).card:ℝ)≤(n:ℝ)+G.card by exact_mod_cast ct).trans
      (add_le_add (le_refl _) (remain.trans (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg _))))

/-- With at most S patterns per point and at least L distinct sites in each,
the fractional loss is at most (1+log(SL))/L plus one rounding site. -/
theorem relative {α : Type*} [DecidableEq α] (A : Finset α) (ha : A.Nonempty)
    (F : Finset (Finset α)) {L S : ℕ} (pos : 0<L) (spos : 0<S) (hl : L≤A.card)
    (fit : ∀s∈F, s⊆A) (long : ∀s∈F, L≤s.card) (few : F.card≤S*A.card) :
    ∃ X⊆A, (∀s∈F, ¬Disjoint X s) ∧
      (X.card:ℝ)≤(A.card:ℝ)*((1+log (S*L))/L)+1 := by
  have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
  have lp : (0:ℝ)<L := by exact_mod_cast pos
  have sp : (0:ℝ)<S := by exact_mod_cast spos
  let t := log ((S:ℝ)*L)
  have tp : 0≤t := log_nonneg (by exact_mod_cast (Nat.mul_pos spos pos : 0<S*L))
  let v := (A.card:ℝ)*t/L
  have vp : 0≤v := by dsimp [v]; positivity
  let n := ⌈v⌉₊
  have lo : v≤n := Nat.le_ceil _
  have hi : (n:ℝ)<v+1 := Nat.ceil_lt_add_one vp
  obtain ⟨X,sub,hits,bound⟩ := hit A ha F pos hl fit long n
  refine ⟨X,sub,hits,bound.trans ?_⟩
  have expBound : exp (-(n:ℝ)*L/A.card)≤((S:ℝ)*L)⁻¹ := by
    rw [←exp_log (mul_pos sp lp),←exp_neg]
    apply exp_le_exp.mpr
    apply (div_le_iff₀ ap).mpr
    have low := (div_le_iff₀ lp).mp lo
    dsimp [t] at low
    linarith only [low]
  have cost := mul_le_mul (show (F.card:ℝ)≤S*A.card by exact_mod_cast few) expBound
    (exp_pos _).le (by positivity)
  have eq : ((S:ℝ)*A.card)*((S:ℝ)*L)⁻¹=(A.card:ℝ)/L := by field_simp
  rw [eq] at cost
  change (n:ℝ)+_ ≤ (A.card:ℝ)*((1+t)/L)+1
  have val : (A.card:ℝ)*((1+t)/L) = v+A.card/L := by dsimp [v]; ring
  rw [val]
  linarith

/-- Remove all translates from a specified family of patterns inside a
given set. Each pattern contains its anchor zero. This applies directly
to an unrestricted extremizer, leaving a subset of that same extremizer. -/
theorem translated (A : Finset ℕ) (ha : A.Nonempty) (P : Finset (Finset ℕ))
    (hp : P.Nonempty) {L : ℕ} (pos : 0<L) (hl : L≤A.card)
    (anchored : ∀s∈P, 0∈s) (long : ∀s∈P, L≤s.card) :
    ∃ B⊆A, (∀n : ℕ, ∀s∈P, ¬s.image (n+·)⊆B) ∧
      (A.card:ℝ)-B.card≤(A.card:ℝ)*((1+log (P.card*L))/L)+1 := by
  classical
  let tr (n : ℕ) (s : Finset ℕ) := s.image (n+·)
  let F := (A.biUnion (fun n => P.image (tr n))).filter (·⊆A)
  have few : F.card≤P.card*A.card := by
    calc
      _ ≤ _ := card_le_card (filter_subset ..)
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑_n∈A,P.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp [Nat.mul_comm]
  have big : ∀s∈F, L≤s.card := by
    intro s hs
    obtain ⟨n,_,ht⟩ := mem_biUnion.mp (mem_filter.mp hs).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    simpa only [tr,card_image_of_injective _ (add_right_injective n)] using long z hz
  obtain ⟨X,sub,remove,size⟩ := relative A ha F pos hp.card_pos hl (fun s hs => (mem_filter.mp hs).2) big few
  refine ⟨A\X,sdiff_subset,?_,?_⟩
  · intro n s hs stay
    have fit := stay.trans sdiff_subset
    have an : n∈A := fit (by simpa using mem_image_of_mem (n+·) (anchored s hs))
    have mem : tr n s∈F := mem_filter.mpr ⟨mem_biUnion.mpr ⟨n,an,mem_image_of_mem _ hs⟩,fit⟩
    exact remove _ mem (disjoint_left.mpr (fun x hx h => (mem_sdiff.mp (stay h)).2 hx))
  · have count : ((A\X).card:ℝ)+X.card=A.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith

end Erdos142PatternThinning
