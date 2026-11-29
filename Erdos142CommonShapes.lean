import Erdos142Sifting

/-! Common translates of a family of shapes in one finite source. -/
noncomputable section
open Finset
namespace Erdos142CommonShapes

private theorem sampled_count {X : Type*} [Fintype X] [DecidableEq X]
    (E : Finset X) (t : ℕ) :
    (univ.filter (fun w : Fin t → X => ∀ i, w i ∈ E)).card = E.card ^ t := by
  convert Fintype.card_piFinset_const E t using 2
  ext w
  simp [Fintype.mem_piFinset]

private theorem total_survivors {X I : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq I] (D : Finset I) (E : I → Finset X) (t : ℕ) :
    (∑ w : Fin t → X, (D.filter (fun d => ∀ i, w i ∈ E d)).card) = ∑ d ∈ D, (E d).card ^ t := by
  classical
  calc
    _ = ∑ w : Fin t → X, ∑ d ∈ D, if ∀ i, w i ∈ E d then 1 else 0 := by simp
    _ = ∑ d ∈ D, ∑ w : Fin t → X, if ∀ i, w i ∈ E d then 1 else 0 := sum_comm
    _ = _ := by simp [sampled_count]

/-- With `t` common anchors, remove one endpoint per surviving pair whose
common neighborhood has fewer than `h` points. -/
theorem common_neighborhoods {X I : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [DecidableEq I] (D : Finset I) (E : I → Finset X) (t h : ℕ) :
    ∃ (w : Fin t → X) (C : Finset I), C ⊆ D ∧ (∀ d ∈ C, ∀ i, w i ∈ E d) ∧
      (∀ d ∈ C, ∀ e ∈ C, d ≠ e → h ≤ (E d ∩ E e).card) ∧
      (∑ d ∈ D, (E d).card ^ t) ≤ C.card * Fintype.card X ^ t + D.card^2 * h^t := by
  classical
  let bad := (D ×ˢ D).filter (fun p => p.1 ≠ p.2 ∧ (E p.1 ∩ E p.2).card < h)
  let W (w : Fin t → X) := D.filter (fun d => ∀ i, w i ∈ E d)
  let B (w : Fin t → X) := bad.filter (fun p => ∀ i, w i ∈ E p.1 ∩ E p.2)
  let C (w : Fin t → X) := W w \ (B w).image Prod.fst
  have each (w) : (W w).card ≤ (C w).card + (B w).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
  have bad_count : (∑ w, (B w).card) ≤ D.card^2 * h^t := by
    rw [show (∑ w, (B w).card) = ∑ p ∈ bad, (E p.1 ∩ E p.2).card^t from
      total_survivors bad (fun p => E p.1 ∩ E p.2) t]
    calc
      _ ≤ ∑ _ ∈ bad, h^t := sum_le_sum fun p hp => Nat.pow_le_pow_left (mem_filter.mp hp).2.2.le _
      _ = bad.card * h^t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [pow_two] using card_le_card (filter_subset _ (D ×ˢ D)))
  obtain ⟨w, _, hmax⟩ := exists_max_image univ (fun w => (C w).card) univ_nonempty
  refine ⟨w,C w,?_,?_,?_,?_⟩
  · exact fun d hd => (mem_filter.mp (mem_sdiff.mp hd).1).1
  · exact fun d hd => (mem_filter.mp (mem_sdiff.mp hd).1).2
  · intro d hd e he ne
    by_contra! low
    have hd' := mem_filter.mp (mem_sdiff.mp hd).1
    have he' := mem_filter.mp (mem_sdiff.mp he).1
    apply (mem_sdiff.mp hd).2
    exact mem_image.mpr ⟨(d,e),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hd'.1,he'.1⟩,ne,low⟩,
      fun i => mem_inter.mpr ⟨hd'.2 i,he'.2 i⟩⟩,rfl⟩
  · rw [←total_survivors D E t]
    calc
      (∑ v, (W v).card) ≤ ∑ v, ((C v).card + (B v).card) := sum_le_sum (fun v _ => each v)
      _ = (∑ v, (C v).card) + ∑ v, (B v).card := sum_add_distrib
      _ ≤ (∑ _v : Fin t → X, (C w).card) + D.card^2 * h^t :=
        Nat.add_le_add (sum_le_sum (fun v hv => hmax v hv)) bad_count
      _ = _ := by simp [mul_comm]

/-- All common translates are counted inside the actual source `A`. -/
def centers {G : Type*} [AddCommGroup G] [DecidableEq G] (A Q : Finset G) : Finset A :=
  univ.filter (fun x : A => ∀ u ∈ Q, (x : G) + u ∈ A)

/-- Extract many shapes whose union has a common translate inside `A` and
whose entire difference set has at least `h` representations in `A−A`. -/
theorem simultaneous {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
    (A : Finset G) (an : A.Nonempty) (D : Finset I) (Q : I → Finset G)
    (t m h : ℕ) (ht : 0 < t) (hm : h ≤ m) (rich : ∀ d ∈ D, m ≤ (centers A (Q d)).card) :
    ∃ (C : Finset I) (a : G), C ⊆ D ∧ a ∈ A ∧
      (∀ u ∈ C.biUnion Q, a + u ∈ A) ∧
      (∀ u ∈ C.biUnion Q, ∀ v ∈ C.biUnion Q, h ≤ Erdos142Sifting.diffCount A (u-v)) ∧
      D.card * m^t ≤ C.card * A.card^t + D.card^2 * h^t := by
  classical
  let _ : Nonempty A := ⟨⟨an.choose,an.choose_spec⟩⟩
  obtain ⟨w,C,sub,common,edges,mass⟩ := common_neighborhoods D (fun d => centers A (Q d)) t h
  let i : Fin t := ⟨0,ht⟩
  refine ⟨C,w i,sub,(w i).property,?_,?_,?_⟩
  · intro u hu
    obtain ⟨d,hd,hu⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp (common d hd i)).2 u hu
  · intro u hu v hv
    obtain ⟨d,hd,hu⟩ := mem_biUnion.mp hu
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    have lower : h ≤ (centers A (Q d) ∩ centers A (Q e)).card := by
      by_cases de : d=e
      · simpa [de] using hm.trans (rich e (sub he))
      · exact edges d hd e he de
    apply lower.trans
    apply card_le_card_of_injOn (fun x : A => (x:G)+v)
    · intro x hx
      obtain ⟨xd,xe⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp xe).2 v hv, by
        rw [show (x:G)+v+(u-v)=x+u by abel]; exact (mem_filter.mp xd).2 u hu⟩
    · intro x _ y _ xy
      exact Subtype.ext (add_right_cancel xy)
  · calc
      D.card * m^t = ∑ _ ∈ D, m^t := by simp
      _ ≤ _ := sum_le_sum (fun d hd => Nat.pow_le_pow_left (rich d hd) t)
      _ ≤ _ := by simpa using mass

end Erdos142CommonShapes
