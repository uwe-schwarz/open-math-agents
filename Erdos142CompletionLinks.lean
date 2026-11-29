module
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Completion edges through one exterior site of an integer three-term cap. -/
@[expose] public section

namespace Erdos142CompletionLinks
open Finset

/-- The three possible midpoint roles of a site and two prospective partners. -/
def Completes (z x y : ℤ) : Prop :=
  x + y = 2 * z ∨ z + y = 2 * x ∨ z + x = 2 * y

instance (z x y : ℤ) : Decidable (Completes z x y) := by
  unfold Completes
  infer_instance

def neighbors (A : Finset ℤ) (z x : ℤ) : Finset ℤ :=
  A.filter (fun y => y ≠ x ∧ Completes z x y)

/-- Three different partners for x would themselves form an arithmetic progression. -/
theorem degree_le_two (A : Finset ℤ) (free : ThreeAPFree (A : Set ℤ)) (z x : ℤ) :
    (neighbors A z x).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
  obtain ⟨hc,_,ec⟩ := mem_filter.mp hc
  have na : b + c ≠ a + a := fun e => hab (free hb ha hc e).symm
  have nb : a + c ≠ b + b := fun e => hab (free ha hb hc e)
  have nc : a + b ≠ c + c := fun e => hac (free ha hc hb e)
  rcases ea with ea|ea|ea <;> rcases eb with eb|eb|eb <;> rcases ec with ec|ec|ec <;>
    omega

/-- Each genuine pair is represented in increasing order. -/
def edges (A : Finset ℤ) (z : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun e => e.1 < e.2 ∧ Completes z e.1 e.2)

/-- When deleting t makes an exterior site admissible, at most two progressions
blocked its insertion into the original cap. -/
theorem single_exchange (A : Finset ℤ) (free : ThreeAPFree (A : Set ℤ)) (z t : ℤ)
    (outside : z ∉ A) (after : ThreeAPFree ((insert z (A.erase t) : Finset ℤ) : Set ℤ)) :
    (edges A z).card ≤ 2 := by
  classical
  have incident (e : ℤ × ℤ) (he : e ∈ edges A z) : e.1 = t ∨ e.2 = t := by
    obtain ⟨he,lt,eq⟩ := mem_filter.mp he
    obtain ⟨first,last⟩ := mem_product.mp he
    by_contra! no
    have f : e.1 ∈ (insert z (A.erase t) : Finset ℤ) :=
      mem_insert_of_mem (mem_erase.mpr ⟨no.1,first⟩)
    have l : e.2 ∈ (insert z (A.erase t) : Finset ℤ) :=
      mem_insert_of_mem (mem_erase.mpr ⟨no.2,last⟩)
    have mid := mem_insert_self z (A.erase t)
    have nz : e.1 ≠ z := fun h => outside (h ▸ first)
    have nz' : e.2 ≠ z := fun h => outside (h ▸ last)
    rcases eq with ea | eb | ec
    · exact nz (after f mid l (by omega))
    · exact nz (after mid f l (by omega)).symm
    · exact nz' (after mid l f (by omega)).symm
  let other (e : ℤ × ℤ) := if e.1 = t then e.2 else e.1
  have maps (e) (he : e ∈ edges A z) : other e ∈ neighbors A z t := by
    obtain ⟨member,lt,eq⟩ := mem_filter.mp he
    obtain ⟨first,last⟩ := mem_product.mp member
    rcases incident e he with h|h
    · simp only [other,ite_eq_left h]
      exact mem_filter.mpr ⟨last,by omega,h ▸ eq⟩
    · have ne : e.1 ≠ t := by omega
      simp only [other,ite_eq_right ne]
      refine mem_filter.mpr ⟨first,ne,?_⟩
      unfold Completes at eq ⊢
      omega
  have inj : Set.InjOn other (↑(edges A z) : Set (ℤ × ℤ)) := by
    intro e he f hf same
    have le := (mem_filter.mp he).2.1
    have lf := (mem_filter.mp hf).2.1
    rcases incident e he with e0|e1 <;> rcases incident f hf with f0|f1 <;>
      apply Prod.ext <;> simp only [other] at same <;> split_ifs at same <;> omega
  exact (card_le_card_of_injOn other maps inj).trans (degree_le_two A free z t)

end Erdos142CompletionLinks

namespace Erdos142CompletionSampling
open Finset

/-- The completions through z with all other sites in A. -/
def privateEdges {ι : Type*} [DecidableEq ι] (E : Finset (Finset ι))
    (A : Finset ι) (z : ι) : Finset (Finset ι) :=
  E.filter (fun e => e \ A = {z})

theorem private_sum_le {ι : Type*} [DecidableEq ι] (E : Finset (Finset ι))
    (A sites : Finset ι) : ∑ z ∈ sites, (privateEdges E A z).card ≤ E.card := by
  have dis : (sites : Set ι).PairwiseDisjoint (privateEdges E A) := by
    intro z hz y hy ne
    apply disjoint_left.mpr
    intro e ez ey
    have eq := (mem_filter.mp ez).2.symm.trans (mem_filter.mp ey).2
    exact ne (singleton_inj.mp eq)
  rw [←card_biUnion dis]
  exact card_le_card (fun e he => by
    obtain ⟨_,_,hz⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hz).1)

/-- A sparse leaf can contain many sites outside a given cap only if many
of those sites have a small number of completions. -/
theorem cold_budget {ι : Type*} [DecidableEq ι] (E : Finset (Finset ι))
    (A V : Finset ι) (T : ℕ) :
    T * (V \ A).card ≤
      T * ((V \ A).filter (fun z => (privateEdges E A z).card < T)).card + E.card := by
  let X := V \ A
  let cold := fun z => (privateEdges E A z).card < T
  let hot := X.filter (fun z => ¬ cold z)
  have lower : T * hot.card ≤ E.card := calc
    T * hot.card = ∑ z ∈ hot, T := by simp [mul_comm]
    _ ≤ ∑ z ∈ hot, (privateEdges E A z).card := sum_le_sum fun z hz =>
      Nat.le_of_not_gt (mem_filter.mp hz).2
    _ ≤ E.card := private_sum_le E A hot
  have split : (X.filter cold).card + hot.card = X.card :=
    card_filter_add_card_filter_not cold
  change T * X.card ≤ T * (X.filter cold).card + E.card
  rw [←split, Nat.mul_add]
  exact Nat.add_le_add_left lower _

end Erdos142CompletionSampling
