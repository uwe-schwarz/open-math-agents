import Mathlib

/-! A finite alphabet with a strict midpoint potential has tensor powers
containing large progression-free sets. The loss counts digit histograms. -/

namespace Erdos142CapTransfer

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private noncomputable def histogram {S : Finset G} {n : ℕ} (x : Fin n → S) :
    S → Fin (n+1) := fun a =>
  ⟨(univ.filter fun i => x i = a).card, by
    have h := card_le_card (filter_subset (fun i => x i = a) (univ : Finset (Fin n)))
    simpa using Nat.lt_succ_of_le h⟩

omit [AddCommGroup G] [Fintype G] in
private theorem energy_eq {S : Finset G} {n : ℕ} (f : G → ℝ) (x : Fin n → S) :
    (∑ i, f (x i)) = ∑ a : S, ((histogram x a).val : ℝ)*f a := by
  classical
  calc
    _ = ∑ a : S, ∑ i : Fin n, if x i=a then f a else 0 := by
      rw [sum_comm]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro a _
      simp [histogram, ← sum_filter]

/-- A strict real midpoint potential on S converts its whole n-fold tensor
power into at most (n+1)^|S| progression-free pieces. -/
theorem tensor_cap_bound (S : Finset G) (f : G → ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x ≠ y → 2*f y < f x+f z)
    (n : ℕ) : S.card^n ≤ (n+1)^S.card * addRothNumber (univ : Finset (Fin n → G)) := by
  classical
  let bins := (univ : Finset (S → Fin (n+1)))
  let words := (univ : Finset (Fin n → S))
  let incl : (Fin n → S) → (Fin n → G) := fun x i => x i
  have inj : Function.Injective incl := fun x y eq => by
    funext i
    exact Subtype.ext (congrFun eq i)
  have bound (b : S → Fin (n+1)) :
      (words.filter (fun x => histogram x=b)).card ≤
        addRothNumber (univ : Finset (Fin n → G)) := by
    let C := words.filter (fun x => histogram x=b)
    let value := ∑ a : S, ((b a).val : ℝ)*f a
    have e {x} (hx : x ∈ C) : (∑ i, f (x i))=value := by
      rw [energy_eq, (mem_filter.mp hx).2]
    have free : ThreeAPFree ((C.image incl : Finset (Fin n → G)) : Set (Fin n → G)) := by
      rintro _ hx _ hy _ hz hap
      obtain ⟨x,hxc,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hyc,rfl⟩ := mem_image.mp hy
      obtain ⟨z,hzc,rfl⟩ := mem_image.mp hz
      by_contra hn
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      have eq (i) : (x i : G)+(z i : G)=(y i : G)+(y i : G) := congrFun hap i
      have le (i) : 2*f (y i) ≤ f (x i)+f (z i) := by
        by_cases hh : (x i : G)=(y i : G)
        · have zz : (z i : G)=(y i : G) := add_left_cancel (hh ▸ eq i)
          rw [hh,zz]
          linarith
        · exact (h _ (x i).property _ (y i).property _ (z i).property (eq i) hh).le
      have lt := sum_lt_sum (s := (univ : Finset (Fin n))) (fun i _ => le i)
        ⟨j,mem_univ _,h _ (x j).property _ (y j).property _ (z j).property (eq j) hj⟩
      rw [← mul_sum,sum_add_distrib,e hyc,e hxc,e hzc] at lt
      linarith
    have sz := free.le_addRothNumber (subset_univ _)
    simpa [C,card_image_of_injective _ inj] using sz
  have cards := card_eq_sum_card_fiberwise (s:=words) (t:=bins) (f:=histogram)
    (fun x _ => mem_univ _)
  have total := sum_le_sum (s:=bins) (fun b _ => bound b)
  rw [← cards] at total
  simpa [words,bins,Fintype.card_fun] using total

end Erdos142CapTransfer
