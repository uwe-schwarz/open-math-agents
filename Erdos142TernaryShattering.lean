import Mathlib

/-! # An exponential form of the ternary shattering bound

A family on n ternary coordinates of shattering dimension at most d satisfies
|F| z^d ≤ (2+z)^n for 0 < z ≤ 1. The two terms in the recursion count the
union and the common intersection of the three first-coordinate sections. -/
namespace Erdos142TernaryShattering
open Finset
open scoped Classical

abbrev Word (n : ℕ) := Fin n→Fin 3

def Shatters {n : ℕ} (F : Finset (Word n)) (S : Finset (Fin n)) : Prop :=
  ∀w : Word n, ∃v∈F, ∀i∈S,v i=w i

private def sectionAt {n : ℕ} (F : Finset (Word (n+1))) (a : Fin 3) : Finset (Word n) :=
  univ.filter fun w=>Fin.cons a w∈F

private def anyAt {n : ℕ} (F : Finset (Word (n+1))) :=
  sectionAt F 0 ∪ sectionAt F 1 ∪ sectionAt F 2

private def everyAt {n : ℕ} (F : Finset (Word (n+1))) :=
  sectionAt F 0 ∩ sectionAt F 1 ∩ sectionAt F 2

private theorem any_mem {n : ℕ} {F : Finset (Word (n+1))} {v : Word n} :
    v∈anyAt F ↔ ∃a : Fin 3, Fin.cons a v∈F := by
  simp only [anyAt,sectionAt,mem_union,mem_filter,mem_univ,true_and]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨a,ha⟩
    fin_cases a <;> tauto

private theorem every_mem {n : ℕ} {F : Finset (Word (n+1))} {v : Word n} :
    v∈everyAt F ↔ ∀a : Fin 3, Fin.cons a v∈F := by
  simp only [everyAt,sectionAt,mem_inter,mem_filter,mem_univ,true_and]
  constructor
  · intro h a
    fin_cases a <;> tauto
  · intro h; exact ⟨⟨h 0,h 1⟩,h 2⟩

private theorem extend_any {n : ℕ} {F : Finset (Word (n+1))} {S : Finset (Fin n)}
    (h : Shatters (anyAt F) S) : Shatters F (S.image Fin.succ) := by
  intro w
  obtain ⟨v,hv,line⟩ := h (fun i=>w i.succ)
  obtain ⟨a,ha⟩ := any_mem.mp hv
  refine ⟨Fin.cons a v,ha,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simpa using line j hj

private theorem extend_every {n : ℕ} {F : Finset (Word (n+1))} {S : Finset (Fin n)}
    (h : Shatters (everyAt F) S) : Shatters F (insert 0 (S.image Fin.succ)) := by
  intro w
  obtain ⟨v,hv,line⟩ := h (fun i=>w i.succ)
  refine ⟨Fin.cons (w 0) v,every_mem.mp hv (w 0),?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using line j hj

private theorem card_sections {n : ℕ} (F : Finset (Word (n+1))) :
    F.card≤2*(anyAt F).card+(everyAt F).card := by
  have fib (a : Fin 3) : (sectionAt F a).card=(F.filter (fun f=>f 0=a)).card := by
    apply card_bij (s:=sectionAt F a) (t:=F.filter fun f=>f 0=a) (fun w _=>(Fin.cons a w : Word (n+1)))
    · intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2,by simp⟩
    · intro x _ y _ h
      funext i
      simpa using congrFun h i.succ
    · intro w hw
      obtain ⟨inside,head⟩ := mem_filter.mp hw
      have e : Fin.cons a (fun i=>w i.succ)=w := by
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa using head.symm
        · simp
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,e ▸ inside⟩,e⟩
  have eq := card_eq_sum_card_fiberwise (f:=fun w : Word (n+1)=>w 0) (s:=F)
    (t:=(univ : Finset (Fin 3))) (fun _ _=>mem_univ _)
  simp only [←fib,Fin.sum_univ_succ,Fin.succ_zero_eq_one,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at eq
  let X := sectionAt F 0
  let Y := sectionAt F 1
  let Z := sectionAt F 2
  change F.card=X.card+(Y.card+Z.card) at eq
  change F.card≤2*(X∪Y∪Z).card+(X∩Y∩Z).card
  let U := (X∩Y)∪((X∪Y)∩Z)
  have sub : U⊆X∪Y∪Z := by intro x hx; simp_all only [U,mem_union,mem_inter]; tauto
  have same : (X∩Y)∩((X∪Y)∩Z)=X∩Y∩Z := by ext x; simp only [mem_inter,mem_union]; tauto
  have e1 := card_union_add_card_inter X Y
  have e2 := card_union_add_card_inter (X∪Y) Z
  have e3 := card_union_add_card_inter (X∩Y) ((X∪Y)∩Z)
  rw [same] at e3
  have le := card_le_card sub
  dsimp only [U] at le
  omega

/-- A small-dimensional family has a small fraction of the ternary cube.
The choice z = √(d/n) gives the exponential rate 2^n exp(o(n)) when d=o(n). -/
theorem cardinal {n d : ℕ} (F : Finset (Word n))
    (dim : ∀S, Shatters F S → S.card≤d) {z : ℝ} (pos : 0<z) (small : z≤1) :
    (F.card:ℝ)*z^d ≤ (2+z)^n := by
  induction n generalizing d with
  | zero =>
    have f := card_le_univ F
    simp [Word] at f
    have hp := pow_le_one₀ pos.le small (n:=d)
    calc
      (F.card:ℝ)*z^d ≤ 1*1 := mul_le_mul (by exact_mod_cast f) hp (by positivity) (by positivity)
      _ = (2+z)^0 := by simp
  | succ n ih =>
    have du (S : Finset (Fin n)) (h : Shatters (anyAt F) S) : S.card≤d := by
      simpa only [card_image_of_injective _ (Fin.succ_injective n)] using dim _ (extend_any h)
    have de (S : Finset (Fin n)) (h : Shatters (everyAt F) S) : S.card+1≤d := by
      have zero : 0∉S.image Fin.succ := by simp
      simpa only [card_insert_of_notMem zero,card_image_of_injective _ (Fin.succ_injective n)] using
        dim _ (extend_every h)
    have c : (F.card:ℝ)≤2*(anyAt F).card+(everyAt F).card := by exact_mod_cast card_sections F
    have a := ih (anyAt F) du
    cases d with
    | zero =>
      have empty : everyAt F=∅ := by
        by_contra ne
        obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
        have h := de ∅ (fun _=>⟨v,hv,by simp⟩)
        simp at h
      rw [empty,card_empty,Nat.cast_zero,add_zero] at c
      simp only [pow_zero,mul_one,pow_succ] at a ⊢
      have p : 0≤(2+z)^n*z := by positivity
      linarith
    | succ d =>
      have b := ih (everyAt F) (d:=d) (fun S h=>by have := de S h; omega)
      have part := mul_le_mul_of_nonneg_right c (by positivity : 0≤z^(d+1))
      have gain := mul_le_mul_of_nonneg_right b pos.le
      rw [pow_succ (2+z)]
      nlinarith only [a,part,gain,pow_succ z d]
end Erdos142TernaryShattering
