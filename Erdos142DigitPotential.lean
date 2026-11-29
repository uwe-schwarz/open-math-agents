import Erdos142QuarticGraph

/-! A finite digit score for avoiding systems of translation-invariant linear
relations. A common total score costs only linearly many classes. -/
namespace Erdos142DigitPotential
open Finset
def lin {k : ℕ} (c z : Fin k → ℤ) : ℤ := ∑ i, c i * z i

/-- Each modular digit relation lifts exactly, and the signed score increases
strictly on every nonconstant column satisfying the relations. -/
structure Certificate {k l : ℕ} (q : ℕ) (A : Finset ℕ)
    (eqs : Fin l → Fin k → ℤ) (c : Fin k → ℤ) (tag : ℕ → ℕ) : Prop where
  zero_sum : ∑ i, c i = 0
  column : ∀ z : Fin k → ℕ, (∀ i, z i ∈ A) →
    (∀ s, (lin (eqs s) (fun i => (z i : ℤ))) % q = 0) →
    (∀ s, lin (eqs s) (fun i => (z i : ℤ)) = 0) ∧
      0 ≤ lin c (fun i => (tag (z i) : ℤ)) ∧
      (lin c (fun i => (tag (z i) : ℤ)) = 0 → ∀ i j, z i = z j)

def words (q : ℕ) (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => ((words q A n) ×ˢ A).image (fun p => q*p.1+p.2)

private theorem decomp {q n x : ℕ} {A : Finset ℕ} (sub : A ⊆ range q)
    (hit : x ∈ words q A (n+1)) : x/q ∈ words q A n ∧ x%q ∈ A := by
  obtain ⟨⟨y,d⟩,mem,rfl⟩ := mem_image.mp hit
  obtain ⟨hy,hd⟩ := mem_product.mp mem
  have small := mem_range.mp (sub hd)
  simpa [Nat.mul_add_div (by omega : 0<q),Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small] using
    And.intro hy hd

theorem card_words {q : ℕ} {A : Finset ℕ} (sub : A ⊆ range q) (n : ℕ) :
    (words q A n).card = A.card^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj : Set.InjOn (fun p : ℕ×ℕ => q*p.1+p.2) (↑((words q A n) ×ˢ A)) := by
      rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
      have aa := mem_range.mp (sub (mem_product.mp hx).2)
      have bb := mem_range.mp (sub (mem_product.mp hy).2)
      change q*x+a=q*y+b at he
      have e := congrArg (·%q) he
      simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt aa,Nat.mod_eq_of_lt bb] at e
      subst b
      simp only [Nat.add_right_cancel_iff] at he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) he) rfl
    rw [words, card_image_of_injOn inj,card_product,ih,pow_succ]

private theorem boundary {q : ℕ} {A : Finset ℕ} (sub : A ⊆ range q) (n : ℕ) :
    words q A n ⊆ range (q^n) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro x hx
    obtain ⟨hu,hd⟩ := decomp sub hx
    have h := mem_range.mp (ih hu)
    have hq := mem_range.mp (sub hd)
    rw [mem_range,pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mp h

def total (q : ℕ) (tag : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => total q tag n (x/q)+tag (x%q)

private theorem rigid {k l q : ℕ} {A : Finset ℕ} {eqs : Fin l → Fin k → ℤ}
    {c : Fin k → ℤ} {tag : ℕ → ℕ} (C : Certificate q A eqs c tag)
    (hq : 0<q) (sub : A ⊆ range q) (n : ℕ) (z : Fin k → ℕ)
    (hit : ∀ i, z i ∈ words q A n) (hz : ∀ s, lin (eqs s) (fun i => (z i : ℤ))=0) :
    0 ≤ lin c (fun i => (total q tag n (z i):ℤ)) ∧
      (lin c (fun i => (total q tag n (z i):ℤ))=0 → ∀ i j, z i=z j) := by
  induction n generalizing z with
  | zero =>
    constructor
    · simp [total,lin]
    · intro _ i j
      exact (mem_singleton.mp (hit i)).trans (mem_singleton.mp (hit j)).symm
  | succ n ih =>
    let u (i : Fin k) := z i/q
    let d (i : Fin k) := z i%q
    have hd (i) : d i∈A := (decomp sub (hit i)).2
    have hu (i) : u i∈words q A n := (decomp sub (hit i)).1
    have split (a : Fin k→ℤ) : lin a (fun i => (z i : ℤ)) =
        (q:ℤ)*lin a (fun i => (u i:ℤ)) + lin a (fun i => (d i:ℤ)) := by
      simp only [lin,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have h : (z i:ℤ)=(d i:ℤ)+(q:ℤ)*(u i:ℤ) := by
        exact_mod_cast (Nat.mod_add_div (z i) q).symm
      rw [h]
      ring
    have modzero (s) : lin (eqs s) (fun i => (d i:ℤ))%(q:ℤ)=0 := by
      have h := split (eqs s)
      rw [hz s] at h
      rw [show lin (eqs s) (fun i => (d i:ℤ)) = -(q:ℤ)*lin (eqs s) (fun i => (u i:ℤ)) by linarith]
      simp
    obtain ⟨ed,nd,zd⟩ := C.column d hd modzero
    have eu (s) : lin (eqs s) (fun i => (u i:ℤ))=0 := by
      have h := split (eqs s)
      rw [hz s,ed s,add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hq.ne')
    obtain ⟨nu,zu⟩ := ih u hu eu
    have score : lin c (fun i => (total q tag (n+1) (z i):ℤ)) =
        lin c (fun i => (total q tag n (u i):ℤ)) + lin c (fun i => (tag (d i):ℤ)) := by
      simp only [lin,total,u,d,Nat.cast_add,mul_add,sum_add_distrib]
    rw [score]
    refine ⟨by omega,?_⟩
    intro h i j
    have e := zu (by omega) i j
    have f := zd (by omega) i j
    calc
      z i = d i + q*u i := (Nat.mod_add_div _ _).symm
      _ = d j + q*u j := by rw [e,f]
      _ = z j := Nat.mod_add_div _ _

/-- All word lengths have a large common-score class on which every tuple
satisfying the given integer linear relations is constant. -/
theorem pack {k l q H : ℕ} {A : Finset ℕ} {eqs : Fin l → Fin k → ℤ}
    {c : Fin k → ℤ} {tag : ℕ → ℕ} (C : Certificate q A eqs c tag)
    (hq : 0<q) (sub : A ⊆ range q) (cap : ∀ d∈A, tag d ≤ H) (n : ℕ) :
    ∃ B ⊆ range (q^n), (∀ z : Fin k → ℕ, (∀ i, z i∈B) →
      (∀ s, lin (eqs s) (fun i => (z i:ℤ))=0) → ∀ i j, z i=z j) ∧
      A.card^n ≤ (n*H+1)*B.card := by
  let bins := range (n*H+1)
  let W := words q A n
  let part := fun t => W.filter (fun x => total q tag n x=t)
  have bound : ∀ m x, x∈words q A m → total q tag m x ≤ m*H := by
    intro m
    induction m with
    | zero => simp [total]
    | succ m ih =>
      intro x hx
      obtain ⟨hu,hd⟩ := decomp sub hx
      simpa only [total,Nat.succ_mul] using Nat.add_le_add (ih _ hu) (cap _ hd)
  have maps (x) (hx : x∈W) : total q tag n x∈bins := mem_range.mpr (by have := bound n x hx; omega)
  obtain ⟨t,_,ht⟩ := bins.exists_max_image (fun t => (part t).card)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨part t,fun x hx => boundary sub n (mem_filter.mp hx).1,?_,?_⟩
  · intro z hz eqs0
    have zero : lin c (fun i => (total q tag n (z i) : ℤ))=0 := by
      unfold lin
      simp only [(mem_filter.mp (hz _)).2, ←sum_mul,C.zero_sum,zero_mul]
    exact (rigid C hq sub n z (fun i => (mem_filter.mp (hz i)).1) eqs0).2 zero
  · calc
      A.card^n = W.card := (card_words sub n).symm
      _ = ∑ j∈bins, (part j).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _j∈bins, (part t).card := sum_le_sum ht
      _ = (n*H+1)*(part t).card := by simp [bins]


section Seven
open Erdos142FlexibleRadix Polynomial

private def alphabet : Finset ℕ := {0,2,5,7}
private def digit (i : Fin 4) : ℕ := ![0,2,5,7] i
private def tag (d : ℕ) : ℕ := if d=0 ∨ d=7 then 1 else 0
private def diff (a b c d e f : ℕ) : ℤ := -(a:ℤ)+5*b-10*c+10*d-5*e+f
private def defect (a b c d e f g : ℕ) : ℤ :=
  -2*(tag a:ℤ)+5*tag b-9*tag c+12*tag d-9*tag e+5*tag f-2*tag g

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem table : ∀ a b c d e f g : Fin 4,
    let A := digit a; let B := digit b; let C := digit c; let D := digit d
    let E := digit e; let F := digit f; let G := digit g
    diff A B C D E F % 36 = 0 → diff B C D E F G % 36 = 0 →
      diff A B C D E F = 0 ∧ diff B C D E F G = 0 ∧
      0 ≤ defect A B C D E F G ∧
      (defect A B C D E F G = 0 → B=A ∧ C=A ∧ D=A ∧ E=A ∧ F=A ∧ G=A) := by decide

private def S : Fin 2 → Fin 7 → ℤ :=
  ![![-1,5,-10,10,-5,1,0], ![0,-1,5,-10,10,-5,1]]
private def weights : Fin 7 → ℤ := ![-2,5,-9,12,-9,5,-2]

private theorem relation0 (z : Fin 7 → ℕ) :
    lin (S 0) (fun i => (z i:ℤ)) = diff (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
  norm_num [lin,S,diff,Fin.sum_univ_succ]
  ring

private theorem relation1 (z : Fin 7 → ℕ) :
    lin (S 1) (fun i => (z i:ℤ)) = diff (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) := by
  norm_num [lin,S,diff,Fin.sum_univ_succ]
  ring

private theorem score (z : Fin 7 → ℕ) :
    lin weights (fun i => (tag (z i):ℤ)) =
      defect (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) := by
  norm_num [lin,weights,defect,Fin.sum_univ_succ]
  ring

private theorem cert : Certificate 36 alphabet S weights tag := by
  constructor
  · decide
  · intro z hz eqs
    have idx (v : ℕ) (hv : v∈alphabet) : ∃t : Fin 4, digit t = v := by
      simp only [alphabet,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    choose u hu using fun i => idx (z i) (hz i)
    have t := table (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)
    simp only [hu] at t
    obtain ⟨h0,h1,pos,flat⟩ := t (by simpa only [relation0,Nat.cast_ofNat] using eqs 0)
      (by simpa only [relation1,Nat.cast_ofNat] using eqs 1)
    refine ⟨?_,(score z).symm ▸ pos,?_⟩
    · intro s
      fin_cases s
      · exact (relation0 z).trans h0
      · exact (relation1 z).trans h1
    · intro zero i j
      obtain ⟨e1,e2,e3,e4,e5,e6⟩ := flat ((score z).symm.trans zero)
      have same (r : Fin 7) : z r=z 0 := by fin_cases r <;> first | rfl | assumption
      exact (same i).trans (same j).symm

/-- Seven-sample quartic trajectories are excluded by a single digit score
at radix 36 with the four digits 0, 2, 5, 7. -/
theorem seven (n : ℕ) :
    ∃B⊆range (36^n), Admits 7 4 0 B ∧ 4^n ≤ (n+1)*B.card := by
  have sub : alphabet ⊆ range 36 := by decide
  have cap (d : ℕ) (_ : d∈alphabet) : tag d ≤ 1 := by unfold tag; split <;> decide
  obtain ⟨B,hB,hflat,hsize⟩ := pack cert (by decide) sub cap n
  refine ⟨B,hB,?_,?_⟩
  · rintro z ⟨p,q,dp,dq,ev⟩ hit
    have zer : q=0 := by simpa using dq
    simp only [zer,eval_zero,mul_zero,add_zero] at ev
    let w (i : Fin 7) := z i.val
    have recu (j : ℕ) (hj : j<2) :
        diff (z j) (z (j+1)) (z (j+2)) (z (j+3)) (z (j+4)) (z (j+5)) = 0 := by
      have rel : -(p.eval (j:ℝ))+5*p.eval ((j+1:ℕ):ℝ)-10*p.eval ((j+2:ℕ):ℝ)
          +10*p.eval ((j+3:ℕ):ℝ)-5*p.eval ((j+4:ℕ):ℝ)+p.eval ((j+5:ℕ):ℝ)=0 := by
        simp only [eval_eq_sum_range' (n:=5) (by omega : p.natDegree<5),sum_range_succ,
          sum_range_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        ring
      rw [←ev j (by omega),←ev (j+1) (by omega),←ev (j+2) (by omega),
        ←ev (j+3) (by omega),←ev (j+4) (by omega),←ev (j+5) (by omega)] at rel
      unfold diff
      exact_mod_cast rel
    have flat := hflat w (fun i => hit i.val i.isLt) (by
      intro s
      fin_cases s
      · exact (relation0 w).trans (recu 0 (by decide))
      · exact (relation1 w).trans (recu 1 (by decide)))
    intro i hi
    exact flat ⟨i,hi⟩ 0
  · have ac : alphabet.card=4 := by decide
    simpa only [ac,mul_one] using hsize

end Seven
end Erdos142DigitPotential
