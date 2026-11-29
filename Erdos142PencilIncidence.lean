import Mathlib

/-! The sharp exponential-moment upper bound for the intersection of a
chosen set of pivot directions with the pencil at a uniform projective point. -/
noncomputable section
namespace Erdos142PencilIncidence
open Finset
open scoped Classical

private theorem expand {ι : Type*} (P : Finset ι) (t : ℝ) :
    (1+t)^P.card = ∑ J∈P.powerset,t^J.card := by
  simpa only [prod_const] using prod_one_add (f:=fun _ : ι => t) P

private theorem restricted {ι : Type*} [DecidableEq ι] (P B : Finset ι) (t : ℝ) :
    (1+t)^(P∩B).card = ∑ J∈P.powerset, if J⊆B then t^J.card else 0 := by
  rw [expand,←sum_filter]
  congr 1
  ext J
  simp

private theorem one_sum {ι : Type*} (P : Finset ι) (t : ℝ) :
    (∑ J∈P.powerset, if J.card=1 then t^J.card else 0) = P.card*t := by
  rw [←sum_filter,←powersetCard_eq_filter]
  have per : ∀ J∈P.powersetCard 1, t^J.card=t := by
    intro J h; rw [(mem_powersetCard.mp h).2,pow_one]
  rw [sum_congr rfl per,sum_const,card_powersetCard,nsmul_eq_mul]; simp

/-- In a projective plane of order q one line contains q+1 points and any two
distinct lines share just one. The same bound only needs the corresponding
upper bounds. It applies to every finite choice P of pivot lines. -/
theorem envelope {ι V : Type*} [DecidableEq ι] [Fintype V] [Nonempty V]
    (D : V→Finset ι) (P : Finset ι) (q : ℕ)
    (single : ∀ j∈P,(univ.filter (fun v=>j∈D v)).card≤q+1)
    (pair : ∀ i∈P,∀ j∈P,i≠j → (univ.filter (fun v=>i∈D v ∧ j∈D v)).card≤1)
    {t : ℝ} (tn : 0≤t) :
    (∑v : V,(1+t)^(P∩D v).card) ≤ Fintype.card V+q*P.card*t+((1+t)^P.card-1) := by
  classical
  let H := Fintype.card V
  have hpos : (1:ℝ)≤H := by exact_mod_cast Fintype.card_pos (α:=V)
  have covers (J : Finset ι) (hj : J∈P.powerset) :
      ((univ.filter (fun v=>J⊆D v)).card:ℝ) ≤
      1+(if J=∅ then (H:ℝ)-1 else 0)+(if J.card=1 then (q:ℝ) else 0) := by
    by_cases empty : J=∅
    · simp [empty,H]
    by_cases one : J.card=1
    · obtain ⟨j,eq⟩ := card_eq_one.mp one
      have jp : j∈P := (mem_powerset.mp hj) (by simp [eq])
      simpa [eq,add_comm] using (show ((univ.filter (fun v=>j∈D v)).card:ℝ)≤(q:ℝ)+1 by
        exact_mod_cast single j jp)
    · have j2 : 1<J.card := by have := (nonempty_iff_ne_empty.mpr empty).card_pos; omega
      obtain ⟨i,hi,j,hj',ne⟩ := one_lt_card.mp j2
      have sub : (univ.filter (fun v=>J⊆D v))⊆univ.filter (fun v=>i∈D v ∧ j∈D v) := by
        intro v hv; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2 hi,(mem_filter.mp hv).2 hj'⟩
      have b := (card_le_card sub).trans (pair i ((mem_powerset.mp hj) hi) j ((mem_powerset.mp hj) hj') ne)
      simp only [empty,one,ite_false,add_zero]
      exact_mod_cast b
  simp_rw [restricted P _ t]
  rw [sum_comm]
  calc
    _ ≤ ∑J∈P.powerset, (1+(if J=∅ then (H:ℝ)-1 else 0)+
          (if J.card=1 then (q:ℝ) else 0))*t^J.card := by
      apply sum_le_sum
      intro J hJ
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (covers J hJ) (pow_nonneg tn _)
    _ = _ := by
      simp only [add_mul,one_mul,sum_add_distrib,←expand,ite_mul,zero_mul]
      have single_sum := congrArg (fun z : ℝ=>(q:ℝ)*z) (one_sum P t)
      simp only [mul_sum,mul_ite,mul_zero] at single_sum
      rw [single_sum]
      simp [H]; ring

end Erdos142PencilIncidence
