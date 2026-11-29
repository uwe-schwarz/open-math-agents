import Erdos142SumCoupling

/-! A restricted sum and a restricted difference of the same two sets
cannot both have small supports if together they retain enough pairs. -/
noncomputable section
namespace Erdos142RestrictedTriangle
open Finset Erdos142General
open scoped Pointwise Classical

def plusHits (A : Finset ℕ) (B D : Finset ℤ) : ℕ :=
  ∑ x∈A, (B.filter (fun w=> w+(x:ℤ)∈D)).card

def minusHits (A : Finset ℕ) (B E : Finset ℤ) : ℕ :=
  ∑ x∈A, (B.filter (fun w=> w-(x:ℤ)∈E)).card

def witnesses (D E : Finset ℤ) (s : ℕ) : ℕ :=
  ((D ×ˢ E).filter (fun z=>z.1-z.2=(s:ℤ))).card

private theorem total_witnesses (S : Finset ℕ) (D E : Finset ℤ) :
    (∑ s∈S,witnesses D E s) ≤ D.card*E.card := by
  let T := S.image Int.ofNat
  have h := sum_card_fiberwise_eq_card_filter (D ×ˢ E) T (fun q=>q.1-q.2)
  have inj : Set.InjOn Int.ofNat ↑S := fun _ _ _ _ eq => Int.ofNat_inj.mp eq
  rw [show T=S.image Int.ofNat by rfl,sum_image inj] at h
  calc
    _ = ((D ×ˢ E).filter (fun q=>q.1-q.2∈T)).card := h
    _ ≤ (D ×ˢ E).card := card_filter_le ..
    _ = _ := card_product _ _

private theorem match_count (A : Finset ℕ) (B D E : Finset ℤ) (σ : ℕ→ℕ)
    (stable : ∀ x∈A, σ x∈A ∧ σ (σ x)=x) :
    plusHits A B D + minusHits A B E ≤ A.card*B.card +
        ∑ x∈A,min B.card (witnesses D E (x+σ x)) := by
  let P (x : ℕ) := B.filter (fun w=>w+(x:ℤ)∈D)
  let M (x : ℕ) := B.filter (fun w=>w-(x:ℤ)∈E)
  have perm : (∑ x∈A,(M (σ x)).card)=∑ x∈A,(M x).card := by
    apply sum_bij' (fun x _=>σ x) (fun x _=>σ x)
    · exact fun x hx=>(stable x hx).1
    · exact fun x hx=>(stable x hx).1
    · exact fun x hx=>(stable x hx).2
    · exact fun x hx=>(stable x hx).2
    · intros; rfl
  have each (x : ℕ) : (P x).card+(M (σ x)).card≤ B.card+min B.card (witnesses D E (x+σ x)) := by
    have cover : P x∪M (σ x)⊆B := union_subset (filter_subset ..) (filter_subset ..)
    have sub : P x∩M (σ x)⊆B := inter_subset_left.trans (filter_subset ..)
    have pairs : (P x∩M (σ x)).card≤witnesses D E (x+σ x) := by
      apply card_le_card_of_injOn (fun w : ℤ=>(w+x,w-σ x))
      · intro w hw
        obtain ⟨a,b⟩ := mem_inter.mp hw
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩,by push_cast; ring⟩
      · intro u _ v _ eq
        simpa using congrArg Prod.fst eq
    rw [←card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card cover) (le_min (card_le_card sub) pairs)
  have h := sum_le_sum (s:=A) (fun x _=>each x)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,perm,plusHits,minusHits,P,M] using h

/-- A finite simultaneous bound at arbitrary cost levels. The function
counts possible witnesses of a sum in the two prescribed supports. -/
theorem restricted {k : ℕ} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A)
    (B D E : Finset ℤ) :
    ∃ σ : ℕ→ℕ, (plusHits A B D + minusHits A B E ≤ A.card*B.card +
        ∑ x∈A,min B.card (witnesses D E (x+σ x))) ∧
      ∀ t : ℕ, 0<t → ∃ m, t*m≤D.card*E.card ∧
        (A.filter (fun x=>t≤min B.card (witnesses D E (x+σ x)))).card ≤ 2*r k (32*m) := by
  let J (s : ℕ) := min B.card (witnesses D E s)
  obtain ⟨σ,maps,level⟩ := Erdos142SumCoupling.levels hk A cap (fun s=>(J s:ℝ))
  refine ⟨σ,match_count A B D E σ maps,?_⟩
  intro t _
  let U := (A+A).filter (fun s=>t≤J s)
  have low : t*U.card≤∑ s∈A+A,witnesses D E s := calc
    _ = ∑ _s∈U,t := by simp [mul_comm]
    _ ≤ ∑ s∈U,witnesses D E s := sum_le_sum (fun s hs=>(mem_filter.mp hs).2.trans (min_le_right ..))
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  refine ⟨U.card,low.trans (total_witnesses _ _ _),?_⟩
  simpa only [Nat.cast_le,J,U] using level t

/-- If the two restricted pair counts exceed the total number of input
pairs by P, then N P² is bounded by a constant times |B||D||E|r_k(N)²
for a progression-free subset of the length-N interval. -/
theorem square {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A)
    (B D E : Finset ℤ) :
    (N:ℝ)*((plusHits A B D + minusHits A B E - A.card*B.card : ℕ):ℝ)^2 ≤
      32*(A.card+28*(r k N:ℝ))^2*B.card*D.card*E.card := by
  let J (s : ℕ) := min B.card (witnesses D E s)
  have per (s : ℕ) : (J s)^2≤B.card*witnesses D E s := by
    rw [pow_two]
    exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have momentNat : (∑ s∈A+A,(J s)^2)≤B.card*(D.card*E.card) := calc
    _ ≤ _ := sum_le_sum (fun s _=>per s)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (total_witnesses _ _ _)
  have moment : (∑ s∈A+A,(J s:ℝ)^2)≤B.card*(D.card*E.card:ℝ) := by exact_mod_cast momentNat
  let e := plusHits A B D + minusHits A B E - A.card*B.card
  have cheap {τ : ℝ} (pos : 0<τ) (budget : 32*(B.card*(D.card*E.card:ℝ)) ≤ N*τ^2) :
      (e:ℝ) ≤ τ*(A.card+28*r k N) := by
    obtain ⟨σ,stable,low⟩ := Erdos142SumCoupling.cost hk A cap (fun s=>(J s:ℝ))
      (fun _ _=>Nat.cast_nonneg _) pos ((mul_le_mul_of_nonneg_left moment (by norm_num)).trans budget)
    have m := match_count A B D E σ stable
    have er : e ≤ ∑ x∈A,J (x+σ x) := by dsimp [e,J]; omega
    exact (show (e:ℝ)≤∑ x∈A,(J (x+σ x):ℝ) by exact_mod_cast er).trans low
  by_cases n : N=0
  · subst N; simp; positivity
  have nr : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n
  by_cases z : B.card*(D.card*E.card)=0
  · have none (s) (hs : s∈A+A) : J s=0 := by
      have a := (single_le_sum (s:=A+A) (f:=fun s=>(J s)^2) (fun _ _=>Nat.zero_le _) hs).trans momentNat
      rw [z] at a; simpa using a
    obtain ⟨σ,stable,_⟩ := Erdos142SumCoupling.greedy (fun _=>0) A
    have er := match_count A B D E σ stable
    have eq : (∑ x∈A,J (x+σ x))=0 := sum_eq_zero (fun x hx=>none _ (add_mem_add hx (stable x hx).1))
    change _≤_+∑ x∈A,J (x+σ x) at er
    rw [eq,add_zero] at er
    rw [Nat.sub_eq_zero_of_le er]
    simp; positivity
  let τ := Real.sqrt (32*(B.card*(D.card*E.card:ℝ))/N)
  have jp : 0<(B.card:ℝ)*(D.card*E.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have tp : 0<τ := Real.sqrt_pos.mpr (by positivity)
  have ts : τ^2=32*(B.card*(D.card*E.card:ℝ))/N := Real.sq_sqrt (by positivity)
  have teq : N*τ^2=32*(B.card*(D.card*E.card:ℝ)) := by rw [ts]; field_simp
  have h := pow_le_pow_left₀ (Nat.cast_nonneg e) (cheap tp teq.ge) 2
  rw [mul_pow] at h
  change (N:ℝ)*(e:ℝ)^2≤_
  calc
    _ ≤ N*(τ^2*(A.card+28*(r k N:ℝ))^2) := mul_le_mul_of_nonneg_left h nr.le
    _ = _ := by rw [←mul_assoc,teq]; ring

end Erdos142RestrictedTriangle
