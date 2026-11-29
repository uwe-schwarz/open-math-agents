import Erdos142SumsetModel

/-! Quantitative lower bounds for the number of sites supporting most pair sums,
including simultaneous control of signed differences. -/

namespace Erdos142PopularSumset
open Finset Erdos142General
open scoped Pointwise

/-- The number of partners at which a prescribed pair constraint fails. -/
def missing (A : Finset ℕ) (ok : ℕ → ℕ → Prop) [DecidableRel ok] (x : ℕ) : ℕ :=
  (A.filter (fun b => ¬ok x b)).card

private theorem trim (A : Finset ℕ) (charge : ℕ → ℕ)
    (cost : 8*(∑ x ∈ A,charge x)≤A.card^2) :
    ∃ D⊆A, A.card≤2*D.card ∧ ∀ x∈D, 4*charge x≤A.card := by
  classical
  let D := A.filter (fun x => 4*charge x≤A.card)
  have sub : D⊆A := filter_subset _ _
  refine ⟨D,sub,?_,fun _ h => (mem_filter.mp h).2⟩
  have h : (A\D).card*A.card ≤ 4*(∑x∈A,charge x) := calc
    _ = ∑_x∈A\D,A.card := by simp
    _ ≤ ∑x∈A\D,4*charge x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨ha,hd⟩ := mem_sdiff.mp hx
      by_contra! small
      exact hd (mem_filter.mpr ⟨ha,by omega⟩)
    _ = 4*∑x∈A\D,charge x := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (by intros; omega))
  have count := card_sdiff_add_card_eq_card sub
  by_cases pos : 0<A.card
  · have h' : (2*(A\D).card)*A.card ≤ A.card*A.card := by nlinarith
    have := Nat.le_of_mul_le_mul_right h' pos
    omega
  · omega

private theorem fiber_bound {U V : Type*} [DecidableEq V] (F : Finset U) (S : Finset V)
    (score : U → V) (c w : ℕ)
    (h : ∀ s∈S, w≤c*(F.filter (fun z => score z=s)).card) :
    S.card*w ≤ c*F.card := calc
  _ = ∑ _s∈S, w := by simp
  _ ≤ ∑s∈S,c*(F.filter (fun z => score z=s)).card := sum_le_sum h
  _ = c*(F.filter (fun z => score z∈S)).card := by
    rw [←mul_sum,sum_card_fiberwise_eq_card_filter]
  _ ≤ _ := Nat.mul_le_mul_left _ (card_filter_le ..)

private theorem trim_cap {k : ℕ} (hk : 3≤k) {A D : Finset ℕ} (cap : APFree k A)
    (sub : D⊆A) (large : A.card≤2*D.card) :
    A.card≤4*r k (32*(D+D).card) := by
  have bound := Erdos142SumsetModel.sumset_bound hk D
    (fun a d hit => cap a d fun j hj => sub (hit j hj))
  omega

/-- If at least 15/16 of all ordered pair sums belong to T, there is a cap
model of size M with the cubic popular-sumset bound stated below. -/
theorem plus {k : ℕ} (hk : 3≤k) (A T : Finset ℕ) (cap : APFree k A)
    (few : 16*(∑x∈A, missing A (fun a b => a+b∈T) x)≤A.card^2) :
    ∃ M, A.card≤4*r k (32*M) ∧ M*A.card^2≤4*T.card^3 := by
  classical
  let bad (x : ℕ) := A.filter (fun b => x+b∉T)
  change 16*(∑x∈A,(bad x).card)≤A.card^2 at few
  obtain ⟨D,sub,large,good⟩ := trim A (fun x => (bad x).card) (by omega)
  refine ⟨(D+D).card,trim_cap hk cap sub large,?_⟩
  let F := T ×ˢ (T ×ˢ T)
  let score (z : ℕ × ℕ × ℕ) := z.1+z.2.2-z.2.1
  have bound := fiber_bound F (D+D) score 4 (A.card^2) (by
    intro s hs
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    let B := (A ×ˢ A).filter (fun bd => bd.1+bd.2∉T)
    let E := ((bad x) ×ˢ A) ∪ B ∪ (A ×ˢ (bad y))
    let G := (A ×ˢ A)\E
    have bcount : B.card=∑v∈A,(bad v).card := by
      simp [B,bad,card_filter,sum_product]
    have loss : E.card ≤ (bad x).card*A.card+B.card+A.card*(bad y).card :=
      (card_union_le _ _).trans (by
        have hu := card_union_le ((bad x) ×ˢ A) B
        simpa only [card_product] using Nat.add_le_add_right hu (A ×ˢ bad y).card)
    have total := card_le_card_sdiff_add_card (s:=A ×ˢ A) (t:=E)
    change (A ×ˢ A).card≤G.card+E.card at total
    rw [card_product] at total
    have row₁ := Nat.mul_le_mul_right A.card (good x hx)
    have row₂ := Nat.mul_le_mul_left A.card (good y hy)
    have gcount : A.card^2≤4*G.card := by rw [bcount] at loss; nlinarith
    apply gcount.trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun bd : ℕ × ℕ => (x+bd.1,bd.1+bd.2,bd.2+y))
    · intro bd hbd
      obtain ⟨inA,out⟩ := mem_sdiff.mp hbd
      obtain ⟨hb,hd⟩ := mem_product.mp inA
      have h₁ : x+bd.1∈T := by
        by_contra no
        exact out (mem_union_left _ (mem_union_left _ (mem_product.mpr
          ⟨mem_filter.mpr ⟨hb,no⟩,hd⟩)))
      have h₂ : bd.1+bd.2∈T := by
        by_contra no
        exact out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨inA,no⟩)))
      have h₃ : bd.2+y∈T := by
        by_contra no
        exact out (mem_union_right _ (mem_product.mpr ⟨hb,mem_filter.mpr
          ⟨hd,by simpa [add_comm] using no⟩⟩))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩,
        by dsimp [score]; omega⟩
    · intro b _ d _ eqn
      have p := congrArg Prod.fst eqn
      have q := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) eqn
      dsimp at p q
      exact Prod.ext (by omega) (by omega))
  simpa only [F,card_product,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using bound

/-- Simultaneous concentration of the ordered sums and signed differences
gives a two-edge representation of every sum on a large induced subcap. -/
theorem signed {k : ℕ} (hk : 3≤k) (A T : Finset ℕ) (U : Finset ℤ) (cap : APFree k A)
    (few : 8*(∑ x∈A, (missing A (fun a b => a+b∈T) x +
      missing A (fun a b => (a:ℤ)-b∈U) x))≤A.card^2) :
    ∃ M, A.card≤4*r k (32*M) ∧ M*A.card≤2*T.card*U.card := by
  classical
  let p (x : ℕ) := A.filter (fun b => x+b∉T)
  let u (x : ℕ) := A.filter (fun b : ℕ => (x:ℤ)-(b:ℤ)∉U)
  change 8*(∑x∈A,((p x).card+(u x).card))≤A.card^2 at few
  obtain ⟨D,sub,large,good⟩ := trim A (fun x => (p x).card+(u x).card) few
  refine ⟨(D+D).card,trim_cap hk cap sub large,?_⟩
  let F := T ×ˢ U
  let score (z : ℕ × ℤ) := ((z.1:ℤ)+z.2).toNat
  have bound := fiber_bound F (D+D) score 2 A.card (by
    intro s hs
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    let G := A\(p x ∪ u y)
    have total := card_le_card_sdiff_add_card (s:=A) (t:=p x ∪ u y)
    have loss := card_union_le (p x) (u y)
    have gx := good x hx
    have gy := good y hy
    have gc : A.card≤2*G.card := by dsimp [G]; omega
    apply gc.trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun b : ℕ => (x+b,(y:ℤ)-b))
    · intro b hb
      obtain ⟨ha,hb'⟩ := mem_sdiff.mp hb
      have h₁ : x+b∈T := by
        by_contra no
        exact hb' (mem_union_left _ (mem_filter.mpr ⟨ha,no⟩))
      have h₂ : (y:ℤ)-b∈U := by
        by_contra no
        exact hb' (mem_union_right _ (mem_filter.mpr ⟨ha,no⟩))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,by dsimp [score]; omega⟩
    · intro a _ b _ eqn
      exact Nat.add_left_cancel (congrArg Prod.fst eqn))
  simpa [F,Nat.mul_assoc] using bound

/-- At a fixed fraction of an interval maximum, the model size in either
estimate is at least a fixed fraction of the original interval length. -/
theorem model_width {k N M j R : ℕ} (hk : 3≤k) (size : R≤4*r k (32*M))
    (large : 4*r k N<2^j*R) : N<3^j*(32*M) := by
  have grow (i w : ℕ) : 2^i*r k w≤r k (3^i*w) := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*w))
  by_contra! small
  have h := (grow j (32*M)).trans (r_mono k small)
  have z := Nat.mul_le_mul_left (2^j) size
  nlinarith

end Erdos142PopularSumset
