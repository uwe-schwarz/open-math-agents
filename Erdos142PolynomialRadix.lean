import Erdos142EightRadix
import Erdos142PolynomialShell

/-! Balanced integer relations in digit packings, and a counting lemma
for stacking a finite family of squared radii in any radix. -/

namespace Erdos142PolynomialRadix

open Finset

/-- Any balanced equality between two sums of at most M digits lifts from
packed integers in base M*b to every digit coordinate. -/
theorem reflect_weights {n b M : ℕ} (hb : 0 < b) (hM : 0 < M)
    {ι : Type*} [Fintype ι] (p q : ι → ℕ) (x : ι → Fin n → ℕ)
    (hx : ∀ j, x j ∈ Behrend.box n b) (hp : ∑ j, p j ≤ M) (hq : ∑ j, q j ≤ M)
    (he : ∑ j, p j*Behrend.map (M*b) (x j) = ∑ j, q j*Behrend.map (M*b) (x j)) :
    ∀ i, ∑ j, p j * x j i = ∑ j, q j * x j i := by
  classical
  let combo (w : ι → ℕ) := ∑ j, w j • x j
  have eval (w : ι → ℕ) (i : Fin n) : combo w i = ∑ j, w j * x j i := by
    simp [combo,Finset.sum_apply,nsmul_eq_mul]
  have small (w : ι → ℕ) (hw : ∑ j, w j ≤ M) (i : Fin n) : combo w i < M*b := by
    rw [eval]
    calc
      _ ≤ ∑ j, w j*(b-1) := sum_le_sum fun j _ =>
        Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Behrend.mem_box.mp (hx j) i))
      _ = (∑ j, w j)*(b-1) := by rw [sum_mul]
      _ ≤ M*(b-1) := Nat.mul_le_mul_right _ hw
      _ < M*b := Nat.mul_lt_mul_of_pos_left (by omega) hM
  have packed : Behrend.map (M*b) (combo p) = Behrend.map (M*b) (combo q) := by
    simp only [combo,map_sum,map_nsmul]
    exact he
  have hv : combo p=combo q := Behrend.map_injOn (small p hp) (small q hq) packed
  intro i
  simpa only [eval] using congrFun hv i

/-- A translate of a set S of admissible radii selects many packed
digit vectors. The returned offset and witnesses retain their actual radii. -/
theorem stack_radii (n b M K : ℕ) (hM : 0 < M) (S : Finset ℕ) (hS : S ⊆ range K) :
    ∃ (t : ℕ) (A : Finset ℕ), A ⊆ range ((M*b)^n) ∧
      (∀ a ∈ A, ∃ x ∈ Behrend.box n b, ∃ s ∈ S,
        Behrend.map (M*b) x = a ∧ (∑ i, (x i)^2)+K=t+s) ∧
      b^n*S.card ≤ (n*(b-1)^2+K+1)*A.card := by
  classical
  let X := (Behrend.box n b) ×ˢ S
  let W := n*(b-1)^2+K+1
  let offset (v : (Fin n → ℕ) × ℕ) := (∑ i, (v.1 i)^2)+K-v.2
  let fiber (t : ℕ) := X.filter (fun v => offset v=t)
  let pack (v : (Fin n → ℕ) × ℕ) := Behrend.map (M*b) v.1
  have well (v) (hv : v∈X) : offset v ∈ range W := by
    obtain ⟨hb,hs⟩ := mem_product.mp hv
    have he := Behrend.sum_sq_le_of_mem_box hb
    exact mem_range.mpr (by unfold offset W; omega)
  obtain ⟨t,_,ht⟩ := (range W).exists_max_image (fun t => (fiber t).card)
    (by dsimp [W]; exact nonempty_range_add_one)
  let A := (fiber t).image pack
  have data {v} (hv : v∈fiber t) : v.1∈Behrend.box n b ∧ v.2∈S ∧
      (∑ i, (v.1 i)^2)+K=t+v.2 := by
    obtain ⟨hm,ho⟩ := mem_filter.mp hv
    obtain ⟨hx,hs⟩ := mem_product.mp hm
    have hr := mem_range.mp (hS hs)
    dsimp [offset] at ho
    exact ⟨hx,hs,by omega⟩
  have cap (x : Fin n → ℕ) (hx : x∈Behrend.box n b) (i : Fin n) : x i < M*b :=
    (Behrend.mem_box.mp hx i).trans_le (Nat.le_mul_of_pos_left b hM)
  have inj : (fiber t : Set ((Fin n → ℕ) × ℕ)).InjOn pack := by
    intro u hu v hv he
    obtain ⟨hux,_,huo⟩ := data hu
    obtain ⟨hvx,_,hvo⟩ := data hv
    have hx : u.1=v.1 := Behrend.map_injOn (cap _ hux) (cap _ hvx) he
    rw [hx] at huo
    exact Prod.ext hx (by omega)
  refine ⟨t,A,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Erdos142Eight.map_lt_pow (cap _ (data hu).1))
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hs,hlevel⟩ := data hu
    exact ⟨u.1,hx,u.2,hs,rfl,hlevel⟩
  · have hc : A.card=(fiber t).card := card_image_of_injOn inj
    calc
      _ = X.card := by simp [X]
      _ = ∑ j ∈ range W, (fiber j).card := card_eq_sum_card_fiberwise well
      _ ≤ ∑ _j ∈ range W, (fiber t).card := sum_le_sum ht
      _ = _ := by simp [W,hc]

/-- Some translated subinterval of any shorter requested length retains
the indicated share of the packed set. -/
theorem crop {A : Finset ℕ} {P N : ℕ} (hN : 0 < N) (hp : N ≤ P) (hA : A ⊆ range P) :
    ∃ (t : ℕ) (T : Finset ℕ), T ⊆ range N ∧ (∀ z ∈ T, z+t∈A) ∧
      N*A.card ≤ 2*P*T.card := by
  classical
  let blocks := range (P/N+1)
  let part (t : ℕ) := A.filter (fun v => v/N=t)
  obtain ⟨t,_,ht⟩ := blocks.exists_max_image (fun t => (part t).card)
    (by exact nonempty_range_add_one)
  let T := (part t).image (fun v => v%N)
  have lift {z} (hz : z ∈ T) : z+t*N ∈ A := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hdiv⟩ := mem_filter.mp hv
    rw [← hdiv, Nat.mod_add_div']
    exact ha
  have hc : T.card=(part t).card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    have h₀ := (mem_filter.mp ha).2
    have h₁ := (mem_filter.mp hb).2
    change a%N=b%N at heq
    calc
      a = a%N+(a/N)*N := (Nat.mod_add_div' _ _).symm
      _ = b%N+(b/N)*N := by rw [heq,h₀,h₁]
      _ = b := Nat.mod_add_div' _ _
  refine ⟨t*N,T,?_,fun _ hz => lift hz,?_⟩
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ hN)
  · have maps : ∀ x ∈ A, x/N ∈ blocks := by
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hA hx)).le))
    have count : A.card ≤ (P/N+1)*T.card := calc
      _ = ∑ j ∈ blocks, (part j).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _j ∈ blocks, (part t).card := sum_le_sum ht
      _ = _ := by simp [blocks,hc]
    have size : N*(P/N+1) ≤ 2*P := by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mul_div_le P N
      omega
    calc
      _ ≤ N*((P/N+1)*T.card) := Nat.mul_le_mul_left _ count
      _ = N*(P/N+1)*T.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ size

/-- Transfer the count through one shell stack and one interval restriction.
A construction-specific proof only needs to check the predicate on the packed set. -/
theorem counting_step {P Q : Finset ℕ → Prop} {B : ℕ} (hB : 0 < B) (singleton : P {0})
    (restrictP : ∀ A T : Finset ℕ, ∀ t : ℕ, P A → (∀ z∈T, z+t∈A) → P T)
    (passes : ∀ (n b t K : ℕ) (S A : Finset ℕ), 0 < b → Q S →
      (∀ a ∈ A, ∃ x∈Behrend.box n b, ∃ s∈S,
        Behrend.map (B*b) x=a ∧ (∑ i, (x i)^2)+K=t+s) → P A)
    (n b N : ℕ) (hN : 0 < N) (hp : N ≤ (B*b)^n)
    (S : Finset ℕ) (hS : S ⊆ range (n*(b-1)^2+1)) (free : Q S) :
    ∃ T : Finset ℕ, T ⊆ range N ∧ P T ∧
      N*S.card ≤ 4*B^n*(n*(b-1)^2+1)*T.card := by
  by_cases hb : b=0
  · subst b
    have hn : n=0 := by
      by_contra h
      simp [zero_pow h] at hp
      omega
    subst n
    have hnle : N ≤ 1 := by simpa using hp
    have one : N=1 := by omega
    subst N
    have hs := card_le_card hS
    refine ⟨{0},by simp,singleton,?_⟩
    simpa using hs.trans (by simp : (range (0*(0-1)^2+1)).card ≤ 4)
  let K := n*(b-1)^2+1
  obtain ⟨t,A,hA,hdata,hcount⟩ := stack_radii n b B K hB S hS
  obtain ⟨u,T,hT,hlift,hcrop⟩ := crop hN hp hA
  refine ⟨T,hT,restrictP A T u (passes n b t K S A (by omega) free hdata) hlift,?_⟩
  have hw : n*(b-1)^2+K+1=2*K := by dsimp [K]; omega
  rw [hw] at hcount
  rw [Nat.mul_pow] at hcrop
  have a₁ := Nat.mul_le_mul_left N hcount
  have a₂ := Nat.mul_le_mul_left (2*K) hcrop
  have final : (N*S.card)*b^n ≤ (4*B^n*K*T.card)*b^n := by
    nlinarith only [a₁,a₂]
  exact Nat.le_of_mul_le_mul_right final (by positivity)

end Erdos142PolynomialRadix
