import Erdos142CommonShapes
import Mathlib.Data.Nat.Choose.Bounds

/-! Common translates of every bounded-size subset of a polynomially large set. -/
noncomputable section
namespace Erdos142RichNeighborhood
open Finset
open scoped Classical

private theorem words {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (b : ℕ) :
    (univ.filter (fun w : Fin b → X => ∀ i, w i ∈ B)).card = B.card ^ b := by
  convert Fintype.card_piFinset_const B b using 2
  ext w
  simp [Fintype.mem_piFinset]

private theorem counted {X I : Type*} [Fintype X] [DecidableEq X] (A : Finset I)
    (E : I → Finset X) (b : ℕ) :
    (∑ w : Fin b → X, (A.filter (fun x => ∀ i, w i ∈ E x)).card) =
      ∑ x ∈ A, (E x).card ^ b := by
  classical
  calc
    _ = ∑ w : Fin b → X, ∑ x ∈ A, if ∀ i, w i ∈ E x then 1 else 0 := by simp
    _ = ∑ x ∈ A, ∑ w : Fin b → X, if ∀ i, w i ∈ E x then 1 else 0 := sum_comm
    _ = _ := by simp [words]

private theorem small_family {D : Finset ℕ} {R M : ℕ} (dm : D.card ≤ M) (hm : 0 < M) :
    ((range (R+1)).biUnion (fun j => D.powersetCard j)).card ≤ (R+1) * M^R := by
  calc
    _ ≤ ∑ j ∈ range (R+1), (D.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (R+1), M^R := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left dm _).trans
        (Nat.pow_le_pow_right hm (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = _ := by simp

private def hood (N : ℕ) (H P : Finset ℕ) : Finset (Fin N) :=
  univ.filter (fun t => ∀ p ∈ P, t.val + p ∈ H)

private theorem singleton_degree {N : ℕ} {H : Finset ℕ} (fit : H ⊆ range N)
    {L x : ℕ} (hx : x < L) (large : 2*L ≤ H.card+1) :
    L ≤ (hood N H {x}).card := by
  let B := H.filter (fun h => x ≤ h)
  have small : (H.filter (fun h => ¬x ≤ h)).card ≤ x := by
    simpa using card_le_card (show H.filter (fun h => ¬x ≤ h) ⊆ range x from
      fun h hh => mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hh).2))
  have partition := card_filter_add_card_filter_not (s:=H) (p:=fun h => x ≤ h)
  have enough : L ≤ B.card := by dsimp [B]; omega
  apply enough.trans
  apply card_le_card_of_injOn (fun h => (⟨(h-x)%N, Nat.mod_lt _ (by
    by_contra! no
    have : H = ∅ := by apply subset_empty.mp; simpa [show N=0 by omega] using fit
    simp [this] at large
    omega)⟩ : Fin N))
  · intro h hh
    obtain ⟨hh',xh⟩ := mem_filter.mp hh
    have hn := mem_range.mp (fit hh')
    have sub : h-x < N := by omega
    simp [hood,Nat.mod_eq_of_lt sub,Nat.sub_add_cancel xh,hh']
  · intro a ha b hb eq
    obtain ⟨ha',xa⟩ := mem_filter.mp ha
    obtain ⟨hb',xb⟩ := mem_filter.mp hb
    have la := mem_range.mp (fit ha')
    have lb := mem_range.mp (fit hb')
    have e := congrArg Fin.val eq
    simp only at e
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- A polynomially large common-neighborhood family for the sum relation. -/
theorem rich {R e₁ C₁ e₂ C₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) :
    ∃ E C : ℕ, 0 < E ∧ 0 < C ∧ ∀ (N : ℕ) (H : Finset ℕ), H ⊆ range N →
      C*(N+1)^(E-1) < H.card^E →
      ∃ S ⊆ range N, C₁*(N+1)^(e₁-1) < S.card^e₁ ∧
        ∀ P ⊆ S, P.card ≤ R → ∃ T ⊆ range N, C₂*(N+1)^(e₂-1) < T.card^e₂ ∧
          ∀ t ∈ T, ∀ p ∈ P, t+p ∈ H := by
  classical
  let b := e₂*(R+2)
  let K := (R+1)*C₂^(R+2)
  let E := (b+1)*e₁
  let C := (2^(b+1)*(K+1))^e₁*(C₁+1)
  have epos : 0 < E := Nat.mul_pos (Nat.succ_pos _) h₁
  have cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨E,C,epos,cpos,?_⟩
  intro N H fit growth
  have hpos : 0 < H.card := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z, zero_pow epos.ne'] at growth
  have hn : 0 < N := hpos.trans_le (by simpa using card_le_card fit)
  let inst : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let M := N+1
  let L := (H.card+1)/2
  let D := range L
  have dm : D.card ≤ M := by
    have := card_le_card fit
    simp [D,L,M] at *; omega
  have dn : D ⊆ range N := by
    apply range_mono
    have := card_le_card fit
    simp [D,L] at *; omega
  let fam := (range (R+1)).biUnion (fun j => D.powersetCard j)
  let bad := fam.filter (fun P => (hood N H P).card^e₂ ≤ C₂*M^(e₂-1))
  let W (w : Fin b → Fin N) := D.filter (fun x => ∀ i, w i ∈ hood N H {x})
  let B := bad.biUnion (fun P => univ.filter (fun w : Fin b → Fin N => ∀ i, w i ∈ hood N H P))
  let good (w : Fin b → Fin N) := if w ∈ B then ∅ else W w
  obtain ⟨w,_,best⟩ := exists_max_image univ (fun v => (good v).card) univ_nonempty
  have bad_size : bad.card ≤ (R+1)*M^R :=
    (card_le_card (filter_subset _ _)).trans (small_family dm (Nat.succ_pos N))
  have bsplit : (e₂-1)*(R+2)+(R+2)=b := by
    dsimp [b]; have he : e₂=e₂-1+1 := by omega
    conv_rhs => rw [he,add_mul,one_mul]
  have bad_words : B.card * M ≤ K * M^b := by
    have powbound {P} (hp : P ∈ bad) :
        (hood N H P).card^b ≤ C₂^(R+2) * M^((e₂-1)*(R+2)) := by
      rw [show b=e₂*(R+2) from rfl,pow_mul,pow_mul,←mul_pow]
      exact Nat.pow_le_pow_left (mem_filter.mp hp).2 _
    have sum_le : B.card ≤ bad.card*(C₂^(R+2)*M^((e₂-1)*(R+2))) := by
      calc
        _ ≤ ∑ P ∈ bad, (univ.filter (fun v : Fin b → Fin N => ∀ i, v i ∈ hood N H P)).card :=
          card_biUnion_le
        _ ≤ ∑ _P ∈ bad, C₂^(R+2)*M^((e₂-1)*(R+2)) :=
          sum_le_sum fun P hp => (words _ _).le.trans (powbound hp)
        _ = _ := by simp
    calc
      _ ≤ ((R+1)*M^R*(C₂^(R+2)*M^((e₂-1)*(R+2))))*M :=
        Nat.mul_le_mul_right _ (sum_le.trans (Nat.mul_le_mul_right _ bad_size))
      _ = K * M^((e₂-1)*(R+2)+(R+1)) := by simp [K,pow_add,pow_succ]; ring
      _ ≤ K * M^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos N) (by omega))
  have lower : L^(b+1) ≤ ∑ v, (W v).card := by
    rw [show (∑ v, (W v).card) = ∑ x ∈ D, (hood N H {x}).card^b from counted D _ b]
    calc
      _ = ∑ _x ∈ D, L^b := by simp [D,pow_succ,Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => Nat.pow_le_pow_left (singleton_degree fit
        (mem_range.mp hx) (by dsimp [L]; omega)) _
  have upper : (∑ v, (W v).card) ≤ ((good w).card+K)*M^b := by
    have each (v) : (W v).card ≤ (good w).card + if v ∈ B then M else 0 := by
      by_cases hv : v ∈ B
      · have sub : W v ⊆ D := filter_subset _ _
        simpa [hv] using (card_le_card sub).trans (dm.trans (Nat.le_add_left _ _))
      · simpa [good,hv] using best v (mem_univ v)
    calc
      _ ≤ ∑ v, ((good w).card + if v ∈ B then M else 0) := sum_le_sum fun v _ => each v
      _ = (good w).card * N^b + B.card*M := by
        rw [sum_add_distrib]; simp [mul_comm]
      _ ≤ (good w).card * M^b + K*M^b := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) _)) bad_words
      _ = _ := by ring
  have compressed : H.card^(b+1) ≤ 2^(b+1)*(((good w).card+K)*M^b) := by
    calc
      _ ≤ (2*L)^(b+1) := Nat.pow_le_pow_left (by dsimp [L]; omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (lower.trans upper)
  have ssize : C₁*M^(e₁-1) < (good w).card^e₁ := by
    by_contra! small
    let U := max 1 (good w).card
    have umax : U^e₁ ≤ (C₁+1)*M^(e₁-1) := by
      rcases le_total 1 (good w).card with hu|hu
      · rw [show U=(good w).card from max_eq_right hu]
        exact small.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      · rw [show U=1 from max_eq_left hu,one_pow]; exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos N) _)
    have sk : (good w).card+K ≤ (K+1)*U := by
      have hu : 1 ≤ U := le_max_left _ _
      have hs : (good w).card ≤ U := le_max_right _ _
      nlinarith [Nat.mul_le_mul_left K hu]
    have comp : H.card^(b+1) ≤ (2^(b+1)*(K+1))*U*M^b := compressed.trans (by
      calc
        _ ≤ 2^(b+1)*(((K+1)*U)*M^b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sk)
        _ = _ := by ring)
    have bound := Nat.pow_le_pow_left comp e₁
    rw [←pow_mul,mul_pow,mul_pow,←pow_mul] at bound
    have ex : b*e₁+(e₁-1)=E-1 := by dsimp [E]; rw [Nat.add_mul,one_mul]; omega
    apply Nat.not_lt_of_ge (le_trans bound ?_) growth
    calc
      _ ≤ (2^(b+1)*(K+1))^e₁*((C₁+1)*M^(e₁-1))*M^(b*e₁) := by gcongr
      _ = C*(N+1)^(E-1) := by rw [←ex,pow_add]; dsimp [C,M]; ring
  have gne : (good w).Nonempty := card_pos.mp (by
    by_contra! no
    simp [Nat.eq_zero_of_le_zero no,zero_pow h₁.ne'] at ssize)
  have goodw : w ∉ B := by intro h; simp [good,h] at gne
  have gs : good w ⊆ D := by simp [good,goodw,W]
  refine ⟨good w,gs.trans dn,ssize,?_⟩
  intro P ps pc
  have yes : C₂*M^(e₂-1) < (hood N H P).card^e₂ := by
    by_contra! small
    have hb : P ∈ bad := mem_filter.mpr ⟨mem_biUnion.mpr ⟨P.card,
      mem_range.mpr (by omega),mem_powersetCard.mpr ⟨ps.trans gs,rfl⟩⟩,small⟩
    apply goodw
    refine mem_biUnion.mpr ⟨P,hb,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx
    have hw : x ∈ W w := by simpa [good,goodw] using ps hx
    have mem := (mem_filter.mp hw).2 i
    simpa [hood] using mem
  refine ⟨(hood N H P).image Fin.val,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr v.isLt
  · rwa [card_image_of_injective _ Fin.val_injective]
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hv).2

end Erdos142RichNeighborhood
