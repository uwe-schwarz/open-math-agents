import Erdos142EightShell
import Mathlib.Tactic

/-! Radix constructions used in the eight-term case of Erdős problem 142. -/

namespace Erdos142Eight

open Finset

/-- A finite sequence of length eight is quadratic if its five third differences vanish.
This includes linear and constant sequences and permits repeated values. -/
def QuadraticEight (y : ℕ → ℕ) : Prop :=
  ∀ j < 5, y (j+3) + 3*y (j+1) = y j + 3*y (j+2)

def QuadraticFree (S : Finset ℕ) : Prop :=
  ∀ y : ℕ → ℕ, (∀ j < 8, y j ∈ S) → QuadraticEight y → ∀ j < 8, y j = y 0

def APFree (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, (∀ j < 8, a + j*d ∈ S) → d = 0

theorem map_lt_pow {n m : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i < m) :
    Behrend.map m x < m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Behrend.map_succ', pow_succ]
    have ht := ih (x := x ∘ Fin.succ) (fun i => hx i.succ)
    have hd := hx 0
    nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)]

private theorem reflect_sum {n b q : ℕ} (x y z w : Fin n → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (hz : ∀ i, z i < b) (hw : ∀ i, w i < b)
    (h : Behrend.map ((q+1)*b) x + q*Behrend.map ((q+1)*b) y =
      Behrend.map ((q+1)*b) z + q*Behrend.map ((q+1)*b) w) :
    ∀ i, x i + q*y i = z i + q*w i := by
  have small (u v : Fin n → ℕ) (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) :
      ∀ i, (u + q • v) i < (q+1)*b := by
    intro i
    change u i + q*v i < (q+1)*b
    nlinarith [Nat.mul_le_mul_left q (Nat.le_of_lt (hv i)), hu i]
  have hmap : Behrend.map ((q+1)*b) (x+q • y) = Behrend.map ((q+1)*b) (z+q • w) := by
    rw [map_add, map_add, map_nsmul, map_nsmul]
    exact h
  exact fun i => congrFun (Behrend.map_injOn (small x y hx hy) (small z w hz hw) hmap) i

theorem lifted_quadratic {n b : ℕ} (x : ℕ → Fin n → ℕ)
    (hx : ∀ j < 8, x j ∈ Behrend.box n b)
    (h : QuadraticEight (fun j => Behrend.map (3*b) (x j))) :
    ∀ j < 4, ∀ i, x (j+4) i + 2*x (j+1) i = x j i + 2*x (j+3) i := by
  intro j hj
  apply reflect_sum (q := 2) (b := b) (x (j+4)) (x (j+1)) (x j) (x (j+3))
    (Behrend.mem_box.mp (hx _ (by omega))) (Behrend.mem_box.mp (hx _ (by omega)))
    (Behrend.mem_box.mp (hx _ (by omega))) (Behrend.mem_box.mp (hx _ (by omega)))
  have h₀ := h j (by omega)
  have h₁ := h (j+1) (by omega)
  dsimp only at h₀ h₁
  change Behrend.map (3*b) (x (j+4)) + 2*Behrend.map (3*b) (x (j+1)) = _
  change Behrend.map (3*b) (x (j+4)) + 3*Behrend.map (3*b) (x (j+2)) =
    Behrend.map (3*b) (x (j+1)) + 3*Behrend.map (3*b) (x (j+3)) at h₁
  change _ = Behrend.map (3*b) (x j) + 2*Behrend.map (3*b) (x (j+3))
  omega

theorem lifted_linear {n b a d : ℕ} (x : ℕ → Fin n → ℕ)
    (hx : ∀ j < 8, x j ∈ Behrend.box n b)
    (hmap : ∀ j < 8, Behrend.map (2*b) (x j) = a+j*d) :
    ∀ j < 6, ∀ i, x j i + x (j+2) i = 2*x (j+1) i := by
  intro j hj i
  have h := reflect_sum (q := 1) (b := b) (x j) (x (j+2)) (x (j+1)) (x (j+1))
    (Behrend.mem_box.mp (hx _ (by omega))) (Behrend.mem_box.mp (hx _ (by omega)))
    (Behrend.mem_box.mp (hx _ (by omega))) (Behrend.mem_box.mp (hx _ (by omega)))
  have h' := h (by
    change Behrend.map (2*b) _ + 1*Behrend.map (2*b) _ = _
    rw [hmap j (by omega), hmap (j+2) (by omega), hmap (j+1) (by omega)]
    ring) i
  omega

def energy {n : ℕ} (x : Fin n → ℕ) : ℕ := ∑ i, (x i)^2

theorem quadratic_energies {n : ℕ} (x : ℕ → Fin n → ℕ)
    (h : ∀ j < 6, ∀ i, x j i + x (j+2) i = 2*x (j+1) i) :
    QuadraticEight (fun j => energy (x j)) := by
  intro j hj
  unfold energy
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h₀ := h j (by omega) i
  have h₁ := h (j+1) (by omega) i
  norm_num [Nat.add_assoc] at h₁
  zify at h₀ h₁ ⊢
  have hc : (x (j+2) i : ℤ) = 2*x (j+1) i - x j i := by omega
  have hd : (x (j+3) i : ℤ) = 3*x (j+1) i - 2*x j i := by omega
  rw [hd, hc]
  ring

private theorem select_preimages {α : Type*} [Nonempty α] [DecidableEq α] {A : Finset α}
    {f : α → ℕ} {y : ℕ → ℕ} (h : ∀ j < 8, y j ∈ A.image f) :
    ∃ x : ℕ → α, ∀ j < 8, x j ∈ A ∧ f (x j) = y j := by
  classical
  have aux (j : ℕ) : ∃ a : α, j < 8 → a ∈ A ∧ f a = y j := by
    by_cases hj : j < 8
    · obtain ⟨a, ha, he⟩ := mem_image.mp (h j hj)
      exact ⟨a, fun _ => ⟨ha,he⟩⟩
    · exact ⟨Classical.arbitrary α, fun h => (hj h).elim⟩
  choose x hx using aux
  exact ⟨x,hx⟩

theorem quadratic_free_image (n b r : ℕ) :
    QuadraticFree ((Behrend.sphere n b r).image (Behrend.map (3*b))) := by
  intro y hy hq
  obtain ⟨x, hx⟩ := select_preimages hy
  have hxq : QuadraticEight (fun j => Behrend.map (3*b) (x j)) := by
    intro j hj
    dsimp only
    rw [(hx _ (by omega : j+3<8)).2, (hx _ (by omega : j+1<8)).2,
      (hx _ (by omega : j<8)).2, (hx _ (by omega : j+2<8)).2]
    exact hq j hj
  have hrec :=  lifted_quadratic x (fun j hj => Behrend.sphere_subset_box (hx j hj).1) hxq
  have per := Erdos142EightShell.sphere_trajectory_periodic x hrec (fun j hj => (hx j hj).1)
  have hper (j : ℕ) (hj : j < 6) : y (j+2) = y j := by
    rw [← (hx _ (by omega : j+2<8)).2, ← (hx _ (by omega : j<8)).2, per j hj]
  have h₀ := hq 0 (by decide)
  have h₂ := hper 0 (by decide)
  have h₃ := hper 1 (by decide)
  have h₄ := hper 2 (by decide)
  have h₅ := hper 3 (by decide)
  have h₆ := hper 4 (by decide)
  have h₇ := hper 5 (by decide)
  norm_num at *
  intro j hj
  interval_cases j <;> omega

/-- The packed shell gives an eight-term quadratic-progression-free subset in base 3b. -/
theorem inner_count (n b : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range ((3*b)^n) ∧ QuadraticFree S ∧
      b^n ≤ (n*(b-1)^2+1)*S.card := by
  obtain ⟨r,_,hc,_⟩ := Erdos142EightShell.exists_large_eight_shell n b
  refine ⟨_, ?_, quadratic_free_image n b r, ?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_range.mpr (map_lt_pow _)
    intro i
    have h := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  · rw [card_image_of_injOn]
    · exact hc
    · apply Behrend.map_injOn.mono
      intro x hx i
      have h := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
      omega

/-- A translate of a quadratic-free family of radii provides an eight-AP-free set.
The loss is the full range of possible differences between squared norms and radii. -/
theorem outer_count (n b K : ℕ) (S : Finset ℕ) (hS : S ⊆ range K)
    (hfree : QuadraticFree S) :
    ∃ A : Finset ℕ, A ⊆ range ((2*b)^n) ∧ APFree A ∧
      b^n*S.card ≤ (n*(b-1)^2+K+1)*A.card := by
  classical
  let X := (Behrend.box n b) ×ˢ S
  let W := n*(b-1)^2+K+1
  let offset (v : (Fin n → ℕ) × ℕ) := energy v.1 + K - v.2
  let fiber (t : ℕ) := X.filter (fun v => offset v = t)
  let f (v : (Fin n → ℕ) × ℕ) := Behrend.map (2*b) v.1
  have well (v) (hv : v ∈ X) : offset v ∈ range W := by
    obtain ⟨hb,hs⟩ := mem_product.mp hv
    have he := Behrend.sum_sq_le_of_mem_box hb
    exact mem_range.mpr (by unfold offset energy W; omega)
  obtain ⟨t,_,ht⟩ := (range W).exists_max_image (fun t => (fiber t).card)
    (by dsimp [W]; exact nonempty_range_add_one)
  let A := (fiber t).image f
  have hdata {v} (hv : v ∈ fiber t) : v.1 ∈ Behrend.box n b ∧ v.2 ∈ S ∧
      energy v.1 + K = t+v.2 := by
    obtain ⟨hm,ho⟩ := mem_filter.mp hv
    obtain ⟨hx,hs⟩ := mem_product.mp hm
    have hv₂ := mem_range.mp (hS hs)
    dsimp [offset] at ho
    exact ⟨hx,hs,by omega⟩
  have hi : (fiber t : Set ((Fin n → ℕ) × ℕ)).InjOn f := by
    intro u hu v hv hh
    obtain ⟨hux,_,huo⟩ := hdata hu
    obtain ⟨hvx,_,hvo⟩ := hdata hv
    have cap (x : Fin n → ℕ) (h : x ∈ Behrend.box n b) (i) : x i < 2*b := by
      have hx := Behrend.mem_box.mp h i
      omega
    have hx : u.1=v.1 := Behrend.map_injOn (cap _ hux) (cap _ hvx) hh
    rw [hx] at huo
    exact Prod.ext hx (by omega)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    apply mem_range.mpr (map_lt_pow _)
    intro i
    have h := Behrend.mem_box.mp (hdata hw).1 i
    omega
  · intro a d h
    obtain ⟨v,hv⟩ := select_preimages h
    let x (j : ℕ) := (v j).1
    let s (j : ℕ) := (v j).2
    have hx (j) (hj : j<8) : x j ∈ Behrend.box n b := (hdata (hv j hj).1).1
    have hs (j) (hj : j<8) : s j ∈ S := (hdata (hv j hj).1).2.1
    have shift (j) (hj : j<8) : energy (x j) + K = t + s j := (hdata (hv j hj).1).2.2
    have hm (j) (hj : j<8) : Behrend.map (2*b) (x j) = a+j*d := (hv j hj).2
    have lin := lifted_linear x hx hm
    have eqs := quadratic_energies x lin
    have qs : QuadraticEight s := by
      intro j hj
      have he := eqs j hj
      dsimp only at he
      have h₀ := shift j (by omega)
      have h₁ := shift (j+1) (by omega)
      have h₂ := shift (j+2) (by omega)
      have h₃ := shift (j+3) (by omega)
      omega
    have same := hfree s hs qs
    have level (j : ℕ) (hj : j < 8) : x j ∈ Behrend.sphere n b (energy (x 0)) := by
      apply mem_filter.mpr
      refine ⟨hx j hj, ?_⟩
      change energy (x j) = energy (x 0)
      have h₀ := shift 0 (by decide)
      have hj' := shift j hj
      have hs' := same j hj
      omega
    have eq : x 0 + x 2 = x 1 + x 1 := by
      ext i
      have he := lin 0 (by decide) i
      norm_num only [zero_add] at he
      change x 0 i + x 2 i = x 1 i + x 1 i
      omega
    have same01 : x 0 = x 1 := Behrend.threeAPFree_sphere
      (level 0 (by decide)) (level 1 (by decide)) (level 2 (by decide)) eq
    have l := hm 0 (by decide)
    have r := hm 1 (by decide)
    rw [same01] at l
    omega
  · have hc : A.card = (fiber t).card := card_image_of_injOn hi
    calc
      _ = X.card := by simp [X]
      _ = ∑ j ∈ range W, (fiber j).card := card_eq_sum_card_fiberwise well
      _ ≤ ∑ _j ∈ range W, (fiber t).card := sum_le_sum ht
      _ = _ := by simp [W,hc]

private theorem restrict_interval {A : Finset ℕ} {P N : ℕ} (hN : 0<N) (hp : N≤P)
    (hA : A ⊆ range P) (hf : APFree A) :
    ∃ T : Finset ℕ, T ⊆ range N ∧ APFree T ∧ N*A.card ≤ 2*P*T.card := by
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
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ hN)
  · intro a d h
    apply hf (a+t*N) d
    intro j hj
    simpa only [Nat.add_right_comm] using lift (h j hj)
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

/-- A finite lower bound using two arbitrary radix sizes and two dimensions. -/
theorem finite_eight (n b s w N : ℕ) (hN : 0 < N) (hfit : N ≤ (2*b)^n)
    (hsize : n*(b-1)^2+1 ≤ (3*w)^s) :
    ∃ T : Finset ℕ, T ⊆ range N ∧ APFree T ∧
      N ≤ 4 * 2^n * 3^s * (s*w^2+1) * T.card := by
  obtain ⟨S,hS,hs,ci⟩ := inner_count s w
  obtain ⟨A,hA,ha,co⟩ := outer_count n b ((3*w)^s) S hS hs
  obtain ⟨T,hT,ht,ct⟩ := restrict_interval hN hfit hA ha
  refine ⟨T,hT,ht,?_⟩
  have width : n*(b-1)^2 + (3*w)^s + 1 ≤ 2*(3*w)^s := by omega
  have c₁ : b^n*S.card ≤ 2*(3*w)^s*A.card :=
    co.trans (Nat.mul_le_mul_right _ width)
  have c₂ : w^s ≤ (s*w^2+1)*S.card := by
    exact ci.trans (by gcongr; exact Nat.sub_le _ _)
  have c₃ : N*(b^n*w^s) ≤
      (4*2^n*3^s*(s*w^2+1)*T.card)*(b^n*w^s) := calc
    _ ≤ N*b^n*((s*w^2+1)*S.card) := by rw [← mul_assoc]; gcongr
    _ = N*(s*w^2+1)*(b^n*S.card) := by ring
    _ ≤ N*(s*w^2+1)*(2*(3*w)^s*A.card) := Nat.mul_le_mul_left _ c₁
    _ = ((s*w^2+1)*2*(3*w)^s)*(N*A.card) := by ring
    _ ≤ ((s*w^2+1)*2*(3*w)^s)*(2*(2*b)^n*T.card) := Nat.mul_le_mul_left _ ct
    _ = _ := by simp only [mul_pow]; ring
  have hb : 0 < b^n := by
    rw [mul_pow] at hfit
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hfit
    omega
  have hw : 0 < w^s := by
    rw [mul_pow] at hsize
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hsize
  exact Nat.le_of_mul_le_mul_right c₃ (Nat.mul_pos hb hw)

/-- The maximum is used to join the finite construction to the analytic optimization. -/
noncomputable def eightNumber (N : ℕ) : ℕ := by
  classical
  exact ((range N).powerset.filter APFree).sup Finset.card

theorem eightNumber_spec (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ range N ∧ APFree A ∧ A.card = eightNumber N := by
  classical
  let sets := (range N).powerset.filter APFree
  have hempty : APFree ∅ := by
    intro a d h
    exact (notMem_empty _ (h 0 (by decide))).elim
  have hn : sets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hempty⟩⟩
  obtain ⟨A,ha,hmax⟩ := sets.exists_max_image Finset.card hn
  obtain ⟨hp,hf⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp hp,hf,?_⟩
  exact le_antisymm (le_sup (f := Finset.card) ha) (Finset.sup_le hmax)

theorem finite_eight_bound (n b s w N : ℕ) (hN : 0<N) (hfit : N≤(2*b)^n)
    (hsize : n*(b-1)^2+1 ≤ (3*w)^s) :
    (N:ℝ) ≤ 4 * (2:ℝ)^n * 3^s * (s*(w:ℝ)^2+1) * eightNumber N := by
  classical
  obtain ⟨A,hA,ha,count⟩ := finite_eight n b s w N hN hfit hsize
  have hn : A.card ≤ eightNumber N := le_sup
    (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA,ha⟩)
  exact_mod_cast count.trans (Nat.mul_le_mul_left _ hn)

end Erdos142Eight
