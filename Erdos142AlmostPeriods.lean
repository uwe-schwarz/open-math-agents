import Erdos142AlmostSampling

/-! Large families of shifts on which convolution with two uniform sets
and an interval indicator is almost invariant. No interval structure is needed. -/

noncomputable section
namespace Erdos142AlmostPeriods
open Finset Erdos142Bohr Erdos142AlmostSampling
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def average (M : Finset G) (f : G→ℝ) (t : G) : ℝ := (∑ m∈M,f (t-m))/M.card

/-- Jensen over a translated finite set, followed by summation over the whole group. -/
theorem average_deviation_on {M : Finset G} (hM : M.Nonempty) (p : ℕ) (f g : G→ℝ) (t : G)
    (W : Finset G) (hw : ∀ m∈M,t-m∈W) :
    (M.card:ℝ)*(average M f t-average M g t)^(2*p) ≤ ∑ x∈W,(f x-g x)^(2*p) := by
  have hp : (0:ℝ)<M.card := by exact_mod_cast hM.card_pos
  have w : ∑ _m∈M,(M.card:ℝ)⁻¹=1 := by simp [nsmul_eq_mul,hp.ne']
  have e := Real.pow_arith_mean_le_arith_mean_pow_of_even M (fun _ => (M.card:ℝ)⁻¹)
    (fun m => f (t-m)-g (t-m)) (by intros; positivity) w (even_two_mul p)
  rw [←mul_sum,←mul_sum,sum_sub_distrib] at e
  have sub : (∑m∈M,(f (t-m)-g (t-m))^(2*p))≤∑ x∈W,(f x-g x)^(2*p) := by
    have inj : Function.Injective (fun m : G => t-m) := sub_right_injective
    rw [←sum_image (f:=fun x => (f x-g x)^(2*p)) (g:=fun m => t-m) inj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (even_two_mul p).pow_nonneg _)
    rintro _ hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact hw m hm
  rw [average,average,←sub_div,div_eq_inv_mul]
  exact (le_inv_mul_iff₀ hp).mp e |>.trans sub

/-- Jensen over a translated finite set, followed by summation over the whole group. -/
theorem average_deviation {M : Finset G} (hM : M.Nonempty) (p : ℕ) (f g : G→ℝ) (t : G) :
    (M.card:ℝ)*(average M f t-average M g t)^(2*p) ≤ ∑ x : G,(f x-g x)^(2*p) := by
  exact average_deviation_on hM p f g t univ (fun _ _ => mem_univ _)

/-- Pigeonhole all good words after shifting every coordinate by one common shift. -/
theorem common_words {n : ℕ} (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (W : Finset (Fin n→A)) :
    ∃ (v : Fin n→G) (X : Finset G), X⊆S ∧
      (∀ h∈X, ∃ w∈W, ∀ i, v i=(w i).val+h) ∧
      W.card*S.card ≤ (A+S).card^n*X.card := by
  classical
  let T := W×ˢ S
  let V := Fintype.piFinset (fun _ : Fin n => A+S)
  let f (z : (Fin n→A)×G) (i : Fin n) := (z.1 i).val + z.2
  have non : V.Nonempty := by
    obtain ⟨a,ha⟩ := hA
    obtain ⟨s,hs⟩ := hS
    exact ⟨fun _ => a+s,Fintype.mem_piFinset.mpr (fun _ => add_mem_add ha hs)⟩
  have maps (z) (hz : z∈T) : f z∈V := Fintype.mem_piFinset.mpr
    (fun i => add_mem_add (z.1 i).property (mem_product.mp hz).2)
  have vpos : 0<(V.card:ℝ) := by exact_mod_cast non.card_pos
  obtain ⟨v,_,big⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b:=(T.card:ℝ)/V.card) maps non (by rw [nsmul_eq_mul]; field_simp; rfl)
  let F := T.filter (fun z => f z=v)
  let X := F.image Prod.snd
  have witness (h) (hh : h∈X) : ∃ w∈W, h∈S ∧ ∀i,v i=(w i).val+h := by
    obtain ⟨⟨w,h⟩,hz,rfl⟩ := mem_image.mp hh
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact ⟨w,(mem_product.mp hz).1,(mem_product.mp hz).2,fun i => congrFun he.symm i⟩
  have inj : (F : Set ((Fin n→A)×G)).InjOn Prod.snd := by
    rintro ⟨w,h⟩ hw ⟨z,l⟩ hz he
    change h=l at he
    subst l
    have eq := (mem_filter.mp hw).2.trans (mem_filter.mp hz).2.symm
    congr 1
    ext i
    exact add_right_cancel (congrFun eq i)
  refine ⟨v,X,fun h hh => (witness h hh).choose_spec.2.1,?_,?_⟩
  · intro h hh
    obtain ⟨w,hw,_,he⟩ := witness h hh
    exact ⟨w,hw,he⟩
  · have bx : (T.card:ℝ)≤F.card*(V.card:ℝ) := (div_le_iff₀ vpos).mp big
    have bx' : T.card≤V.card*X.card := by
      rw [show X.card=F.card from card_image_of_injOn inj,mul_comm]
      exact_mod_cast bx
    simpa [T,V] using bx'

/-- Uniform almost periods for the convolution after averaging against M.
The norm and all volumes are expressed with ordinary counting measure. -/
theorem almost_periods {p n : ℕ} (hp : 0<p) (hn : p≤n)
    (A M L S : Finset G) (hA : A.Nonempty) (hM : M.Nonempty) (hS : S.Nonempty)
    (δ : ℝ) (hδ : 0≤δ) (hsize : 2*(3*(p:ℝ)/n)^p*L.card ≤ (M.card:ℝ)*δ^(2*p)) :
    ∃ X : Finset G, X⊆S ∧ A.card^n*S.card≤2*(A+S).card^n*X.card ∧
      ∀ h∈X,∀ h'∈X,∀ t : G,
        |average M (avg L A) (t+h-h') - average M (avg L A) t|≤2*δ := by
  classical
  let D := (3*(p:ℝ)/n)^p*L.card
  let W := (univ : Finset (Fin n→A)).filter (fun s =>
    (∑ x : G,(empirical L (fun i => (s i).val) x-avg L A x)^(2*p))≤2*D)
  have half : A.card^n≤2*W.card := good_words hp hn A L hA
  obtain ⟨v,X,hXS,hX,large⟩ := common_words A S hA hS W
  refine ⟨X,hXS,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right S.card half,large]
  have close (h) (hh : h∈X) (t : G) :
      |average M (empirical L v) (t+h) - average M (avg L A) t|≤δ := by
    obtain ⟨w,hw,eq⟩ := hX h hh
    have he : average M (empirical L v) (t+h) =
        average M (empirical L (fun i => (w i).val)) t := by
      unfold average empirical
      congr 1
      apply sum_congr rfl
      intro m _
      congr 1
      apply sum_congr rfl
      intro i _
      rw [eq i,show t+h-m-((w i).val+h)=t-m-(w i).val by abel]
    rw [he]
    have e := (average_deviation hM p (empirical L (fun i => (w i).val)) (avg L A) t).trans
      ((mem_filter.mp hw).2.trans (show 2*D≤(M.card:ℝ)*δ^(2*p) by dsimp [D]; linarith only [hsize]))
    have bound := le_of_mul_le_mul_left e (by exact_mod_cast hM.card_pos : 0<(M.card:ℝ))
    have hef := (even_two_mul p).pow_abs (average M (empirical L fun i => (w i).val) t-average M (avg L A) t)
    exact le_of_pow_le_pow_left₀ (by omega : 2*p≠0) hδ (hef ▸ bound)
  intro h hh h' hh' t
  have b := close h hh t
  have c := close h' hh' (t+h-h')
  rw [sub_add_cancel] at c
  rw [abs_le] at b c ⊢
  constructor <;> linarith

/-- A common set of shifts controls the smoothed indicator wherever the two test
translates of M lie inside W. Its size depends on the volume of W. -/
theorem local_periods {p n : ℕ} (hp : 0<p) (hn : p≤n)
    (A M L S W : Finset G) (hA : A.Nonempty) (hM : M.Nonempty) (hS : S.Nonempty)
    (δ : ℝ) (hδ : 0≤δ) (hsize : 2*(3*(p:ℝ)/n)^p*W.card ≤ (M.card:ℝ)*δ^(2*p)) :
    ∃ X : Finset G, X⊆S ∧ A.card^n*S.card≤2*(A+S).card^n*X.card ∧
      ∀ h∈X,∀ h'∈X,∀ t : G, (∀m∈M,t-m∈W) → (∀m∈M,t+h-h'-m∈W) →
        |average M (avg L A) (t+h-h') - average M (avg L A) t|≤2*δ := by
  classical
  let D := (3*(p:ℝ)/n)^p*W.card
  let Good := (univ : Finset (Fin n→A)).filter (fun s =>
    (∑ x∈W,(empirical L (fun i => (s i).val) x-avg L A x)^(2*p))≤2*D)
  have half : A.card^n≤2*Good.card := good_local hp hn A L W hA
  obtain ⟨v,X,hXS,hX,large⟩ := common_words A S hA hS Good
  refine ⟨X,hXS,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right S.card half,large]
  have close (h) (hh : h∈X) (t : G) (hW : ∀m∈M,t-m∈W) :
      |average M (empirical L v) (t+h) - average M (avg L A) t|≤δ := by
    obtain ⟨w,hw,eq⟩ := hX h hh
    have he : average M (empirical L v) (t+h) =
        average M (empirical L (fun i => (w i).val)) t := by
      unfold average empirical
      congr 1
      apply sum_congr rfl
      intro m _
      congr 1
      apply sum_congr rfl
      intro i _
      rw [eq i,show t+h-m-((w i).val+h)=t-m-(w i).val by abel]
    rw [he]
    have e := (average_deviation_on hM p (empirical L (fun i => (w i).val)) (avg L A) t W hW).trans
      ((mem_filter.mp hw).2.trans (show 2*D≤(M.card:ℝ)*δ^(2*p) by dsimp [D]; linarith only [hsize]))
    have bound := le_of_mul_le_mul_left e (by exact_mod_cast hM.card_pos : 0<(M.card:ℝ))
    have hef := (even_two_mul p).pow_abs (average M (empirical L fun i => (w i).val) t-average M (avg L A) t)
    exact le_of_pow_le_pow_left₀ (by omega : 2*p≠0) hδ (hef ▸ bound)
  intro h hh h' hh' t hw hw'
  have b := close h hh t hw
  have c := close h' hh' (t+h-h') hw'
  rw [sub_add_cancel] at c
  rw [abs_le] at b c ⊢
  constructor <;> linarith

end Erdos142AlmostPeriods
