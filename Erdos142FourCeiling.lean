import Erdos142FourResult
import Erdos142SyncPacking

/-! The exact density ceiling for a scalar four-term progression potential on the circle. -/

namespace Erdos142FourCeiling
open Finset Set MeasureTheory Erdos142SyncPacking

/-- Six occupied positions on a nine-cycle contain either an order-three coset or
six consecutive positions with respect to some unit step. -/
private theorem nine_patterns : ∀ S : Finset (Fin 9), 5 < S.card →
    (∃ a : Fin 9, a ∈ S ∧ a+3 ∈ S ∧ a+6 ∈ S) ∨
    ∃ a d : Fin 9, d ≠ 0 ∧ 4*d ≠ 0 ∧ a ∈ S ∧ a+d ∈ S ∧
      a+2*d ∈ S ∧ a+3*d ∈ S ∧ a+4*d ∈ S ∧ a+5*d ∈ S := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 12000000 in decide

/-- No real function can have strictly positive outer-minus-inner defect on all
nonconstant four-term progressions of six sites in the nine-cycle. -/
theorem nine_ceiling (S : Finset (Fin 9)) (f : Fin 9 → ℝ)
    (hg : ∀ a d : Fin 9, d ≠ 0 → a ∈ S → a+d ∈ S → a+2*d ∈ S → a+3*d ∈ S →
      f (a+d)+f (a+2*d) < f a+f (a+3*d)) : S.card ≤ 5 := by
  by_contra! h
  rcases nine_patterns S h with ⟨a,h0,h3,h6⟩ | ⟨a,d,hd,h4d,h0,h1,h2,h3,h4,h5⟩
  · have loop : ∀ a : Fin 9, a+3*(3:Fin 9)=a ∧ (a+3)+3=a+6 ∧
        (a+3)+2*3=a ∧ (a+3)+3*3=a+3 ∧ (a+6)+3=a ∧
        (a+6)+2*3=a+3 ∧ (a+6)+3*3=a+6 := by decide
    obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩ := loop a
    have z0 := hg a 3 (by decide) h0 h3 (by simpa using h6) (by rw [e1]; exact h0)
    have z1 := hg (a+3) 3 (by decide) h3 (by rw [e2]; exact h6) (by rw [e3]; exact h0) (by rw [e4]; exact h3)
    have z2 := hg (a+6) 3 (by decide) h6 (by rw [e5]; exact h0) (by rw [e6]; exact h3) (by rw [e7]; exact h6)
    rw [e1] at z0
    rw [e2,e3,e4] at z1
    rw [e5,e6,e7] at z2
    change f (a+3)+f (a+6)<f a+f a at z0
    linarith
  · have rules : ∀ a d : Fin 9,
        (a+d)+(4*d)=a+5*d ∧ (a+d)+2*(4*d)=a ∧ (a+d)+3*(4*d)=a+4*d ∧
        (a+2*d)+d=a+3*d ∧ (a+2*d)+2*d=a+4*d ∧ (a+2*d)+3*d=a+5*d := by decide
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := rules a d
    have z0 := hg a d hd h0 h1 h2 h3
    have z1 := hg (a+d) (4*d) h4d h1 (by rw [e1]; exact h5) (by rw [e2]; exact h0) (by rw [e3]; exact h4)
    have z2 := hg (a+2*d) d hd h2 (by rw [e4]; exact h3) (by rw [e5]; exact h4) (by rw [e6]; exact h5)
    rw [e1,e2,e3] at z1
    rw [e4,e5,e6] at z2
    linarith

/-- Positive outer-minus-inner defect whenever the first and third circle points differ. -/
def StrictFour (T : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, ∀ u v : ℤ, a ∈ T → b ∈ T → c ∈ T → d ∈ T →
    a+c-2*b=u → b+d-2*c=v → a ≠ c → f b+f c < f a+f d

private theorem represent (β : ℝ) (i : Fin 9) : ∃ z : ℤ,
    point 9 β i.val = β + (i.val:ℝ)/9 + z := by
  refine ⟨-⌊β + (i.val:ℝ)/9⌋,?_⟩
  rw [point_real 9 (by decide)]
  norm_cast

private theorem grid_injective (β : ℝ) : Function.Injective (fun i : Fin 9 => point 9 β i.val) := by
  intro i j eq
  obtain ⟨u,hu⟩ := represent β i
  obtain ⟨v,hv⟩ := represent β j
  change point 9 β i.val = point 9 β j.val at eq
  rw [hu,hv] at eq
  have dif : (i.val:ℝ)-(j.val:ℝ)=9*((v:ℝ)-(u:ℝ)) := by linarith
  have idif : (i.val:ℤ)-(j.val:ℤ)=9*(v-u) := by exact_mod_cast dif
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  omega

private theorem carry {i j k : Fin 9} (β : ℝ) (w : ℤ)
    (he : (i.val:ℤ)+(k.val:ℤ)-2*(j.val:ℤ)=9*w) :
    ∃ z : ℤ, point 9 β i.val + point 9 β k.val - 2*point 9 β j.val = z := by
  obtain ⟨u,hu⟩ := represent β i
  obtain ⟨v,hv⟩ := represent β j
  obtain ⟨t,ht⟩ := represent β k
  refine ⟨w+u+t-2*v,?_⟩
  rw [hu,hv,ht]
  have eq : (i.val:ℝ)+(k.val:ℝ)-2*(j.val:ℝ)=9*(w:ℝ) := by exact_mod_cast he
  push_cast
  linarith

/-- Every translate of the nine-point grid hits such a mask in at most five sites. -/
theorem grid_ceiling {T : Set ℝ} {f : ℝ → ℝ} (gap : StrictFour T f) (β : ℝ) :
    (gridAlphabet 9 T β).card ≤ 5 := by
  classical
  apply nine_ceiling _ (fun i => f (point 9 β i.val))
  intro a d hd h0 h1 h2 h3
  have facts : ∀ a d : Fin 9, let i := a; let j := a+d; let k := a+2*d; let l := a+3*d
      let w : ℤ := i.val+k.val-2*(j.val:ℤ)
      let v : ℤ := j.val+l.val-2*(k.val:ℤ)
      w = 9*(w/9) ∧ v = 9*(v/9) ∧ (d ≠ 0 → i ≠ k) := by decide
  obtain ⟨h,h',hn⟩ := facts a d
  obtain ⟨u,hu⟩ := carry (i:=a) (j:=a+d) (k:=a+2*d) β _ h
  obtain ⟨v,hv⟩ := carry (i:=a+d) (j:=a+2*d) (k:=a+3*d) β _ h'
  have hit {i : Fin 9} (hi : i ∈ gridAlphabet 9 T β) : point 9 β i.val ∈ T :=
    (mem_filter.mp hi).2
  exact gap _ _ _ _ u v (hit h0) (hit h1) (hit h2) (hit h3) hu hv
    (fun eq => hn hd (grid_injective β eq))

/-- Haar averaging the nine-point bound gives the sharp scalar potential ceiling. -/
theorem volume_ceiling {T : Set ℝ} {f : ℝ → ℝ} (hm : MeasurableSet T)
    (hu : T ⊆ Set.Ico 0 1) (gap : StrictFour T f) : volume.real T ≤ 5/9 := by
  obtain ⟨β,hβ⟩ := grid_alphabet_lower 9 T hm hu
  have h : ((gridAlphabet 9 T β).card:ℝ) ≤ 5 := by exact_mod_cast grid_ceiling gap β
  norm_num at hβ
  linarith

/-- The two-band example realizes the greatest possible circle density, with
weight between zero and three and gap at least the squared displacement. -/
theorem attained : ∃ (T : Set ℝ) (f : ℝ → ℝ), MeasurableSet T ∧ T ⊆ Set.Ico 0 1 ∧
    volume.real T = 5/9 ∧ (∀ x ∈ T, 0 ≤ f x ∧ f x ≤ 3) ∧ StrictFour T f := by
  refine ⟨Erdos142FourMask.bands,Erdos142FourMask.weight,
    measurableSet_Ico.union measurableSet_Ico,?_,?_,fun _ h => Erdos142FourMask.bounds h,?_⟩
  · rintro x (⟨hx,hy⟩|⟨hx,hy⟩) <;> constructor <;> linarith
  · have hd : Disjoint (Set.Ico (0:ℝ) (1/3)) (Set.Ico (5/9) (7/9)) := by
      rw [Set.disjoint_left]; intro x hx hy; linarith [hx.2,hy.1]
    rw [Erdos142FourMask.bands,measureReal_union hd measurableSet_Ico (by simp [Real.volume_Ico])
      (by simp [Real.volume_Ico]),Real.volume_real_Ico,Real.volume_real_Ico]
    norm_num
  · intro a b c d u v ha hb hc hd h1 h2 hn
    have pos : 0 < (c-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm)
    linarith [Erdos142FourMask.gap ha hb hc hd h1 h2]

/-- Circular distance of two representatives in `[0,1)`. -/
noncomputable def circleDist (a c : ℝ) : ℝ := min |c-a| (1-|c-a|)

/-- Densities achievable with a bounded scalar potential controlling squared circular distance. -/
def densities : Set ℝ := {ρ | ∃ (T : Set ℝ) (f : ℝ → ℝ) (H : ℝ),
  MeasurableSet T ∧ T ⊆ Set.Ico 0 1 ∧ volume.real T = ρ ∧
  (∀ x ∈ T, 0 ≤ f x ∧ f x ≤ H) ∧ ∀ a b c d : ℝ, ∀ u v : ℤ,
    a ∈ T → b ∈ T → c ∈ T → d ∈ T → a+c-2*b=u → b+d-2*c=v →
    (circleDist a c)^2 ≤ f a+f d-f b-f c}

private theorem dist_bounds {a c : ℝ} (ha : a ∈ Set.Ico 0 1) (hc : c ∈ Set.Ico 0 1) :
    0 ≤ circleDist a c ∧ circleDist a c ≤ |c-a| ∧ (a ≠ c → 0 < circleDist a c) := by
  have hab : |c-a| < 1 := abs_lt.mpr ⟨by linarith [ha.2,hc.1],by linarith [ha.1,hc.2]⟩
  exact ⟨le_min (abs_nonneg _) (by linarith),min_le_left _ _,
    fun hn => lt_min (abs_pos.mpr (sub_ne_zero.mpr hn.symm)) (by linarith)⟩

/-- The optimal Haar density is exactly `5/9`, with the genuine squared circular
first-to-third displacement and a bounded scalar potential in the hypothesis. -/
theorem five_ninths_greatest : IsGreatest densities (5/9) := by
  constructor
  · refine ⟨Erdos142FourMask.bands,Erdos142FourMask.weight,3,
      measurableSet_Ico.union measurableSet_Ico,?_,?_,fun _ h => Erdos142FourMask.bounds h,?_⟩
    · rintro x (⟨hx,hy⟩|⟨hx,hy⟩) <;> constructor <;> linarith
    · have hs := Erdos142FourMask.area
      have nn := measureReal_nonneg (μ:=volume) (s:=Erdos142FourMask.bands)
      rw [Erdos142FourMask.square,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod] at hs
      nlinarith
    · intro a b c d u v ha hb hc hd h1 h2
      have unit {x} (hx : x ∈ Erdos142FourMask.bands) : x ∈ Set.Ico (0:ℝ) 1 := by
        rcases hx with ⟨hx,hy⟩|⟨hx,hy⟩ <;> constructor <;> linarith
      obtain ⟨h0,habs,_⟩ := dist_bounds (unit ha) (unit hc)
      have hsq := sq_le_sq' (by linarith [abs_nonneg (c-a)] : -|c-a| ≤ circleDist a c) habs
      rw [sq_abs] at hsq
      exact hsq.trans (Erdos142FourMask.gap ha hb hc hd h1 h2)
  · rintro ρ ⟨T,f,H,hm,hu,rfl,_,g⟩
    apply volume_ceiling hm hu (f:=f)
    intro a b c d u v ha hb hc hd h1 h2 hn
    have hp := (dist_bounds (hu ha) (hu hc)).2.2 hn
    linarith [sq_pos_of_pos hp,g a b c d u v ha hb hc hd h1 h2]

end Erdos142FourCeiling
