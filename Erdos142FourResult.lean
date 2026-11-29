import Erdos142FourMask
import Erdos142TorusFinite
import Erdos142TorusAsymptotic
import Erdos142GeneralPacking

/-! The two-interval mask gives a lower bound specifically for four-term progressions. -/

namespace Erdos142FourMask
open Erdos142Torus Erdos142General Finset MeasureTheory

noncomputable def bands : Set ℝ := Set.Ico 0 (1/3) ∪ Set.Ico (5/9) (7/9)
noncomputable def square : Set Point := bands ×ˢ bands

theorem area : volume.real square = (5/9:ℝ)^2 := by
  have hd : Disjoint (Set.Ico (0:ℝ) (1/3)) (Set.Ico (5/9) (7/9)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2,hy.1]
  have h : volume.real bands = 5/9 := by
    rw [bands,measureReal_union hd measurableSet_Ico (by simp [Real.volume_Ico]) (by simp [Real.volume_Ico]),Real.volume_real_Ico,Real.volume_real_Ico]
    norm_num
  rw [square,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod,h,pow_two]

theorem measurable_square : MeasurableSet square :=
  (measurableSet_Ico.union measurableSet_Ico).prod (measurableSet_Ico.union measurableSet_Ico)

theorem unit_square : square ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1 := by
  have sub : bands ⊆ Set.Ico 0 1 := by
    intro x hx
    rcases hx with h|h  <;> obtain ⟨h₁,h₂⟩ := h  <;> constructor  <;> linarith
  exact Set.prod_mono sub sub

noncomputable def score (p : Point) : ℝ := weight p.1 + weight p.2

theorem score_bounds {p : Point} (hp : p ∈ square) : 0 ≤ score p ∧ score p ≤ 6 := by
  obtain ⟨hl₁,hu₁⟩ := bounds (show Mem p.1 from hp.1)
  obtain ⟨hl₂,hu₂⟩ := bounds (show Mem p.2 from hp.2)
  unfold score
  constructor  <;> linarith

theorem score_gap {p q r s : Point} (hp : p ∈ square) (hq : q ∈ square)
    (hr : r ∈ square) (hs : s ∈ square) (h₁ : Mid p q r) (h₂ : Mid q r s) :
    distSq p r  ≤  score p + score s - score q - score r := by
  obtain ⟨u,v,hu,hv⟩ := h₁
  obtain ⟨w,z,hw,hz⟩ := h₂
  have ha := gap (u:=u) (v:=w) (show Mem p.1 from hp.1) (show Mem q.1 from hq.1)
    (show Mem r.1 from hr.1) (show Mem s.1 from hs.1) (by linarith) (by linarith)
  have hb := gap (u:=v) (v:=z) (show Mem p.2 from hp.2) (show Mem q.2 from hq.2)
    (show Mem r.2 from hr.2) (show Mem s.2 from hs.2) (by linarith) (by linarith)
  unfold distSq score
  nlinarith only [ha,hb]

/-- The four-term construction retains area 25/81 per pair of radix coordinates. -/
theorem four_radix {k : ℕ} (hk : 4 ≤ k) : RadixCountingBound (r k) ((5/9)^2) 6 := by
  classical
  intro m d N hm _ hN
  obtain ⟨b,S,hS,hsize,hin⟩ := select_torus_blocks square
    (by norm_num : 0 ≤ (5/9:ℝ)^2) area.ge measurable_square unit_square m N d
  let X := position m b
  let total (j : ℕ) := ∑ i  ∈  range d, score (X i j)
  let sc : ℝ := 4*(m:ℝ)^2
  let level (j : ℕ) := ⌊sc*total j⌋₊
  let bins := range (⌊sc*(d*6)⌋₊+1)
  have sc₀ : 0 ≤ sc := by dsimp [sc]; positivity
  have tz {j} (hj : j ∈ S) : 0 ≤ total j :=
    sum_nonneg (fun i hi => (score_bounds (hin j hj i (mem_range.mp hi))).1)
  have into (j) (hj : j ∈ S) : level j ∈ bins := by
    apply mem_range.mpr ∘ Nat.lt_succ_of_le ∘ Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_left _ sc₀
    calc
      total j  ≤  ∑ _i  ∈  range d, (6:ℝ) :=
        sum_le_sum (fun i hi => (score_bounds (hin j hj i (mem_range.mp hi))).2)
      _ = _ := by simp
  have free (l : ℕ) : APFree k (S.filter (fun j => level j=l)) := by
    intro a u h
    by_contra hu
    let p (t : ℕ) := a+t*u
    have part (t : ℕ) (ht : t < 4) : p t ∈ S ∧ level (p t)=l :=
      mem_filter.mp (h t (ht.trans_le hk))
    obtain ⟨p₀,l₀⟩ := part 0 (by decide)
    obtain ⟨p₁,l₁⟩ := part 1 (by decide)
    obtain ⟨p₂,l₂⟩ := part 2 (by decide)
    obtain ⟨p₃,l₃⟩ := part 3 (by decide)
    have hne : p 0 ≠ p 2 := by dsimp [p]; omega
    obtain ⟨i,hi,hfar⟩ := position_far hm hne ((mem_range.mp (hS p₀)).trans_le hN)
      ((mem_range.mp (hS p₂)).trans_le hN) b
    let delta (i : ℕ) := distSq (X i (p 0)) (X i (p 2))
    change 2  ≤  sc*delta i at hfar
    have dsum : delta i  ≤  ∑ j  ∈  range d, delta j :=
      single_le_sum (f:=delta) (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr hi)
    have htot : ∑ j  ∈  range d, delta j  ≤  total (p 0)+total (p 3)-total (p 1)-total (p 2) := by
      have hgap (j : ℕ) (hj : j ∈ range d) :=
        score_gap (hin _ p₀ j (mem_range.mp hj)) (hin _ p₁ j (mem_range.mp hj))
          (hin _ p₂ j (mem_range.mp hj)) (hin _ p₃ j (mem_range.mp hj))
          (position_mid (show p 0+p 2=p 1+p 1 by dsimp [p]; ring) m b j)
          (position_mid (show p 1+p 3=p 2+p 2 by dsimp [p]; ring) m b j)
      simpa only [total,delta,X,sum_add_distrib,sum_sub_distrib] using sum_le_sum hgap
    have hscl := mul_le_mul_of_nonneg_left (dsum.trans htot) sc₀
    have low {x : ℕ} (hx : x ∈ S) (hl : level x=l) : (l:ℝ) ≤ sc*total x := by
      rw [←hl]
      exact Nat.floor_le (mul_nonneg sc₀ (tz hx))
    have high {x : ℕ} (hl : level x=l) : sc*total x  <  (l:ℝ)+1 := by
      rw [←hl]
      exact Nat.lt_floor_add_one _
    nlinarith only [low p₁ l₁,low p₂ l₂,high l₀,high l₃,hscl,hfar]
  have count : S.card  ≤  (⌊sc*(d*6)⌋₊+1)*r k N := calc
    S.card = ∑ l  ∈  bins, (S.filter (fun j => level j=l)).card := card_eq_sum_card_fiberwise into
    _  ≤  ∑ _l  ∈  bins, r k N := sum_le_sum (fun l _ =>
      le_r (fun j hj => hS (mem_filter.mp hj).1) (free l))
    _ = _ := by simp [bins]
  have hr : (S.card:ℝ)  ≤  ((⌊sc*(d*6)⌋₊:ℝ)+1)*r k N := by exact_mod_cast count
  exact hsize.trans (hr.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (show 0 ≤ sc*(d*6) by positivity)) _) (by positivity)))

/-- A four-term progression-free set with every coefficient strictly above
two times the square root of log(81/25). -/
theorem four_lower {k : ℕ} (hk : 4 ≤ k) {c : ℝ}
    (hc : 2*Real.sqrt (Real.log (81/25)) < c) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*Real.exp (-c*Real.sqrt (Real.log N))  ≤  r k N := by
  apply eventually_lower_of_radix_counting (by norm_num : 0 < (5/9:ℝ)^2)
    (by norm_num) (by norm_num : (0:ℝ) < 6) (four_radix hk)
  convert hc using 2; norm_num

/-- Strict comparison with the threshold transferred from the patched three-term construction. -/
theorem four_threshold_lt_three :
    2*Real.sqrt (Real.log (81/25)) < 2*Real.sqrt (Real.log (2592/757)) := by
  have hp : 0 ≤ Real.log (81/25) := Real.log_nonneg (by norm_num)
  have hl : Real.log (81/25) < Real.log (2592/757) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  linarith [Real.sqrt_lt_sqrt hp hl]

end Erdos142FourMask
