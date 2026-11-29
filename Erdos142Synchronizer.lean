import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Tactic

/-! Two short omitted intervals force the folded readings of a long circle progression
  to form an ordinary real arithmetic progression. -/

noncomputable section
namespace Erdos142Synchronizer
open Set MeasureTheory

/-- A first cut in the unit interval and a second cut after multiplication by `M`. -/
def mask (M : ℕ) (g h : ℝ) : Set ℝ :=
  Ico 0 (1-g) ∩ (fun x : ℝ => Int.fract ((M:ℝ)*x)) ⁻¹' Ico 0 (1-h)

/-- A move at most as long as the omitted arc cannot wrap between two retained readings. -/
theorem cut_step {x y e g : ℝ} (hx : x ∈ Ico 0 (1-g)) (hy : y ∈ Ico 0 (1-g))
    (he : |e| ≤ g) (hz : ∃ z : ℤ, y-x-e = z) : y = x+e := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  obtain ⟨he0,he1⟩ := abs_le.mp he
  have hl : (-1:ℝ) < z := by linarith
  have hu : (z:ℝ) < 1 := by linarith
  have hl' : (-1:ℤ) < z := by exact_mod_cast hl
  have hu' : z < (1:ℤ) := by exact_mod_cast hu
  have h0 : z=0 := by omega
  rw [h0, Int.cast_zero] at hz
  linarith

/-- A whole finite progression in the retained arc uses one real step. -/
theorem affine_of_cut (x d g : ℝ) (z : ℤ) (k : ℕ) (he : |d-z| ≤ g)
    (hits : ∀ j < k, Int.fract (x+(j:ℝ)*d) < 1-g) :
    ∀ j < k, Int.fract (x+(j:ℝ)*d) = Int.fract x + (j:ℝ)*(d-z) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hj' : j < k := by omega
    have hs := cut_step (g:=g) (e:=d-z)
      (show Int.fract (x+(j:ℝ)*d) ∈ Ico 0 (1-g) from ⟨Int.fract_nonneg _,hits j hj'⟩)
      (show Int.fract (x+((j+1:ℕ):ℝ)*d) ∈ Ico 0 (1-g) from ⟨Int.fract_nonneg _,hits _ hj⟩) he
      (by refine ⟨⌊x+(j:ℝ)*d⌋ - ⌊x+((j+1:ℕ):ℝ)*d⌋ + z, ?_⟩
          simp only [Int.fract, Int.cast_add, Int.cast_sub, Nat.cast_add, Nat.cast_one]
          ring)
    rw [hs, ih hj']
    push_cast
    ring

theorem fract_fold (M : ℕ) (x : ℝ) : Int.fract ((M:ℝ)*Int.fract x) = Int.fract ((M:ℝ)*x) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-((M:ℤ)*⌊x⌋), ?_⟩
  simp only [Int.fract, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

/-- A progression in the retained arc has slope within `(1-g)/(k-1)`
of a rational with denominator at most `Q`, after clearing that denominator. -/
theorem slope_near_rational (Q k : ℕ) (hQ : 0 < Q) (hk : Q < k) (x d g : ℝ)
    (hg : 1/((Q:ℝ)+1) ≤ g)
    (hits : ∀ j < k, Int.fract (x+(j:ℝ)*d) ∈ Ico 0 (1-g)) :
    ∃ (q : ℕ) (z : ℤ), 0 < q ∧ q ≤ Q ∧
      ((k:ℝ)-1)*|(q:ℝ)*d-z| ≤ (q:ℝ)*(1-g) := by
  have hk2 : 2 ≤ k := by omega
  let y (j : ℕ) := Int.fract (x+(j:ℝ)*d)
  have hcut (j : ℕ) (hj : j < k) : y j ∈ Ico 0 (1-g) := hits j hj
  have run (q : ℕ) (z : ℤ) (he : |(q:ℝ)*d-z| ≤ g) (a L : ℕ) (hL : a+q*L < k) :
      y a + (L:ℝ)*((q:ℝ)*d-z) ∈ Ico 0 (1-g) := by
    have htrack := affine_of_cut (x+(a:ℝ)*d) ((q:ℝ)*d) g z (L+1) he (by
      intro j hj
      have hstep := Nat.mul_le_mul_left q (show j ≤ L by omega)
      have h := (hcut (a+q*j) (by omega)).2
      dsimp only [y] at h
      convert h using 2
      push_cast
      ring)
    rw [show y a = Int.fract (x+(a:ℝ)*d) by rfl, ←htrack L (Nat.lt_succ_self _)]
    have hh := hcut (a+q*L) hL
    dsimp only [y] at hh
    convert hh using 2
    push_cast
    ring
  by_cases hc : |d-round d| ≤ g
  · refine ⟨1,round d,by decide,hQ,?_⟩
    have H := run 1 (round d) (by simpa using hc) 0 (k-1) (by omega)
    have H0 := hcut 0 (by omega)
    have hk' : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    simp only [Nat.cast_one,one_mul,hk',mem_Ico] at H ⊢
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [← abs_of_nonneg (sub_nonneg.mpr hk1),← abs_mul,abs_le]
    constructor <;> linarith [H0.1,H0.2,H.1,H.2]
  obtain ⟨q,hq,hqQ,he⟩ := Real.exists_nat_abs_mul_sub_round_le d hQ
  let z := round ((q:ℝ)*d)
  let e := (q:ℝ)*d-z
  let L := (k-2)/q
  have hL : q*L ≤ k-2 := Nat.mul_div_le _ _
  have hrem := Nat.mod_add_div (k-2) q
  have hsmall := Nat.mod_lt (k-2) hq
  have hlen : k-1 ≤ q*(L+1) := by dsimp [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have he' : |e| ≤ g := he.trans hg
  have H0 := hcut 0 (by omega)
  have H1 := hcut 1 (by omega)
  have R0 := run q z he' 0 L (by omega)
  have R1 := run q z he' 1 L (by omega)
  change 0 ≤ y 0 + (L:ℝ)*e ∧ y 0 + (L:ℝ)*e < 1-g at R0
  change 0 ≤ y 1 + (L:ℝ)*e ∧ y 1 + (L:ℝ)*e < 1-g at R1
  have hs : g < |y 1-y 0| := by
    have rep : y 1-y 0 = d - (⌊x+d⌋-⌊x⌋:ℤ) := by
      simp only [y, Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero,Int.fract,Int.cast_sub]
      ring
    rw [rep]
    exact lt_of_lt_of_le (lt_of_not_ge hc) (round_le d _)
  have hsum : ((L:ℝ)+1)*|e| ≤ 1-g := by
    have hb := lt_of_le_of_lt he' hs
    rcases le_total (y 0) (y 1) with hi | hi <;>
      rcases le_total 0 e with hp | hp
    all_goals simp [abs_of_nonneg,abs_of_nonpos,sub_nonneg.mpr,sub_nonpos.mpr,hi,hp] at hb ⊢
    all_goals nlinarith [H0.1,H0.2,H1.1,H1.2,R0.1,R0.2,R1.1,R1.2]
  refine ⟨q,z,hq,hqQ,?_⟩
  change ((k:ℝ)-1)*|e| ≤ (q:ℝ)*(1-g)
  have hlen' : (k:ℝ)-1 ≤ (q:ℝ)*((L:ℝ)+1) := by
    rw [← Nat.cast_one,← Nat.cast_sub (by omega),← Nat.cast_add,← Nat.cast_mul]
    exact_mod_cast hlen
  calc
    _ ≤ ((q:ℝ)*((L:ℝ)+1))*|e| := mul_le_mul_of_nonneg_right hlen' (abs_nonneg _)
    _ = (q:ℝ)*(((L:ℝ)+1)*|e|) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

/-- The actual signed folded step. Any positive common multiple of `1,...,Q` works. -/
theorem synchronized_sharp (Q M k : ℕ) (hQ : 0 < Q) (hk : Q < k)
    (hM : ∀ q, 0 < q → q ≤ Q → q ∣ M) (x d g h : ℝ)
    (hg : 1/((Q:ℝ)+1) ≤ g) (hh : (1-g)*(M:ℝ)/((k:ℝ)-1) ≤ h)
    (hits : ∀ j < k, Int.fract (x + (j:ℝ)*d) ∈
      mask M g h) :
    ∃ z : ℤ, |(M:ℝ)*d-z| ≤ h ∧
      ∀ j < k, Int.fract ((M:ℝ)*Int.fract (x+(j:ℝ)*d)) =
        Int.fract ((M:ℝ)*x) + (j:ℝ)*((M:ℝ)*d-z) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨q,z,hq,hqQ,hd⟩ := slope_near_rational Q k hQ hk x d g hg fun j hj => (hits j hj).1
  obtain ⟨b,hb⟩ := hM q hq hqQ
  have hb' : (M:ℝ) = (q:ℝ)*b := by exact_mod_cast hb
  let Z : ℤ := (b:ℤ)*z
  have hstep : (M:ℝ)*d-Z = (b:ℝ)*((q:ℝ)*d-z) := by dsimp [Z]; push_cast; rw [hb']; ring
  have hbound : |(M:ℝ)*d-Z| ≤ h := by
    apply le_trans _ hh
    apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 1 < k by omega)))).mpr
    rw [hstep,abs_mul,abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    calc
      _ = (b:ℝ)*(((k:ℝ)-1)*|(q:ℝ)*d-z|) := by ring
      _ ≤ (b:ℝ)*((q:ℝ)*(1-g)) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = _ := by rw [hb']; ring
  refine ⟨Z,hbound,?_⟩
  have hh := affine_of_cut ((M:ℝ)*x) ((M:ℝ)*d) h Z k hbound (by
    intro j hj
    have H := (hits j hj).2.2
    dsimp only at H
    rw [fract_fold] at H
    convert H using 2
    ring)
  intro j hj
  rw [fract_fold,show (M:ℝ)*(x+(j:ℝ)*d) = (M:ℝ)*x+(j:ℝ)*((M:ℝ)*d) by ring]
  exact hh j hj


/-- The actual signed folded step. Any positive common multiple of `1,...,Q` works. -/
theorem synchronized_with_cut (Q M k : ℕ) (hQ : 0 < Q) (hk : Q < k)
    (hM : ∀ q, 0 < q → q ≤ Q → q ∣ M) (x d g h : ℝ)
    (hg : 1/((Q:ℝ)+1) ≤ g) (hh : (1-g)*(M:ℝ)/((k:ℝ)-Q) ≤ h)
    (hits : ∀ j < k, Int.fract (x + (j:ℝ)*d) ∈
      mask M g h) :
    ∃ z : ℤ, |(M:ℝ)*d-z| ≤ h ∧
      ∀ j < k, Int.fract ((M:ℝ)*Int.fract (x+(j:ℝ)*d)) =
        Int.fract ((M:ℝ)*x) + (j:ℝ)*((M:ℝ)*d-z) := by
  have hk0 : 0 < k := by omega
  have hwidth : 0 ≤ 1-g := (Int.fract_nonneg _).trans (hits 0 hk0).1.2.le
  apply synchronized_sharp Q M k hQ hk hM x d g h hg _ hits
  apply le_trans _ hh
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  exact div_le_div_of_nonneg_left (mul_nonneg hwidth (Nat.cast_nonneg _))
    (sub_pos.mpr (by exact_mod_cast hk)) (by linarith)

/-- A convenient specialization with a step bound depending only on `Q,M,k`. -/
theorem synchronized (Q M k : ℕ) (hQ : 0 < Q) (hk : Q < k)
    (hM : ∀ q, 0 < q → q ≤ Q → q ∣ M) (x d : ℝ)
    (hits : ∀ j < k, Int.fract (x + (j:ℝ)*d) ∈
      mask M (1/((Q:ℝ)+1)) ((M:ℝ)/((k:ℝ)-Q))) :
    ∃ z : ℤ, |(M:ℝ)*d-z| ≤ (M:ℝ)/((k:ℝ)-Q) ∧
      ∀ j < k, Int.fract ((M:ℝ)*Int.fract (x+(j:ℝ)*d)) =
        Int.fract ((M:ℝ)*x) + (j:ℝ)*((M:ℝ)*d-z) := by
  apply synchronized_with_cut Q M k hQ hk hM x d _ _ le_rfl _ hits
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast hk.le))
  have hg : 0 ≤ 1/((Q:ℝ)+1) := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) hg]

/-- The least positive frequency divisible by every Dirichlet denominator up to `Q`. -/
def frequency (Q : ℕ) : ℕ := (Finset.Icc 1 Q).lcm id

theorem dvd_frequency {q Q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q) : q ∣ frequency Q :=
  Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hq,hqQ⟩)

theorem frequency_pos (Q : ℕ) : 0 < frequency Q := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

theorem measurableSet_mask (M : ℕ) (g h : ℝ) : MeasurableSet (mask M g h) :=
  measurableSet_Ico.inter ((measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Ico)

abbrev unitVolume : Measure ℝ := volume.restrict (Ico 0 1)

/-- The folded reading of a uniform point is uniform. -/
theorem measurePreserving_fold (M : ℕ) (hM : 0 < M) :
    MeasurePreserving (fun x : ℝ => Int.fract ((M:ℝ)*x)) unitVolume unitVolume := by
  let quotient : ℝ → UnitAddCircle := (↑)
  let repr (b : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 b).val
  have hq : MeasurePreserving quotient unitVolume volume := by
    rw [unitVolume, restrict_Ico_eq_restrict_Ioc]
    simpa [quotient] using UnitAddCircle.measurePreserving_mk 0
  have hr : Measurable repr :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hrepr (x : ℝ) : repr (quotient x) = Int.fract x := by
    change (AddCircle.equivIco 1 0 (x : UnitAddCircle)).val = Int.fract x
    nth_rw 1 [← AddCircle.coe_fract x]
    have hx : Int.fract x ∈ Ico 0 (0+(1:ℝ)) := ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one x⟩
    rw [AddCircle.equivIco_coe_eq hx]
  have hp : MeasurePreserving repr volume unitVolume := by
    refine ⟨hr, ?_⟩
    rw [← hq.map_eq, Measure.map_map hr hq.measurable]
    calc
      _ = Measure.map id unitVolume := Measure.map_congr (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b:=1))] with x hx
        exact (hrepr x).trans (Int.fract_eq_self.mpr hx))
      _ = _ := Measure.map_id
  have hm := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
    (n:=(M:ℤ)) (by exact_mod_cast hM.ne')
  convert hp.comp (hm.comp hq) using 1
  funext x
  change Int.fract ((M:ℝ)*x) = repr ((M:ℤ) • (x : UnitAddCircle))
  simpa [quotient, nsmul_eq_mul] using (hrepr ((M:ℕ) • x)).symm

/-- The two omitted arcs cost at most the sum of their lengths. -/
theorem mask_density (M : ℕ) (hM : 0 < M) {g h : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h) : 1-g-h ≤ volume.real (mask M g h) := by
  let : IsProbabilityMeasure unitVolume := ⟨by simp [unitVolume, Real.volume_Ico]⟩
  let A := Ico (0:ℝ) (1-g)
  let B := (fun x : ℝ => Int.fract ((M:ℝ)*x)) ⁻¹' Ico 0 (1-h)
  have hA : A ⊆ Ico 0 1 := fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  have hH : Ico (0:ℝ) (1-h) ⊆ Ico 0 1 := fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  have hB : MeasurableSet B := (measurePreserving_fold M hM).measurable measurableSet_Ico
  have hcut (a : ℝ) (hc : Ico (0:ℝ) (1-a) ⊆ Ico 0 1) :
      1-a ≤ unitVolume.real (Ico (0:ℝ) (1-a)) := by
    rw [unitVolume, measureReal_restrict_apply measurableSet_Ico, inter_eq_left.mpr hc,
      Real.volume_real_Ico, sub_zero]
    exact le_max_left _ _
  have hbvol : unitVolume.real B = unitVolume.real (Ico (0:ℝ) (1-h)) := by
    simp only [measureReal_def,B,(measurePreserving_fold M hM).measure_preimage
      (measurableSet_Ico (a:=(0:ℝ)) (b:=1-h)).nullMeasurableSet]
  have hsize : unitVolume.real (A ∪ B) ≤ 1 := by
    simpa [measureReal_def] using (measureReal_mono (μ:=unitVolume) (subset_univ (A ∪ B)))
  have hcalc := measureReal_union_add_inter (μ:=unitVolume) (s:=A) hB
  have hmeasure : unitVolume.real (A ∩ B) = volume.real (mask M g h) := by
    rw [unitVolume,measureReal_restrict_apply (measurableSet_Ico.inter hB),
      inter_eq_left.mpr (inter_subset_left.trans hA)]
    rfl
  dsimp only [A] at hmeasure hcalc hsize
  rw [hmeasure, hbvol] at hcalc
  linarith [hcut g hA,hcut h hH]

/-- Every prescribed positive density loss is achieved at all sufficiently large lengths. -/
theorem arbitrarily_dense {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ k : ℕ in Filter.atTop,
      Q < k ∧ 1-ε ≤ volume.real
        (mask (frequency Q) (1/((Q:ℝ)+1)) ((frequency Q:ℝ)/((k:ℝ)-Q))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2/ε)
  have hq0 : 0 < q := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 2/ε) hq
  have hg : 1/((q:ℝ)+1) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hq' := (div_lt_iff₀ hε).mp hq
    nlinarith
  refine ⟨q,hq0,?_⟩
  obtain ⟨K,hK⟩ := exists_nat_gt ((q:ℝ)+2*(frequency q:ℝ)/ε)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hlarge : (q:ℝ)+2*(frequency q:ℝ)/ε < k :=
    hK.trans_le (by exact_mod_cast hk)
  have hqk : (q:ℝ) < k := by linarith [show 0 ≤ 2*(frequency q:ℝ)/ε by positivity]
  have hm : (frequency q:ℝ)/((k:ℝ)-q) ≤ ε/2 := by
    apply (div_le_iff₀ (sub_pos.mpr hqk)).mpr
    have haux : 2*(frequency q:ℝ)/ε < (k:ℝ)-q := by linarith
    have := (div_lt_iff₀ hε).mp haux
    linarith
  refine ⟨by exact_mod_cast hqk,?_⟩
  have H := mask_density (frequency q) (frequency_pos q)
    (show 0 ≤ 1/((q:ℝ)+1) by positivity)
    (div_nonneg (Nat.cast_nonneg (frequency q)) (sub_nonneg.mpr hqk.le))
  linarith


/-- Exact Lebesgue density, as a finite sum of clipped interval lengths. -/
theorem mask_density_exact (M : ℕ) (hM : 0 < M) {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    volume.real (mask M g h) = ∑ i ∈ Finset.range M,
      max (min (1-g) (((i:ℝ)+1-h)/M) - (i:ℝ)/M) 0 := by
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  let cell (i : ℕ) := Ico ((i:ℝ)/M) (min (1-g) (((i:ℝ)+1-h)/M))
  have hfloor {i : ℕ} {x : ℝ} (hx : x ∈ cell i) : ⌊(M:ℝ)*x⌋ = (i:ℤ) := by
    have hlo := (div_le_iff₀ hMp).mp hx.1
    have hhi := (lt_div_iff₀ hMp).mp (lt_min_iff.mp hx.2).2
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> nlinarith
  have hunion : mask M g h = ⋃ i ∈ Finset.range M, cell i := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨⟨hx0,hxt⟩,_,hxf⟩ := hx
      change Int.fract ((M:ℝ)*x) < 1-h at hxf
      let i := ⌊(M:ℝ)*x⌋₊
      have hxM : 0 ≤ (M:ℝ)*x := mul_nonneg hMp.le hx0
      have hi : (i:ℝ) ≤ (M:ℝ)*x := Nat.floor_le hxM
      have hi' : (i:ℝ) = (⌊(M:ℝ)*x⌋:ℤ) := natCast_floor_eq_intCast_floor hxM
      have him : (i:ℝ) < M := hi.trans_lt <| mul_lt_of_lt_one_right hMp (by linarith : x < 1)
      refine ⟨i,by exact_mod_cast him, (div_le_iff₀ hMp).mpr (by linarith [mul_comm x (M:ℝ)]),
        lt_min hxt ((lt_div_iff₀ hMp).mpr ?_)⟩
      rw [Int.fract, ← hi'] at hxf
      linarith [mul_comm x (M:ℝ)]
    · rintro ⟨i,_,hx⟩
      have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg i) hMp.le).trans hx.1
      refine ⟨⟨hx0,(lt_min_iff.mp hx.2).1⟩,Int.fract_nonneg _,?_⟩
      change Int.fract ((M:ℝ)*x) < 1-h
      rw [Int.fract,hfloor hx,Int.cast_natCast]
      linarith [(lt_div_iff₀ hMp).mp (lt_min_iff.mp hx.2).2, mul_comm x (M:ℝ)]
  rw [hunion, measureReal_biUnion_finset (μ:=volume) (f:=cell) (by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have e := (hfloor hi).symm.trans (hfloor hj)
    exact hij (by exact_mod_cast e)) (fun _ _ => measurableSet_Ico)
    (fun _ _ => by simp [cell,Real.volume_Ico])]
  simp [cell,Real.volume_real_Ico]

theorem mask_eight_density : volume.real (mask 2 (1/3) (2/9)) = 5/9 := by
  rw [mask_density_exact 2 (by decide) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

theorem mask_sixteen_density : volume.real (mask 2 (1/3) (2/21)) = 13/21 := by
  rw [mask_density_exact 2 (by decide) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

/-- The sharper step bound gives a length-eight mask of density `4/7`. -/
theorem sharp_mask_eight_density : volume.real (mask 2 (1/3) (4/21)) = 4/7 := by
  rw [mask_density_exact 2 (by decide) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

/-- The sharper step bound gives a length-sixteen mask of density `28/45`. -/
theorem sharp_mask_sixteen_density : volume.real (mask 2 (1/3) (4/45)) = 28/45 := by
  rw [mask_density_exact 2 (by decide) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ]

end Erdos142Synchronizer
