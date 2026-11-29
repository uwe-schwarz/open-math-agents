import Mathlib

/-! Weighted sifting for finite abelian groups, in counting normalization.
The common shifts are counted directly, including tuples with repetitions.
The weighted identity is Lemma 4.6 of Raghavan, arXiv:2603.27045.
-/

noncomputable section
namespace Erdos142Sifting

open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of ordered pairs in A with difference d. -/
def diffCount (A : Finset G) (d : G) : ℕ :=
  (A.filter (fun b => b+d ∈ A)).card

/-- Points in C belonging to every translate A+sᵢ. -/
def sift {p : ℕ} (A C : Finset G) (s : Fin p → G) : Finset G :=
  C.filter (fun x => ∀ i, x-s i ∈ A)

omit [Fintype G] in
@[simp] theorem mem_sift {p : ℕ} {A C : Finset G} {s : Fin p → G} {x : G} :
    x ∈ sift A C s ↔ x∈C ∧ ∀ i, x-s i ∈ A := by simp [sift]

omit [Fintype G] in
theorem sift_subset {p : ℕ} (A C : Finset G) (s : Fin p → G) : sift A C s ⊆ C :=
  filter_subset _ _

/-- Sum of a real test function over the differences of ordered pairs. -/
def pairs (C D : Finset G) (f : G → ℝ) : ℝ :=
  ∑ w ∈ C ×ˢ D, f (w.1-w.2)

/-- Collect ordered pairs by their difference, to convert a weighted moment
on the group into a moment over the Cartesian product. -/
theorem pairs_by_difference (C D : Finset G) (f : G → ℝ) :
    pairs C D f = ∑ d : G, ((D.filter (fun y => y+d∈C)).card:ℝ)*f d := by
  classical
  have partition := sum_fiberwise_of_maps_to (s:= C ×ˢ D) (t:=univ)
    (g:=fun w : G×G => w.1-w.2) (fun _ _ => mem_univ _) (fun w => f (w.1-w.2))
  rw [pairs,←partition]
  apply sum_congr rfl
  intro d _
  let E := (C ×ˢ D).filter (fun w => w.1-w.2=d)
  have size : E.card = (D.filter (fun y => y+d∈C)).card := by
    apply card_bij' (fun w _ => w.2) (fun y _ => (y+d,y))
    · intro w hw
      obtain ⟨hcd,e⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_product.mp hcd).2, by simpa [←e] using (mem_product.mp hcd).1⟩
    · intro y hy
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy',hy⟩,by simp⟩
    · intro w hw
      obtain ⟨_,e⟩ := mem_filter.mp hw
      exact Prod.ext (by dsimp; rw [←e]; abel) rfl
    · intro y _; rfl
  calc
    _ = ∑ _w ∈ E, f d := sum_congr rfl (fun _ hw => congrArg f (mem_filter.mp hw).2)
    _ = _ := by simp [size]

private theorem single_card (A : Finset G) (x : G) :
    (univ.filter (fun z : G => x-z∈A)).card = A.card := by
  apply card_bij' (fun z _ => x-z) (fun a _ => x-a)
  · intro z hz; exact (mem_filter.mp hz).2
  · intro a ha; simpa using ha
  · intro z _; simp
  · intro a _; simp

private theorem intersection_card (A : Finset G) (x y : G) :
    (univ.filter (fun z : G => x-z∈A ∧ y-z∈A)).card = diffCount A (x-y) := by
  apply card_bij' (fun z _ => y-z) (fun a _ => y-a)
  · intro z hz
    obtain ⟨_, hx, hy⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hy,by simpa only [show y-z+(x-y)=x-z by abel] using hx⟩
  · intro a ha
    obtain ⟨hy,hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [show x-(y-a)=a+(x-y) by abel] using hx,
      by simpa using hy⟩
  · intro z _; simp
  · intro a _; simp

omit [AddCommGroup G] in
private theorem sampled_card (T : Finset G) (p : ℕ) :
    (univ.filter (fun s : Fin p → G => ∀ i, s i∈T)).card=T.card^p := by
  convert Fintype.card_piFinset_const T p using 2
  ext s
  simp [Fintype.mem_piFinset]

theorem sum_card_sift (A C : Finset G) (p : ℕ) :
    (∑ s : Fin p → G, ((sift A C s).card:ℝ)) = C.card*(A.card:ℝ)^p := by
  classical
  calc
    _ = ∑ s : Fin p → G, ∑ x∈C, if ∀ i, x-s i∈A then (1:ℝ) else 0 := by simp [sift]
    _ = ∑ x∈C, ∑ s : Fin p → G, if ∀ i, x-s i∈A then (1:ℝ) else 0 := sum_comm
    _ = ∑ _x∈C, (A.card:ℝ)^p := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      norm_cast
      have e := sampled_card (univ.filter (fun z : G => x-z∈A)) p
      simpa [single_card] using e
    _ = _ := by simp

/-- Counts weighted sifted pairs by choosing their common shifts first or last. -/
theorem weighted_identity (A C D : Finset G) (p : ℕ) (f : G → ℝ) :
    (∑ s : Fin p → G, pairs (sift A C s) (sift A D s) f) =
      pairs C D (fun d => (diffCount A d:ℝ)^p*f d) := by
  classical
  let pass (w : G×G) (s : Fin p → G) := ∀ i, w.1-s i∈A ∧ w.2-s i∈A
  have product (s : Fin p → G) : sift A C s ×ˢ sift A D s =
      (C ×ˢ D).filter (fun w => pass w s) := by
    ext w
    simp [pass,forall_and]
    tauto
  simp only [pairs,product,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have h := sampled_card (univ.filter (fun z : G => w.1-z∈A ∧ w.2-z∈A)) p
  simp [intersection_card] at h
  simp only [pass,h,Nat.cast_pow]

omit [Fintype G] [DecidableEq G] in
@[simp] theorem pairs_one (C D : Finset G) : pairs C D (fun _ => 1)=(C.card:ℝ)*D.card := by
  simp [pairs]

/-- The law of a tuple of shifts, biased by its number of surviving pairs. -/
def sampleWeight {p : ℕ} (A C D : Finset G) (s : Fin p → G) : ℝ :=
  ((sift A C s).card:ℝ)*(sift A D s).card /
    pairs C D (fun d => (diffCount A d:ℝ)^p)

omit [Fintype G] in
theorem sampleWeight_nonneg {p : ℕ} (A C D : Finset G) (s : Fin p → G) :
    0 ≤ sampleWeight A C D s := by
  unfold sampleWeight pairs
  positivity

theorem sum_sampleWeight (A C D : Finset G) (p : ℕ)
    (h : 0 < pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    ∑ s : Fin p → G, sampleWeight A C D s = 1 := by
  have mass := weighted_identity A C D p (fun _ => 1)
  simp only [pairs_one,mul_one] at mass
  simp only [sampleWeight,←sum_div,mass,div_self h.ne']

/-- The biased law integrates a pair average exactly. Zero-size intersections
receive zero probability and contribute zero to the identity. -/
theorem weighted_average (A C D : Finset G) (p : ℕ) (f : G → ℝ) :
    (∑ s : Fin p → G, sampleWeight A C D s *
      (pairs (sift A C s) (sift A D s) f /
        (((sift A C s).card:ℝ)*(sift A D s).card))) =
    pairs C D (fun d => (diffCount A d:ℝ)^p*f d) /
      pairs C D (fun d => (diffCount A d:ℝ)^p) := by
  rw [←weighted_identity A C D p f,sum_div]
  apply sum_congr rfl
  intro s _
  unfold sampleWeight
  by_cases hC : sift A C s = ∅
  · simp [hC,pairs]
  by_cases hD : sift A D s = ∅
  · simp [hD,pairs]
  have hc : ((sift A C s).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC)).ne'
  have hd : ((sift A D s).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)).ne'
  rw [div_mul_div_comm]
  rw [mul_comm ((sift A C s).card:ℝ) _,mul_comm _ (pairs (sift A C s) (sift A D s) f)]
  exact mul_div_mul_right _ _ (mul_ne_zero hd hc)

private theorem select {T : Type*} [Fintype T] (X Y B : T → ℝ)
    {Z l u q : ℝ} (hZ : 0<Z) (hq : 0<q) (hl : 0≤l) (hu : 0≤u)
    (hX : ∀ s, 0≤X s) (hY : ∀ s, 0≤Y s) (hB : ∀ s, 0≤B s)
    (mass : ∑ s, X s*Y s=Z) (left : l*(∑ s, Y s) ≤ Z/4)
    (right : u*(∑ s, X s) ≤ Z/4) (bad : ∑ s, B s ≤ q*Z) :
    ∃ s, l≤X s ∧ u≤Y s ∧ B s≤4*q*(X s*Y s) := by
  have hb : (∑ s, B s)/(4*q)≤Z/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ex : ∃ s, l*Y s + u*X s + B s/(4*q) < X s*Y s := by
    by_contra! h
    have tot := sum_le_sum (s:=univ) (fun s _ => h s)
    rw [mass, sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_div] at tot
    linarith
  obtain ⟨s,h⟩ := ex
  have hy := mul_nonneg hl (hY s)
  have hx := mul_nonneg hu (hX s)
  have hb' : 0≤B s/(4*q) := div_nonneg (hB s) (by positivity)
  refine ⟨s,(lt_of_mul_lt_mul_right (by linarith : l*Y s < X s*Y s) (hY s)).le,?_,?_⟩
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (hX s)
    linarith
  · have := (div_lt_iff₀ (by positivity : 0<4*q)).mp (by linarith : B s/(4*q)<X s*Y s)
    linarith

/-- A tuple of common shifts preserves both marginal sizes and bounds
any nonnegative penalty under the resulting pair distribution. -/
theorem sift_penalty (A C D : Finset G) (p : ℕ)
    (hA : A.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    {t q : ℝ} (ht : 0<t) (hq : 0<q) (f : G → ℝ) (hn : ∀ d, 0≤f d)
    (moment : (C.card:ℝ)*D.card*t^p ≤ pairs C D (fun d => (diffCount A d:ℝ)^p))
    (cost : pairs C D (fun d => (diffCount A d:ℝ)^p*f d) ≤
      q*pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    ∃ s : Fin p → G,
      (C.card:ℝ)*(t/A.card)^p/4 ≤ (sift A C s).card ∧
      (D.card:ℝ)*(t/A.card)^p/4 ≤ (sift A D s).card ∧
      pairs (sift A C s) (sift A D s) f ≤
        4*q * ((sift A C s).card:ℝ)*(sift A D s).card := by
  let Z := pairs C D (fun d => (diffCount A d:ℝ)^p)
  have ha : (0:ℝ)<A.card := by exact_mod_cast hA.card_pos
  have hc : (0:ℝ)<C.card := by exact_mod_cast hC.card_pos
  have hd : (0:ℝ)<D.card := by exact_mod_cast hD.card_pos
  have ze : 0<Z := lt_of_lt_of_le (by positivity) moment
  have mass := weighted_identity A C D p (fun _ => 1)
  simp only [pairs_one,mul_one] at mass
  have loss := (weighted_identity A C D p f).le.trans cost
  have first (F H : Finset G) :
      (F.card:ℝ)*(t/A.card)^p/4 * (∑ s : Fin p → G, ((sift A H s).card:ℝ)) =
        (F.card:ℝ)*H.card*t^p/4 := by
    rw [sum_card_sift, div_pow]
    field_simp
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := select
    (fun s : Fin p → G => ((sift A C s).card:ℝ)) (fun s => ((sift A D s).card:ℝ))
    (fun s => pairs (sift A C s) (sift A D s) f)
    (l:=(C.card:ℝ)*(t/A.card)^p/4) (u:=(D.card:ℝ)*(t/A.card)^p/4)
    ze hq (by positivity) (by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun s => sum_nonneg (fun w _ => hn _))
    mass (by rw [first]; linarith) (by rw [first]; linarith) loss
  exact ⟨s,hs₁,hs₂,by simpa only [mul_assoc] using hs₃⟩

/-- Weighted dependent random choice. The mean p-th power of the pair count
is at least t^p. One tuple of shifts produces two dense sets in which the
fraction of ordered pairs below the threshold (1−ε)t is at most 4(1−ε)^p. -/
theorem sift_high_moment (A C D : Finset G) (p : ℕ)
    (hA : A.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    {t ε : ℝ} (ht : 0<t) (hε : ε<1)
    (moment : (C.card:ℝ)*D.card*t^p ≤ pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    ∃ s : Fin p → G,
      (C.card:ℝ)*(t/A.card)^p/4 ≤ (sift A C s).card ∧
      (D.card:ℝ)*(t/A.card)^p/4 ≤ (sift A D s).card ∧
      pairs (sift A C s) (sift A D s)
        (fun d => if (diffCount A d:ℝ) ≤ (1-ε)*t then 1 else 0) ≤
        4*(1-ε)^p * ((sift A C s).card:ℝ)*(sift A D s).card := by
  let f := fun d => if (diffCount A d:ℝ) ≤ (1-ε)*t then (1:ℝ) else 0
  apply sift_penalty A C D p hA hC hD ht (pow_pos (sub_pos.mpr hε) _) f
    (fun _ => by dsimp [f]; split <;> norm_num) moment
  calc
      _ ≤ ∑ _w ∈ C ×ˢ D, ((1-ε)*t)^p := by
        apply sum_le_sum
        intro w _
        dsimp [f]
        split
        · rw [mul_one]; gcongr
        · rw [mul_zero]; positivity
      _ = (1-ε)^p*((C.card:ℝ)*D.card*t^p) := by simp [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left moment (pow_nonneg (sub_pos.mpr hε).le _)

/-- A single dense sift controls the full inverse moment of the original
difference count. Every surviving pair has a positive original count when
at least one shift is used. -/
theorem sift_inverse (A C D : Finset G) {p : ℕ} (hp : 0<p)
    (hA : A.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    {t : ℝ} (ht : 0<t)
    (moment : (C.card:ℝ)*D.card*t^p ≤ pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    ∃ s : Fin p → G,
      (C.card:ℝ)*(t/A.card)^p/4 ≤ (sift A C s).card ∧
      (D.card:ℝ)*(t/A.card)^p/4 ≤ (sift A D s).card ∧
      pairs (sift A C s) (sift A D s) (fun d => (t/diffCount A d)^p) ≤
        4*((sift A C s).card:ℝ)*(sift A D s).card ∧
      ∀ x∈sift A C s, ∀ y∈sift A D s, 0<diffCount A (x-y) := by
  let f (d : G) := (t/(diffCount A d:ℝ))^p
  have cost : pairs C D (fun d => (diffCount A d:ℝ)^p*f d) ≤
      1*pairs C D (fun d => (diffCount A d:ℝ)^p) := by
    rw [one_mul]
    refine le_trans ?_ moment
    calc
      _ ≤ ∑ _w ∈ C ×ˢ D, t^p := by
        apply sum_le_sum
        intro w _
        dsimp [f]
        rw [←mul_pow]
        by_cases h : diffCount A (w.1-w.2)=0
        · simp [h,hp.ne',ht.le]
        · have hn : (diffCount A (w.1-w.2):ℝ)≠0 := by exact_mod_cast h
          rw [mul_comm,div_mul_cancel₀ t hn]
      _ = _ := by simp [mul_assoc]
  obtain ⟨s,hs,hz,hi⟩ := sift_penalty A C D p hA hC hD ht zero_lt_one f
    (fun _ => by dsimp [f]; positivity) moment cost
  refine ⟨s,hs,hz,by simpa only [mul_one] using hi,?_⟩
  intro x hx y hy
  let i : Fin p := ⟨0,hp⟩
  exact card_pos.mpr ⟨y-s i,mem_filter.mpr ⟨(mem_sift.mp hy).2 i,
    by simpa only [show y-s i+(x-y)=x-s i by abel] using (mem_sift.mp hx).2 i⟩⟩

omit [Fintype G] in
/-- Raising the exponent preserves a lower bound for the power mean. -/
theorem moment_mono (A C D : Finset G) {p q : ℕ} (hp : 0<p) (hpq : p≤q)
    (hC : C.Nonempty) (hD : D.Nonempty) {t : ℝ} (ht : 0≤t)
    (moment : (C.card:ℝ)*D.card*t^p ≤ pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    (C.card:ℝ)*D.card*t^q ≤ pairs C D (fun d => (diffCount A d:ℝ)^q) := by
  let m : ℝ := (C.card:ℝ)*D.card
  have hm : 0 < m := mul_pos (by exact_mod_cast hC.card_pos) (by exact_mod_cast hD.card_pos)
  have sumw : ∑ _w ∈ C ×ˢ D, m⁻¹ = 1 := by
    simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    exact mul_inv_cancel₀ hm.ne'
  let e : ℝ := (q:ℝ)/p
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have he : 1≤e := (one_le_div hp').mpr (by exact_mod_cast hpq)
  have power (x : ℝ) (hx : 0≤x) : (x^p)^e=x^q := by
    rw [←Real.rpow_natCast_mul hx]
    have eq : (p:ℝ)*e=q := by dsimp [e]; field_simp
    rw [eq,Real.rpow_natCast]
  have j := Real.rpow_arith_mean_le_arith_mean_rpow (C ×ˢ D) (fun _ => m⁻¹)
    (fun w => (diffCount A (w.1-w.2):ℝ)^p) (fun _ _ => by positivity) sumw
    (fun _ _ => by positivity) he
  simp only [←mul_sum, power _ (Nat.cast_nonneg _)] at j
  have hl : t^p ≤ m⁻¹*pairs C D (fun d => (diffCount A d:ℝ)^p) := by
    rw [←div_eq_inv_mul,le_div_iff₀ hm]
    linarith
  have upper := (Real.rpow_le_rpow (pow_nonneg ht p) hl (by linarith : 0≤e)).trans j
  rw [power t ht,←div_eq_inv_mul,le_div_iff₀ hm] at upper
  change m*t^q ≤ _
  rwa [mul_comm m]

/-- Explicit power needed to make four times the geometric tail at most δ. -/
def extraShifts (ε δ : ℝ) : ℕ := ⌈Real.log (4/δ)/ε⌉₊

theorem geometric_tail {ε δ : ℝ} (he : 0<ε) (he1 : ε≤1) (hd : 0<δ) :
    4*(1-ε)^extraShifts ε δ ≤ δ := by
  have b : 1-ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h := Nat.le_ceil (Real.log (4/δ)/ε)
  have e : -(ε * (extraShifts ε δ:ℝ)) ≤ -Real.log (4/δ) := by
    apply neg_le_neg
    have := (div_le_iff₀ he).mp h
    simpa only [extraShifts,mul_comm ε] using this
  calc
    4*(1-ε)^extraShifts ε δ ≤ 4*(Real.exp (-ε))^extraShifts ε δ := by gcongr
    _ = 4*Real.exp (-(ε*(extraShifts ε δ:ℝ))) := by rw [←Real.exp_nat_mul]; congr 2; ring
    _ ≤ 4*Real.exp (-Real.log (4/δ)) := by gcongr
    _ = δ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp

/-- Sifting with prescribed exceptional fraction δ. The exponent q of the
two retained densities is exactly max(p,ceil(log(4/δ)/ε)). -/
theorem sift_with_error (A C D : Finset G) {p : ℕ} (hp : 0<p)
    (hA : A.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    {t ε δ : ℝ} (ht : 0<t) (he : 0<ε) (he1 : ε<1) (hd : 0<δ)
    (moment : (C.card:ℝ)*D.card*t^p ≤ pairs C D (fun d => (diffCount A d:ℝ)^p)) :
    let q := max p (extraShifts ε δ)
    ∃ s : Fin q → G,
      (C.card:ℝ)*(t/A.card)^q/4 ≤ (sift A C s).card ∧
      (D.card:ℝ)*(t/A.card)^q/4 ≤ (sift A D s).card ∧
      pairs (sift A C s) (sift A D s)
        (fun d => if (diffCount A d:ℝ) ≤ (1-ε)*t then 1 else 0) ≤
        δ * ((sift A C s).card:ℝ)*(sift A D s).card := by
  let q := max p (extraShifts ε δ)
  have big : extraShifts ε δ≤q := le_max_right _ _
  have improved := moment_mono A C D hp (le_max_left p (extraShifts ε δ)) hC hD ht.le moment
  obtain ⟨s,hs₁,hs₂,bad⟩ := sift_high_moment A C D q hA hC hD ht he1 improved
  have tail : 4*(1-ε)^q≤δ := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr he1.le)
      (by linarith : 1-ε≤1) big) (by norm_num)) (geometric_tail he he1.le hd)
  exact ⟨s,hs₁,hs₂,bad.trans (by gcongr)⟩

end Erdos142Sifting
