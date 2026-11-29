import Erdos142MaskedPacking
import Erdos142Synchronizer
import Erdos142TorusTranslate

/-! A tag-free Chinese remainder packing from synchronized circle masks.
Translating each residue grid independently realizes the full Lebesgue density. -/

noncomputable section
namespace Erdos142SyncPacking
open MeasureTheory Set Finset Erdos142CoprimeBoxes Erdos142Synchronizer
  Erdos142FlexibleRadix Erdos142General

/-- Reading at one translated residue coordinate. -/
def point (p : ℕ) (β : ℝ) (y : ℕ) : ℝ := Int.fract (β+(y%p:ℕ)/(p:ℝ))

theorem point_real (p : ℕ) (hp : 0 < p) (β : ℝ) (y : ℕ) :
    point p β y = Int.fract (β+(y:ℝ)/p) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-((y/p:ℕ):ℤ),?_⟩
  have he : (y%p:ℕ)+(p:ℝ)*(y/p:ℕ)=y := by exact_mod_cast Nat.mod_add_div y p
  simp only [Int.cast_neg,Int.cast_natCast]
  field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne']
  linarith

def gridAlphabet (p : ℕ) (T : Set ℝ) (β : ℝ) : Finset (Fin p) := by
  classical exact univ.filter fun z => point p β z.val ∈ T

def alphabet (p M : ℕ) (g h β : ℝ) := gridAlphabet p (mask M g h) β

def Rectifies (T : Set ℝ) (M k : ℕ) : Prop :=
  ∀ x d : ℝ, (∀ j<k, Int.fract (x+(j:ℝ)*d) ∈ T) →
    ∃ z : ℤ, ∀ j<k, Int.fract ((M:ℝ)*Int.fract (x+(j:ℝ)*d)) =
      Int.fract ((M:ℝ)*x) + (j:ℝ)*((M:ℝ)*d-z)

theorem mask_rectifies {Q M k : ℕ} (hQ : 0<Q) (hk : Q<k)
    (hM : ∀ q, 0<q → q≤Q → q∣M) (g h : ℝ) (hg : 1/((Q:ℝ)+1) ≤ g)
    (hh : (1-g)*(M:ℝ)/((k:ℝ)-1) ≤ h) : Rectifies (mask M g h) M k := by
  intro x d hits
  obtain ⟨z,_,hz⟩ := synchronized_sharp Q M k hQ hk hM x d g h hg hh hits
  exact ⟨z,hz⟩

/-- A single translated grid meets a measurable folded mask in its mean or more. -/
theorem grid_alphabet_lower (p : ℕ) (T : Set ℝ) (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1) :
    ∃ β : ℝ, volume.real T*(p:ℝ) ≤ (gridAlphabet p T β).card := by
  classical
  let V := T ×ˢ Ico (0:ℝ) 1
  let t (i : Fin p) : Erdos142Torus.Point := ((i.val%p:ℕ)/(p:ℝ),0)
  have hrect : V ⊆ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
    rintro z ⟨hz,hy⟩
    exact ⟨hu hz,hy⟩
  obtain ⟨b,hb⟩ := Erdos142Torus.exists_offset univ t (T:=V)
    (hm.prod measurableSet_Ico) hrect
  have harea : volume.real V=volume.real (T) := by
    simp [V,measureReal_def,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,Real.volume_Ico]
  have hset : Erdos142Torus.hitIndices univ t V b ⊆ gridAlphabet p T b.1 := by
    intro i hi
    simp only [Erdos142Torus.hitIndices,mem_filter] at hi
    obtain ⟨_,hz⟩ := hi
    exact mem_filter.mpr ⟨mem_univ _,hz.1⟩
  refine ⟨b.1,?_⟩
  rw [harea] at hb
  simpa only [Finset.card_univ,Fintype.card_fin] using hb.trans (Nat.cast_le.mpr (card_le_card hset))

theorem alphabet_lower (p M : ℕ) (g h : ℝ) (hg : 0 ≤ g) :
    ∃ β : ℝ, volume.real (mask M g h)*(p:ℝ) ≤ (alphabet p M g h β).card := by
  apply grid_alphabet_lower _ _ (measurableSet_mask M g h)
  rintro x ⟨hx,_⟩
  exact ⟨hx.1,by linarith [hx.2]⟩

/-- Integer energy digit even when the translated grid has a noninteger origin. -/
def digit (p M : ℕ) (β : ℝ) (y : ℕ) : ℕ :=
  ⌊(p:ℝ)*Int.fract ((M:ℝ)*point p β y)⌋₊

theorem digit_lt (p M : ℕ) (hp : 0 < p) (β : ℝ) (y : ℕ) : digit p M β y < p := by
  apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
  exact mul_lt_of_lt_one_right (by exact_mod_cast hp) (Int.fract_lt_one _)

/-- Row differences are integers. The integer slope also identifies the CRT step. -/
theorem digit_row_rectified {M k p : ℕ} {T : Set ℝ} (rect : Rectifies T M k) (hp : 0<p)
    (β : ℝ) (a d : ℕ) (hits : ∀ j<k, point p β (a+j*d) ∈ T) :
    ∃ z : ℤ, ∀ j<k, (digit p M β (a+j*d) : ℤ) =
      (digit p M β a : ℤ) + (j:ℤ)*((M:ℤ)*d-(p:ℤ)*z) := by
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have point_step (j : ℕ) : point p β (a+j*d) =
      Int.fract ((β+(a:ℝ)/p)+(j:ℝ)*((d:ℝ)/p)) := by
    rw [point_real p hp]; congr 1; push_cast; ring
  have p0 : point p β a = Int.fract (β+(a:ℝ)/p) := point_real p hp β a
  obtain ⟨z,hr⟩ := rect (β+(a:ℝ)/p) ((d:ℝ)/p)
    (fun j hj => point_step j ▸ hits j hj)
  refine ⟨z,?_⟩
  intro j hj
  let v : ℤ := (j:ℤ)*((M:ℤ)*d-(p:ℤ)*z)
  have lin : (p:ℝ)*Int.fract ((M:ℝ)*point p β (a+j*d)) =
      (p:ℝ)*Int.fract ((M:ℝ)*point p β a) + (v:ℝ) := by
    rw [point_step,hr j hj,p0,fract_fold]
    dsimp [v]; push_cast; field_simp
  change (⌊(p:ℝ)*Int.fract ((M:ℝ)*point p β (a+j*d))⌋₊:ℤ) =
    (⌊(p:ℝ)*Int.fract ((M:ℝ)*point p β a)⌋₊:ℤ)+v
  rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),
    Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),lin,Int.floor_add_intCast]


theorem digit_row (Q M k p : ℕ) (hQ : 0<Q) (hk : Q<k) (hp : 0<p)
    (hM : ∀ q, 0<q → q≤Q → q∣M) (β g h : ℝ) (hg : 1/((Q:ℝ)+1) ≤ g)
    (hh : (1-g)*(M:ℝ)/((k:ℝ)-1) ≤ h) (a d : ℕ)
    (hits : ∀ j<k, point p β (a+j*d) ∈ mask M g h) :
    ∃ z : ℤ, ∀ j<k, (digit p M β (a+j*d) : ℤ) =
      (digit p M β a : ℤ) + (j:ℤ)*((M:ℤ)*d-(p:ℤ)*z) := by
  exact digit_row_rectified (mask_rectifies hQ hk hM g h hg hh) hp β a d hits

/-- A residue digit with a bounded range and an integral affine slope gives a tag-free CRT layer. -/
theorem finite_moduli_of_digit {M H k n b N : ℕ} (hk3 : 3≤k) (T : Set ℝ)
    (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1) (val : ℕ → ℝ → ℕ → ℕ)
    (periodic : ∀ p β y, val p β (y%p)=val p β y)
    (bounded : ∀ p, 0<p → ∀ β y, point p β y∈T → val p β y≤p*H)
    (rows : ∀ p, 0<p → ∀ β a d, (∀ j<k, point p β (a+j*d)∈T) →
      ∃ z : ℤ, ∀ j<k, (val p β (a+j*d):ℤ)=(val p β a:ℤ)+(j:ℤ)*((M:ℤ)*d-(p:ℤ)*z))
    (C : ℝ) (hC : 0≤C) (hvol : 1 ≤ C*volume.real T)
    (hfit : N≤b^n) (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) (hfreq : ∀ i, (p i).Coprime M)
    (S : Finset ℕ) (hsub : S⊆range (4*H^2*n*b^2+1)) (hS : Admits k 2 0 S) :
    (N:ℝ)*S.card ≤ 2*(4*H^2*n*b^2+1:ℕ)*C^n*r k N := by
  classical
  let P := ∏ i,p i
  have hP : 0<P := prod_pos (fun i _ => hp i)
  have hNP : N≤P := by
    apply hfit.trans
    simpa [P] using Finset.prod_le_prod (s:=univ) (f:=fun _ : Fin n => b) (g:=p)
      (fun i _ => (bounds i).1)
  choose β hβ using fun i => grid_alphabet_lower (p i) T hm hu
  let X := Fintype.piFinset (fun i => gridAlphabet (p i) T (β i))
  let K := 4*H^2*n*b^2+1
  let energy (w : (i:Fin n) → Fin (p i)) := ∑ i, (val (p i) (β i) (w i).val)^2
  have enlim (w) (hw : w∈X) : energy w < K := by
    have hd (i) : val (p i) (β i) (w i).val ≤ (2*b)*H :=
      (bounded _ (hp i) _ _ (mem_filter.mp ((Fintype.mem_piFinset.mp hw) i)).2).trans
        (Nat.mul_le_mul_right _ (bounds i).2)
    calc
      _ ≤ ∑ _ : Fin n, ((2*b)*H)^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (hd i) 2
      _ = 4*H^2*n*b^2 := by simp; ring
      _ < K := Nat.lt_succ_self _
  obtain ⟨_,t,Y,hY,hy,hcount⟩ := Erdos142MaskedPacking.select_levels X S K 0
    (by dsimp [K]; omega) hsub (fun _ => 0) energy (by simp) enlim
  obtain ⟨shift,_,A,ha,hwords,hnum⟩ := exists_common_shift p hp hcop Y N
  have free : APFree k A := by
    intro a d hprog
    let a' := a+shift
    have word (j) (hj : j<k) : natResidues p hp (a'+j*d)∈Y := by
      simpa only [a',Nat.add_right_comm] using hwords _ (hprog j hj)
    let x (j : ℕ) (i : Fin n) := val (p i) (β i) (a'+j*d)
    have levels (j) (hj : j<k) : ∃ v∈S, (∑ i,(x j i)^2)+K=t+v := by
      simpa only [energy,x,natResidues,periodic] using (hy _ (word j hj)).2
    let v (j : ℕ) := if hj : j<k then (levels j hj).choose else 0
    have ok (j) (hj : j<k) : v j∈S ∧ (∑ i,(x j i)^2)+K=t+v j := by
      simpa only [v,hj,dite_true] using (levels j hj).choose_spec
    have reading (j) (hj : j<k) (i : Fin n) : point (p i) (β i) (a'+j*d) ∈ T := by
      have hz := (Fintype.mem_piFinset.mp (hY (word j hj))) i
      have hw : point (p i) (β i) ((natResidues p hp (a'+j*d) i).val) ∈ T := (mem_filter.mp hz).2
      simpa only [natResidues,point,Nat.mod_mod] using hw
    choose z hz using fun i => rows (p i) (hp i) (β i) a' d
      (fun j hj => reading j hj i)
    have row (j) (hj : j<k) (i : Fin n) : (x j i:ℤ)=(x 0 i:ℤ)+(j:ℤ)*((M:ℤ)*d-(p i:ℤ)*z i) := by
      simpa only [x,zero_mul,add_zero] using hz i j hj
    have eqx := Erdos142RectifiedOrbit.abstract_rigidity hk3 x v hS (fun j hj => (ok j hj).1)
      (fun j hj i => by
        have eq : (x j i:ℤ)+x (j+2) i=x (j+1) i+x (j+1) i := by
          rw [row j (by omega),row (j+2) hj,row (j+1) (by omega)]
          push_cast; ring
        exact_mod_cast eq) t K (fun j hj => (ok j hj).2)
    have low : d<P := by
      have hh := mem_range.mp (ha (hprog 1 (by omega)))
      simp only [one_mul] at hh
      omega
    apply zero_of_dvd_of_lt p hp hcop low
    intro i
    have eq := row 2 (by omega) i
    rw [eqx] at eq
    have hz' : (M:ℤ)*d=(p i:ℤ)*z i := by omega
    apply (hfreq i).dvd_mul_left.mp
    apply Int.natCast_dvd_natCast.mp
    exact ⟨z i,by simpa only [Nat.cast_mul] using hz'⟩
  have hcard : (P:ℝ) ≤ C^n*X.card := by
    have each (i) : (p i:ℝ) ≤ C*(gridAlphabet (p i) T (β i)).card := calc
      _ ≤ (C*volume.real (T))*(p i:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hvol
      _ = C*(volume.real (T)*(p i:ℝ)) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (hβ i) hC
    simpa [P,X,prod_mul_distrib] using
      prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (p i)) (fun i _ => each i)
  have hA : (A.card:ℝ) ≤ r k N := by exact_mod_cast le_r ha free
  have size : (N:ℝ)*Y.card ≤ P*A.card := by exact_mod_cast hnum
  have countNat : X.card*S.card≤(2*K)*Y.card := by simpa using hcount
  have count : (X.card:ℝ)*S.card≤(2*K:ℕ)*Y.card := by exact_mod_cast countNat
  have final : (P:ℝ)*((N:ℝ)*S.card) ≤ (P:ℝ)*(2*(K:ℝ)*C^n*(r k N)) := calc
    _ ≤ (C^n*X.card)*(N*S.card) := by gcongr
    _ = C^n*N*(X.card*S.card) := by ring
    _ ≤ C^n*N*((2*K:ℕ)*Y.card) := by gcongr
    _ = (2*K*C^n)*(N*Y.card) := by push_cast; ring
    _ ≤ (2*K*C^n)*(P*A.card) := by gcongr
    _ ≤ (2*K*C^n)*(P*(r k N:ℝ)) := by gcongr
    _ = _ := by ring
  exact le_of_mul_le_mul_left final (by exact_mod_cast hP : 0<(P:ℝ))

/-- Finite tag-free packing using any synchronized mask and any compatible CRT box. -/
theorem rectified_finite_moduli {M k n b N : ℕ} (hk3 : 3≤k) (T : Set ℝ)
    (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1) (rect : Rectifies T M k)
    (C : ℝ) (hC : 0≤C) (hvol : 1 ≤ C*volume.real T)
    (hfit : N≤b^n) (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) (hfreq : ∀ i, (p i).Coprime M)
    (S : Finset ℕ) (hsub : S⊆range (4*n*b^2+1)) (hS : Admits k 2 0 S) :
    (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*C^n*r k N := by
  simpa using finite_moduli_of_digit (M:=M) (H:=1) hk3 T hm hu
    (fun p => digit p M)
    (fun p β y => by simp only [digit,point,Nat.mod_mod])
    (fun p hp β y _ => by simpa using (digit_lt p M hp β y).le)
    (fun _ hp β a d hits => digit_row_rectified rect hp β a d hits)
    C hC hvol hfit p hp bounds hcop hfreq S (by simpa using hsub) hS

theorem sync_finite_moduli {Q M k n b N : ℕ} (hk3 : 3≤k) (hQ : 0<Q) (hk : Q<k)
    (hM : ∀ q, 0<q → q≤Q → q∣M) (g h C : ℝ) (hg : 1/((Q:ℝ)+1) ≤ g)
    (hh : (1-g)*(M:ℝ)/((k:ℝ)-1) ≤ h) (hC : 0≤C) (hvol : 1 ≤ C*volume.real (mask M g h))
    (hfit : N≤b^n) (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (hcop : Pairwise (fun i j => (p i).Coprime (p j))) (hfreq : ∀ i, (p i).Coprime M)
    (S : Finset ℕ) (hsub : S⊆range (4*n*b^2+1)) (hS : Admits k 2 0 S) :
    (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*C^n*r k N := by
  apply rectified_finite_moduli hk3 _ (measurableSet_mask M g h) _
    (mask_rectifies hQ hk hM g h hg hh) C hC hvol hfit p hp bounds hcop hfreq S hsub hS
  rintro x ⟨hx,_⟩
  exact ⟨hx.1,by linarith [hx.2,show 0 < 1/((Q:ℝ)+1) by positivity]⟩

/-- All large widths admit suitable pairwise coprime moduli for any fixed frequency. -/
theorem eventually_rectified {M k : ℕ} (hk3 : 3≤k) (hM0 : 0<M) (T : Set ℝ)
    (hm : MeasurableSet T) (hu : T ⊆ Ico 0 1) (rect : Rectifies T M k)
    (C : ℝ) (hC : 0≤C) (hvol : 1 ≤ C*volume.real T) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*C^n*r k N := by
  filter_upwards [eventually_prime_moduli M hM0] with b hprime n N hn hfit S hsub hS
  obtain ⟨p,hp,hcop⟩ := hprime n hn
  apply rectified_finite_moduli hk3 T hm hu rect C hC hvol hfit p
    (fun i => Nat.zero_lt_of_lt (hp i).1) (fun i => ⟨(hp i).1.le,(hp i).2.1⟩) hcop _ S hsub hS
  intro i
  obtain ⟨u,he⟩ := (hp i).2.2.2
  rw [he,Nat.add_comm]
  exact (Nat.coprime_add_mul_left_left 1 M u).mpr (Nat.coprime_one_left _)

theorem eventually_sync {Q M k : ℕ} (hk3 : 3≤k) (hQ : 0<Q) (hk : Q<k) (hM0 : 0<M)
    (hM : ∀ q, 0<q → q≤Q → q∣M) (g h C : ℝ) (hg : 1/((Q:ℝ)+1) ≤ g)
    (hh : (1-g)*(M:ℝ)/((k:ℝ)-1) ≤ h) (hC : 0≤C) (hvol : 1 ≤ C*volume.real (mask M g h)) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*C^n*r k N := by
  apply eventually_rectified hk3 hM0 _ (measurableSet_mask M g h) _
    (mask_rectifies hQ hk hM g h hg hh) C hC hvol
  rintro x ⟨hx,_⟩
  exact ⟨hx.1,by linarith [hx.2,show 0 < 1/((Q:ℝ)+1) by positivity]⟩

private theorem small_dvd_two (q : ℕ) (hq : 0<q) (h : q≤2) : q∣2 := by
  interval_cases q <;> decide

theorem eventually_sync_eight {k : ℕ} (hk : 8≤k) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*(7/4:ℝ)^n*r k N := by
  apply eventually_sync (Q:=2) (M:=2) (by omega) (by decide) (by omega) (by decide)
    small_dvd_two (1/3) (4/21) (7/4) (by norm_num) _ (by norm_num)
    (by rw [sharp_mask_eight_density]; norm_num)
  have h : (8:ℝ)≤k := by exact_mod_cast hk
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem eventually_sync_sixteen {k : ℕ} (hk : 16≤k) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (4*n*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*(45/28:ℝ)^n*r k N := by
  apply eventually_sync (Q:=2) (M:=2) (by omega) (by decide) (by omega) (by decide)
    small_dvd_two (1/3) (4/45) (45/28) (by norm_num) _ (by norm_num)
    (by rw [sharp_mask_sixteen_density]; norm_num)
  have h : (16:ℝ)≤k := by exact_mod_cast hk
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

/-- At every sufficiently large progression length the per-coordinate loss may be
chosen below any prescribed constant greater than one. -/
theorem eventually_sync_near_one (C : ℝ) (hC : 1<C) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ᶠ b : ℕ in Filter.atTop,
      ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
        S⊆range (4*n*b^2+1) → Admits k 2 0 S →
        (N:ℝ)*S.card ≤ 2*(4*n*b^2+1:ℕ)*C^n*r k N := by
  have hCp : 0<C := lt_trans zero_lt_one hC
  have he : 0<1-1/C := sub_pos.mpr ((div_lt_iff₀ hCp).mpr (by linarith))
  obtain ⟨Q,hQ,hlarge⟩ := arbitrarily_dense he
  filter_upwards [hlarge,Filter.eventually_ge_atTop 3] with k hk hk3
  let M := frequency Q
  let g : ℝ := 1/((Q:ℝ)+1)
  let h : ℝ := (M:ℝ)/((k:ℝ)-Q)
  have hg : 0≤g := by dsimp [g]; positivity
  have hQreal : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hg1 : g ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hkQ : (Q:ℝ)<k := by exact_mod_cast hk.1
  apply eventually_sync hk3 hQ hk.1 (frequency_pos Q) (fun _ => dvd_frequency)
    g h C le_rfl _ hCp.le _
  · calc
      _ ≤ (1-g)*(M:ℝ)/((k:ℝ)-Q) :=
        div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hg1) (Nat.cast_nonneg _))
          (sub_pos.mpr hkQ) (by linarith)
      _ ≤ h := by
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hkQ.le)
        nlinarith [mul_nonneg hg (Nat.cast_nonneg M : (0:ℝ)≤M)]
  · have hv : 1/C ≤ volume.real (mask M g h) := by simpa [g,h,M] using hk.2
    simpa [hCp.ne'] using mul_le_mul_of_nonneg_left hv hCp.le

end Erdos142SyncPacking
