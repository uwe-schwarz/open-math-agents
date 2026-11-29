import Mathlib
import Mathlib.Data.ZMod.ValMinAbs

/-! Finite Bohr sets, covering bounds, and regular radii on cyclic groups. -/

noncomputable section
namespace Erdos142BohrGeometry

open Finset
variable {P : ℕ} [NeZero P]

/-- The signed least residue normalized to a circle of circumference one. -/
def coord (x : ZMod P) : ℝ := (x.valMinAbs:ℝ)/P

def bohr (Γ : Finset (ZMod P)) (r : ℝ) : Finset (ZMod P) :=
  univ.filter (fun x => ∀ γ∈Γ, |coord (γ*x)|≤r)

@[simp] theorem mem_bohr {Γ : Finset (ZMod P)} {r : ℝ} {x : ZMod P} :
    x∈bohr Γ r ↔ ∀ γ∈Γ, |coord (γ*x)|≤r := by simp [bohr]

theorem bohr_mono (Γ : Finset (ZMod P)) {r s : ℝ} (h : r ≤ s) : bohr Γ r⊆bohr Γ s := by
  intro x hx
  exact mem_bohr.mpr (fun γ hγ => (mem_bohr.mp hx γ hγ).trans h)

@[simp] theorem zero_mem (Γ : Finset (ZMod P)) {r : ℝ} (hr : 0≤r) : 0∈bohr Γ r := by
  simp [coord,hr]

private theorem minimal (x : ZMod P) (z : ℤ) (hz : (z:ZMod P)=x) :
    |(x.valMinAbs:ℝ)|≤|(z:ℝ)| := by
  have h := ZMod.natAbs_min_of_le_div_two P x.valMinAbs z (by simp [hz]) (x.natAbs_valMinAbs_le)
  have h' : |x.valMinAbs|≤|z| := by simpa only [Int.abs_eq_natAbs] using (show (x.valMinAbs.natAbs:ℤ)≤(z.natAbs:ℤ) by exact_mod_cast h)
  exact_mod_cast h'

theorem abs_coord_sub (x y : ZMod P) : |coord (x-y)| ≤ |coord x-coord y| := by
  have h := minimal (x-y) (x.valMinAbs-y.valMinAbs) (by simp)
  simp only [Int.cast_sub] at h
  unfold coord
  rw [←sub_div,abs_div,abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

theorem abs_coord_add (x y : ZMod P) : |coord (x+y)| ≤ |coord x|+|coord y| := by
  have h := minimal (x+y) (x.valMinAbs+y.valMinAbs) (by simp)
  simp only [Int.cast_add] at h
  unfold coord
  simp only [abs_div,←add_div]
  exact div_le_div_of_nonneg_right (h.trans (abs_add_le _ _)) (abs_nonneg _)

theorem add_mem {Γ : Finset (ZMod P)} {r s : ℝ} {x y : ZMod P}
    (hx : x∈bohr Γ r) (hy : y∈bohr Γ s) : x+y∈bohr Γ (r+s) := by
  apply mem_bohr.mpr
  intro γ hγ
  rw [mul_add]
  exact (abs_coord_add _ _).trans (add_le_add (mem_bohr.mp hx _ hγ) (mem_bohr.mp hy _ hγ))

omit [NeZero P] in
@[simp] theorem abs_coord_neg (x : ZMod P) : |coord (-x)|=|coord x| := by
  have h : |(-x).valMinAbs|=|x.valMinAbs| := by
    simp only [Int.abs_eq_natAbs,ZMod.natAbs_valMinAbs_neg]
  unfold coord
  rw [abs_div,abs_div]
  congr 1
  exact_mod_cast h

@[simp] theorem neg_mem {Γ : Finset (ZMod P)} {r : ℝ} {x : ZMod P} :
    -x∈bohr Γ r ↔ x∈bohr Γ r := by simp

theorem sub_mem {Γ : Finset (ZMod P)} {r s : ℝ} {x y : ZMod P}
    (hx : x∈bohr Γ r) (hy : y∈bohr Γ s) : x-y∈bohr Γ (r+s) := by
  rw [sub_eq_add_neg]
  exact add_mem hx (neg_mem.mpr hy)

/-- A small translate can change membership only in the two-sided annulus. -/
theorem translate_boundary (Γ : Finset (ZMod P)) {r s : ℝ} (hs : 0 ≤ s)
    {y : ZMod P} (hy : y∈bohr Γ s) :
    univ.filter (fun x => ¬(x∈bohr Γ r ↔ x+y∈bohr Γ r)) ⊆
      bohr Γ (r+s) \ bohr Γ (r-s) := by
  classical
  intro x hx
  obtain ⟨_,bad⟩ := mem_filter.mp hx
  apply mem_sdiff.mpr
  constructor
  · by_cases hx' : x∈bohr Γ r
    · exact bohr_mono Γ (by linarith) hx'
    · have ent : x+y∈bohr Γ r := by tauto
      simpa using sub_mem ent hy
  · intro thin
    have old := bohr_mono Γ (by linarith : r-s≤r) thin
    have new : x+y∈bohr Γ r := by simpa using add_mem thin hy
    exact bad ⟨fun _ => new,fun _ => old⟩

/-- Any frequency used to define the set varies by at most 2πr across it. -/
theorem character_bound {Γ : Finset (ZMod P)} {r : ℝ} {γ x : ZMod P}
    (hγ : γ∈Γ) (hx : x∈bohr Γ r) : ‖ZMod.stdAddChar (γ*x)-1‖ ≤ 2*Real.pi*r := by
  let z := γ*x
  have eq : ZMod.stdAddChar z = Complex.exp (Complex.I*((2*Real.pi*coord z:ℝ):ℂ)) := by
    calc
      _ = ZMod.stdAddChar ((z.valMinAbs:ℤ):ZMod P) := by simp
      _ = _ := by rw [ZMod.stdAddChar_coe]; unfold coord; push_cast; congr 1; ring
  change ‖ZMod.stdAddChar z-1‖ ≤ _
  rw [eq]
  have e := @Real.norm_exp_I_mul_ofReal_sub_one_le (2*Real.pi*coord z)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,Nat.abs_ofNat] at e
  exact e.trans (mul_le_mul_of_nonneg_left (mem_bohr.mp hx _ hγ) (by positivity))

theorem abs_coord_le_one (x : ZMod P) : |coord x|≤1 := by
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have h : x.valMinAbs.natAbs ≤ P := x.natAbs_valMinAbs_le.trans (Nat.div_le_self _ _)
  have hz : |x.valMinAbs|≤(P:ℤ) := by simpa only [Int.abs_eq_natAbs] using (show (x.valMinAbs.natAbs:ℤ)≤P by exact_mod_cast h)
  rw [coord,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact_mod_cast hz

theorem bohr_one (Γ : Finset (ZMod P)) : bohr Γ 1=univ := by
  ext
  simp [abs_coord_le_one]

/-- Split each centered coordinate in [-R,R] into bins of width r. Within
a common cell all differences belong to the smaller Bohr set. -/
theorem card_cover (Γ : Finset (ZMod P)) {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (n : ℕ) (hn : 2*R < (n:ℝ)*r) :
    (bohr Γ R).card ≤ n^Γ.card*(bohr Γ r).card := by
  classical
  have hnpos : 0<n := by
    by_contra! bad
    have : n=0 := by omega
    rw [this] at hn
    norm_num at hn
    linarith
  let u (x γ : ZMod P) := (coord (γ*x)+R)/r
  let label (x : ZMod P) (γ : Γ) : Fin n := ⟨⌊u x γ⌋₊ % n,Nat.mod_lt _ hnpos⟩
  have bounds {x : ZMod P} (hx : x∈bohr Γ R) (γ : Γ) : 0≤u x γ ∧ u x γ<n := by
    obtain ⟨hl,hh⟩ := abs_le.mp (mem_bohr.mp hx γ.val γ.property)
    exact ⟨div_nonneg (by linarith) hr.le,(div_lt_iff₀ hr).mpr (by linarith)⟩
  have diff {x y : ZMod P} (hx : x∈bohr Γ R) (hy : y∈bohr Γ R)
      (eq : label x=label y) : x-y∈bohr Γ r := by
    apply mem_bohr.mpr
    intro γ hγ
    let z : Γ := ⟨γ,hγ⟩
    have he := congrArg Fin.val (congrFun eq z)
    have bx := bounds hx z
    have by' := bounds hy z
    change ⌊u x z⌋₊%n = ⌊u y z⌋₊%n at he
    rw [Nat.mod_eq_of_lt ((Nat.floor_lt bx.1).mpr bx.2),
      Nat.mod_eq_of_lt ((Nat.floor_lt by'.1).mpr by'.2)] at he
    have a := Nat.floor_le bx.1
    have b := Nat.floor_le by'.1
    have c := Nat.lt_floor_add_one (u x z)
    have d := Nat.lt_floor_add_one (u y z)
    rw [he] at a c
    have h₁ : u x z < u y z+1 := by linarith
    have h₂ : u y z < u x z+1 := by linarith
    have trans (x : ZMod P) : u x z*r=coord (γ*x)+R := div_mul_cancel₀ _ hr.ne'
    have l := mul_lt_mul_of_pos_right h₁ hr
    have h := mul_lt_mul_of_pos_right h₂ hr
    rw [add_mul,trans,trans,one_mul] at l h
    rw [mul_sub]
    exact (abs_coord_sub _ _).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  let W := bohr Γ R
  let F (i : Γ→Fin n) := W.filter (fun x => label x=i)
  have part (i) : (F i).card ≤ (bohr Γ r).card := by
    by_cases he : (F i).Nonempty
    · obtain ⟨y,hy⟩ := he
      obtain ⟨hy,ly⟩ := mem_filter.mp hy
      apply card_le_card_of_injOn (fun x => x-y)
      · intro x hx
        obtain ⟨hx,lx⟩ := mem_filter.mp hx
        exact diff hx hy (lx.trans ly.symm)
      · intro x _ z _ e
        exact sub_left_injective e
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  calc
    W.card = ∑ i : Γ→Fin n, (F i).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _i : Γ→Fin n, (bohr Γ r).card := sum_le_sum (fun i _ => part i)
    _ = n^Γ.card*(bohr Γ r).card := by simp

theorem card_double (Γ : Finset (ZMod P)) {r : ℝ} (hr : 0<r) :
    (bohr Γ r).card ≤ 5^Γ.card*(bohr Γ (r/2)).card :=
  card_cover Γ (by linarith) hr.le 5 (by norm_num; linarith)

theorem card_lower (Γ : Finset (ZMod P)) {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    (r/4)^Γ.card*P ≤ ((bohr Γ r).card:ℝ) := by
  let n := ⌈2/r⌉₊+1
  have hn₁ := Nat.le_ceil (2/r)
  have hn₂ := Nat.ceil_lt_add_one (show 0≤2/r by positivity)
  have step : 2 < (n:ℝ)*r := by
    dsimp [n]; push_cast
    have := (div_le_iff₀ hr).mp hn₁
    linarith
  have hn : (r/4)*(n:ℝ)≤1 := by
    dsimp [n]; push_cast
    have := mul_lt_mul_of_pos_right hn₂ hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at this
    linarith
  have h := card_cover Γ hr (by norm_num : (0:ℝ)≤1) n (by simpa using step)
  rw [bohr_one,card_univ,ZMod.card] at h
  have h' : (P:ℝ) ≤ (n:ℝ)^Γ.card*(bohr Γ r).card := by exact_mod_cast h
  calc
    _ ≤ (r/4)^Γ.card * ((n:ℝ)^Γ.card * (bohr Γ r).card) := by gcongr
    _ = ((r/4)*(n:ℝ))^Γ.card * (bohr Γ r).card := by rw [mul_pow]; ring
    _ ≤ 1^Γ.card * (bohr Γ r).card := by gcongr
    _ = _ := by simp


/-- A subdivision of a doubling interval contains a pair of adjacent radii
over which the cardinality grows by at most a factor of 1+η. -/
private theorem slow_step {a : ℕ → ℝ} {M : ℕ} {η K : ℝ} (hη : 0<η)
    (h₀ : 0<a 0) (hM : a M ≤ K*a 0) (hK : K<(1+η)^M) :
    ∃ i<M, a (i+1) ≤ (1+η)*a i := by
  by_contra! fast
  have lower (i : ℕ) (hi : i≤M) : (1+η)^i*a 0 ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      calc
        _ = (1+η)*((1+η)^i*a 0) := by ring
        _ ≤ (1+η)*a i := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ ≤ _ := (fast i (by omega)).le
  exact (not_lt_of_ge ((lower M le_rfl).trans hM)) (mul_lt_mul_of_pos_right hK h₀)

/-- At a radius between half the input scale and the input scale, the entire
two-sided annulus of relative width η/(32(d+1)) has relative mass at most η. -/
theorem exists_regular (Γ : Finset (ZMod P)) {ρ η : ℝ} (hρ : 0<ρ)
    (hη : 0<η) (hη1 : η≤1) :
    ∃ r : ℝ, ρ/2≤r ∧ r≤ρ ∧
      let e := η/(32*((Γ.card:ℝ)+1))
      (((bohr Γ ((1+e)*r) \ bohr Γ ((1-e)*r)).card:ℕ):ℝ) ≤ η*(bohr Γ r).card := by
  let d := Γ.card
  let T := ⌈1/η⌉₊
  let M := T*(3*(d+1))
  have hT₁ : 1≤(T:ℝ)*η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hT₂ : (T:ℝ)*η≤2 := by
    have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0≤1/η by positivity)) hη
    rw [add_mul,div_mul_cancel₀ _ hη.ne',one_mul] at e
    dsimp [T]; linarith
  have hT : 0<T := by
    by_contra! e
    have h : T=0 := by omega
    rw [h] at hT₁
    norm_num at hT₁
  have hM : 0<M := by dsimp [M]; positivity
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hsmall : (M:ℝ)*η ≤ 6*((d:ℝ)+1) := by
    have := mul_le_mul_of_nonneg_right hT₂ (show 0≤3*((d:ℝ)+1) by positivity)
    dsimp [M]; push_cast; nlinarith only [this]
  have powT : (2:ℝ)≤(1+η)^T := by
    have h := one_add_mul_le_pow (by linarith : -2≤η) T
    linarith
  have grow : (5:ℝ)^d < (1+η)^M := by
    have five : (5:ℝ)^d ≤ (8:ℝ)^d := by gcongr; norm_num
    calc
      (5:ℝ)^d ≤ 8^d := five
      _ < 8^(d+1) := by rw [pow_succ]; nlinarith [show (0:ℝ)<8^d by positivity]
      _ = 2^(3*(d+1)) := by rw [pow_mul]; norm_num
      _ ≤ ((1+η)^T)^(3*(d+1)) := by gcongr
      _ = _ := (pow_mul _ _ _).symm
  let h := ρ/(2*(M:ℝ))
  have hh : 0<h := by dsimp [h]; positivity
  have mh : (M:ℝ)*h=ρ/2 := by dsimp [h]; field_simp
  let R (i : ℕ) : ℝ := ρ/2+i*h
  have R₀ : R 0=ρ/2 := by simp [R]
  have RM : R M=ρ := by dsimp [R]; rw [mh]; ring
  let a (i : ℕ) := ((bohr Γ (R i)).card:ℝ)
  have a₀ : 0<a 0 := by
    change 0<((bohr Γ (R 0)).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨0,zero_mem Γ (R₀ ▸ (by linarith : 0≤ρ/2))⟩
  have aM : a M ≤ (5:ℝ)^d*a 0 := by
    dsimp [a]; rw [RM,R₀]; exact_mod_cast card_double Γ hρ
  obtain ⟨i,hi,hi'⟩ := slow_step hη a₀ aM grow
  let r := R i+h/2
  let e := η/(32*((d:ℝ)+1))
  have next : R (i+1) = R i+h := by simp [R,add_mul,add_assoc]
  have Ri : R i ≥ ρ/2 := by dsimp [R]; exact le_add_of_nonneg_right (by positivity)
  have Rlim : R (i+1)≤ρ := by
    rw [←RM]
    dsimp [R]
    gcongr
    omega
  have rlo : R i≤r := by dsimp [r]; linarith
  have rhi : r≤ρ := by dsimp [r]; linarith
  have ep : 0≤e := by dsimp [e]; positivity
  have tight : e*r ≤ h/2 := by
    apply (mul_le_mul_of_nonneg_left rhi ep).trans
    dsimp [e,h]
    rw [div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have := mul_le_mul_of_nonneg_right hsmall hρ.le
    nlinarith only [this,show 0≤((d:ℝ)+1)*ρ by positivity]
  have small : R i≤(1-e)*r := by dsimp [r] at tight ⊢; linarith
  have large : (1+e)*r≤R (i+1) := by rw [next]; dsimp [r] at tight ⊢; linarith
  have nesting : bohr Γ ((1+e)*r) \ bohr Γ ((1-e)*r) ⊆ bohr Γ (R (i+1)) \ bohr Γ (R i) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨bohr_mono Γ large hx,fun lo => hx' (bohr_mono Γ small lo)⟩
  have incr : bohr Γ (R i) ⊆ bohr Γ (R (i+1)) := bohr_mono Γ (by linarith)
  have size := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card nesting)
  rw [Finset.card_sdiff_of_subset incr,Nat.cast_sub (Finset.card_le_card incr)] at size
  have atmid : a i≤((bohr Γ r).card:ℝ) := by
    dsimp [a]
    exact_mod_cast card_le_card (bohr_mono Γ rlo)
  refine ⟨r,Ri.trans rlo,rhi,?_⟩
  change (((bohr Γ ((1+e)*r) \ bohr Γ ((1-e)*r)).card:ℕ):ℝ) ≤ _
  change _ ≤ a (i+1)-a i at size
  linarith only [size,hi',mul_le_mul_of_nonneg_left atmid hη.le]

end Erdos142BohrGeometry
