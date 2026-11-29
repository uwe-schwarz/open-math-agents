import Erdos142AffineComparison

/-! The spectrum of extensions of a finite affine pattern. -/
noncomputable section
namespace Erdos142ShapeSpectrum
open Finset Erdos142AffineComparison Erdos142FourierPairs
open scoped Classical ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

/-- Number of admissible affine placements that send a new position to S. -/
def extensions (S : Finset (ZMod p)) (B : Finset (FieldPair p)) (x : ZMod p) : ℕ :=
  (B.filter (fun v=>v.1*x+v.2∈S)).card

/-- Bessel's inequality for the pairwise independent affine evaluations.
B can encode all earlier conditions, including any number of earlier
coordinates required to belong to the same set. -/
theorem variance (S : Finset (ZMod p)) (B : Finset (FieldPair p)) :
    (∑x:ZMod p,((extensions S B x:ℝ)-density S*B.card)^2)≤(p:ℝ)*S.card*B.card := by
  let f := centered S
  let w (x:ZMod p) := (extensions S B x:ℝ)-density S*B.card
  let V := ∑x:ZMod p,(w x)^2
  have vp : 0≤V := sum_nonneg (fun x _=>sq_nonneg _)
  have id (x:ZMod p) : (∑v∈B,f (v.1*x+v.2))=(w x:ℂ) := by
    unfold w extensions
    simp only [f,centered,indicator,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  have eq : (∑v∈B,probe f (fun x=>(w x:ℂ)) v)=(V:ℂ) := by
    unfold probe
    rw [sum_comm]
    simp_rw [←mul_sum,id]
    simp [V,pow_two]
  have nr : V≤∑v∈B,‖probe f (fun x=>(w x:ℂ)) v‖ := by
    have nn := norm_sum_le B (fun v=>probe f (fun x=>(w x:ℂ)) v)
    rwa [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vp] at nn
  have cs := sq_sum_le_card_mul_sum_sq (s:=B) (f:=fun v=>‖probe f (fun x=>(w x:ℂ)) v‖)
  have total := sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (f:=fun v=>‖probe f (fun x=>(w x:ℂ)) v‖^2) (fun _ _ _=>sq_nonneg _)
  rw [Erdos142AffineComparison.variance f _ (centered_sum S)] at total
  have ew : energy (fun x:ZMod p=>(w x:ℂ))=V := by simp [energy,V,Real.norm_eq_abs]
  rw [ew] at total
  have sq := (pow_le_pow_left₀ vp nr 2).trans cs
  by_cases zero : V=0
  · change V≤_
    rw [zero]
    positivity
  have right := Nat.cast_nonneg (α:=ℝ) B.card
  have Z := (sq.trans (mul_le_mul_of_nonneg_left total right)).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (centered_energy S)
        (Nat.cast_nonneg p)) vp) right)
  change V≤_
  apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne vp (Ne.symm zero))).mp
  nlinarith only [Z]

/-- Few positions can fall below a prescribed relative fraction of
the mean for extending the same collection of placements. -/
theorem exceptional (S : Finset (ZMod p)) (B : Finset (FieldPair p)) (T : Finset (ZMod p))
    {δ : ℝ} (dp : 0≤δ)
    (low : ∀x∈T,(extensions S B x:ℝ)≤(1-δ)*density S*B.card) :
    T.card*(δ*density S*B.card)^2≤(p:ℝ)*S.card*B.card := by
  have dens : 0≤density S := by unfold density; positivity
  calc
    _ = ∑_x∈T,(δ*density S*B.card)^2 := by simp
    _ ≤ ∑x∈T,((extensions S B x:ℝ)-density S*B.card)^2 := by
      apply sum_le_sum
      intro x hx
      have gap : δ*density S*B.card≤density S*B.card-extensions S B x := by linarith only [low x hx]
      nlinarith only [pow_le_pow_left₀ (show 0≤δ*density S*B.card by positivity) gap 2]
    _ ≤ ∑x:ZMod p,((extensions S B x:ℝ)-density S*B.card)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
    _ ≤ _ := variance S B

/-- Anchor the first two entries to any distinct ordered points of S. -/
def anchors (S : Finset (ZMod p)) : Finset (FieldPair p) :=
  ((S×ˢS).filter (fun z=>z.1≠z.2)).image (fun z=>(z.2-z.1,z.1))

theorem anchor_card (S : Finset (ZMod p)) : (anchors S).card=S.card*(S.card-1) := by
  unfold anchors
  rw [card_image_of_injective _ (show Function.Injective (fun z:FieldPair p=>(z.2-z.1,z.1)) by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have ac := congrArg Prod.snd eq
    have bd := congrArg Prod.fst eq
    change a=c at ac
    change b-a=d-c at bd
    exact Prod.ext ac (sub_left_inj.mp (ac ▸ bd)))]
  have eq : (S×ˢS).filter (fun z=>z.1≠z.2)=S.offDiag := by ext; simp [and_assoc]
  rw [eq,offDiag_card,Nat.mul_sub,Nat.mul_one]

/-- Explicit count of deficient triangle shapes in an arbitrary nonempty
source. In terms of density it is O(δ⁻²α⁻³) as soon as |S|≥2. -/
theorem deficient_shapes (S T : Finset (ZMod p)) {δ : ℝ} (dp : 0≤δ)
    (low : ∀x∈T,(extensions S (anchors S) x:ℝ)≤(1-δ)*density S*(anchors S).card) :
    T.card*(δ*density S)^2*(S.card*(S.card-1):ℕ)≤(p:ℝ)*S.card := by
  have h := exceptional S (anchors S) T dp low
  rw [anchor_card] at h
  by_cases zero : S.card*(S.card-1)=0
  · rw [zero]
    simp only [Nat.cast_zero,mul_zero]
    positivity
  have pos : (0:ℝ)<(S.card*(S.card-1):ℕ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply (mul_le_mul_iff_left₀ pos).mp
  nlinarith only [h]

/-- Number of choices of y for a fixed first entry x, with both y and
(1−λ)x+λy in S. The diagonal choice is included. -/
def degreeAt (S : Finset (ZMod p)) (slope x : ZMod p) : ℕ :=
  (S.filter (fun y=>slope*y+(1-slope)*x∈S)).card

/-- Size of a single affine overlap. -/
def overlap (S : Finset (ZMod p)) (u b : ZMod p) := (S.filter (fun x=>u*x+b∈S)).card

/-- The total squared fluctuation among all affine overlaps has an
explicit bound uniform over the choice of source. -/
theorem overlap_variance (S : Finset (ZMod p)) :
    (∑u:ZMod p,∑b:ZMod p,((overlap S u b:ℝ)-density S*S.card)^2)≤(p:ℝ)*(S.card:ℝ)^2 := by
  have eq (v:FieldPair p) : probe (centered S) (indicator S) v=
      (((overlap S v.1 v.2:ℝ)-density S*S.card:ℝ):ℂ) := by
    simp only [overlap,probe,centered,indicator,ite_mul,one_mul,zero_mul,←sum_filter,
      filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  have h := Erdos142AffineComparison.variance (centered S) (indicator S) (centered_sum S)
  rw [Fintype.sum_prod_type,energy_indicator] at h
  simp only [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [h]
  calc
    _ ≤ (p:ℝ)*S.card*S.card := by gcongr; exact centered_energy S
    _ = _ := by ring

/-- Across shapes, the individual vertex degrees also have a small
squared error. Here the first entry can range over the entire field. -/
theorem degree_variance (S : Finset (ZMod p)) :
    (∑l∈univ.erase (1:ZMod p),∑x:ZMod p,((degreeAt S l x:ℝ)-density S*S.card)^2)
      ≤(p:ℝ)*(S.card:ℝ)^2 := by
  have row (l:ZMod p) (hl:l∈univ.erase 1) :
      (∑x:ZMod p,((degreeAt S l x:ℝ)-density S*S.card)^2)=
        ∑b:ZMod p,((overlap S l b:ℝ)-density S*S.card)^2 := by
    have nz : 1-l≠0 := sub_ne_zero.mpr (mem_erase.mp hl).1.symm
    let eqv := Equiv.mulLeft₀ (1-l) nz
    exact Equiv.sum_comp eqv (fun b:ZMod p=>((overlap S l b:ℝ)-density S*S.card)^2)
  rw [sum_congr rfl row]
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset (1:ZMod p) univ)
    (fun _ _ _=>sum_nonneg (fun _ _=>sq_nonneg _))).trans (overlap_variance S)

/-- A three-cap cannot admit many different almost-preserving affine
slopes. Each slope can choose its own center. The bound counts actual
missing midpoint pairs in the original source. -/
theorem stabilizer_cost (S G : Finset (ZMod p)) (hp : 2<p) (free : ThreeAPFree (S:Set (ZMod p)))
    (t : ZMod p→ZMod p) (gn : ∀g∈G,g≠0) {e : ℕ}
    (pres : ∀g∈G,(S.filter (fun x=>g*x+t g∉S)).card≤e)
    (small : (1:ℝ)+e≤density S*S.card) :
    G.card*S.card*(density S*S.card-(1+e))^2≤(p:ℝ)*(S.card:ℝ)^2 := by
  let a := density S*S.card
  have two : (2:ZMod p)≠0 := by
    intro h
    have e := congrArg ZMod.val h
    have bad : (2:ℕ)=0 := by simpa only [show (2:ZMod p)=(2:ℕ) by norm_num,ZMod.val_natCast_of_lt hp,ZMod.val_zero] using e
    omega
  have cnt (g:ZMod p) (hg:g∈G) (z:ZMod p) (hz:z∈S) :
      overlap S (-g) (2*z-t g)≤1+e := by
    let D := S.filter (fun x=>g*x+t g∉S)
    let P := S.filter (fun x=>(-g)*x+(2*z-t g)∈S)
    have sub : P⊆{(z-t g)/g}∪D := by
      intro x hx
      obtain ⟨xs,ys⟩ := mem_filter.mp hx
      by_cases good : g*x+t g∈S
      · have same := free good hz ys (by ring)
        apply mem_union_left _ (mem_singleton.mpr _)
        apply (eq_div_iff (gn _ hg)).mpr
        linear_combination same
      · exact mem_union_right _ (mem_filter.mpr ⟨xs,good⟩)
    have cost := (card_le_card sub).trans (card_union_le _ _)
    have cardeq : overlap S (-g) (2*z-t g)=P.card := by
      unfold overlap
      apply congrArg Finset.card
      ext x
      simp [P]
    rw [cardeq]
    simpa only [card_singleton] using cost.trans (Nat.add_le_add_left (pres g hg) _)
  let F (u b:ZMod p) := ((overlap S u b:ℝ)-a)^2
  have row (g:ZMod p) (hg:g∈G) : (S.card:ℝ)*(a-(1+e))^2≤∑b:ZMod p,F (-g) b := by
    let f (z:ZMod p) := 2*z-t g
    have inj : Function.Injective f := fun x y eq=>mul_left_cancel₀ two (sub_left_inj.mp eq)
    calc
      _ = ∑_z∈S,(a-(1+e))^2 := by simp
      _ ≤ ∑z∈S,F (-g) (f z) := by
        apply sum_le_sum
        intro z hz
        have h : (overlap S (-g) (f z):ℝ)≤1+e := by exact_mod_cast cnt g hg z hz
        have gap : a-(1+e)≤a-overlap S (-g) (f z) := by linarith
        dsimp [F]
        nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr small) gap 2]
      _ = ∑b∈S.image f,F (-g) b := (sum_image inj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
  have all := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul] at all
  rw [←sum_image (f:=fun u:ZMod p=>∑b:ZMod p,F u b) (g:=fun u:ZMod p=>-u) neg_injective.injOn] at all
  calc
    _ = (G.card:ℝ)*(S.card*(a-(1+e))^2) := by dsimp [a]; ring
    _ ≤ _ := all
    _ ≤ ∑u:ZMod p,∑b:ZMod p,F u b := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
    _ ≤ _ := overlap_variance S

end Erdos142ShapeSpectrum
