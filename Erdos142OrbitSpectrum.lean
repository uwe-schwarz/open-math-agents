import Erdos142OrbitIndependence
import Mathlib.Combinatorics.Additive.Randomisation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Fourier energy on a dissociated set of characters, with unnormalized
finite Fourier sums and the natural logarithm. -/
noncomputable section
namespace Erdos142OrbitSpectrum
open Finset Real
open scoped Classical BigOperators ComplexConjugate

variable {G : Type*} [Fintype G] [AddCommGroup G]
abbrev Char (G : Type*) [AddCommGroup G] := AddChar G ℂ

/-- Subgaussian moment-generating function on any dissociated support.
Each coefficient may have a different phase and magnitude. -/
theorem mgf (c : Char G→ℂ) (hc : AddDissociated {ψ | c ψ ≠ 0}) :
    (𝔼 x:G, exp (∑ψ:Char G,(c ψ * ψ x).re)) ≤
      exp ((∑ψ:Char G,‖c ψ‖^2)/2) := by
  classical
  let d (ψ : Char G) := ((sinh ‖c ψ‖/‖c ψ‖:ℝ):ℂ)*c ψ
  have ds : {ψ | d ψ≠0}⊆{ψ | c ψ≠0} := by
    intro ψ h n
    apply h
    simp [d,n]
  have one (ψ : Char G) (x : G) : exp ((c ψ*ψ x).re)≤cosh ‖c ψ‖+(d ψ*ψ x).re := by
    by_cases zero : c ψ=0
    · simp [zero,d]
    have pos := norm_pos_iff.mpr zero
    have le : |(c ψ*ψ x).re|≤‖c ψ‖ := by
      simpa [norm_mul,ψ.norm_apply] using Complex.abs_re_le_norm (c ψ*ψ x)
    have chord := Real.exp_mul_le_cosh_add_mul_sinh
      (show |(c ψ*ψ x).re/‖c ψ‖|≤1 by
        rw [abs_div,abs_of_pos pos]; exact (div_le_one pos).mpr le) ‖c ψ‖
    rw [div_mul_cancel₀ _ pos.ne'] at chord
    dsimp only [d]
    rw [mul_assoc,Complex.re_ofReal_mul]
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using chord
  have rist := AddDissociated.randomisation (fun ψ => cosh ‖c ψ‖) d (AddDissociated.subset ds hc)
  calc
    _ ≤ 𝔼 x:G,∏ψ:Char G,(cosh ‖c ψ‖+(d ψ*ψ x).re) := by
      apply expect_le_expect
      intro x _
      rw [exp_sum]
      exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun ψ _ => one ψ x)
    _ = ∏ψ:Char G,cosh ‖c ψ‖ := rist
    _ ≤ ∏ψ:Char G,exp (‖c ψ‖^2/2) := prod_le_prod₀ (fun _ _ => (cosh_pos _).le)
      (fun _ _ => cosh_le_exp_half_sq _)
    _ = _ := by rw [←exp_sum,←sum_div]

/-- The normalized character sum of a finite set. -/
def coefficient (A : Finset G) (ψ : Char G) : ℂ := (∑a∈A,ψ a)/(A.card:ℂ)

/-- The character sum after pushing the uniform input forward by f. -/
def mapCoefficient {ι : Type*} (A : Finset ι) (f : ι→G) (ψ : Char G) : ℂ :=
  (∑a∈A,ψ (f a))/(A.card:ℂ)

/-- Chang's inequality for a pushforward with fibers of size at most D.
The relative-entropy cost increases by at most log D. -/
theorem chang_map {ι : Type*} (A : Finset ι) (ha : A.Nonempty) (f : ι→G) {D : ℕ}
    (fibers : ∀y:G,(A.filter (fun x => f x=y)).card≤D) (S : Finset (Char G))
    (hs : AddDissociated (↑S : Set (Char G))) :
    (∑ψ∈S,‖mapCoefficient A f ψ‖^2) ≤ 2*log (((D:ℝ)*Fintype.card G)/A.card) := by
  classical
  let c (ψ : Char G) := if ψ∈S then conj (mapCoefficient A f ψ) else 0
  let X (x : G) := ∑ψ:Char G,(c ψ*ψ x).re
  let V := ∑ψ∈S,‖mapCoefficient A f ψ‖^2
  have ap : (0:ℝ)<A.card := by exact_mod_cast ha.card_pos
  have az : (A.card:ℂ)≠0 := by exact_mod_cast ha.card_pos.ne'
  have gp : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have cd : AddDissociated {ψ | c ψ≠0} := hs.subset (by
    intro ψ hx
    by_contra h
    exact hx (ite_eq_right h))
  have variance : ∑ψ:Char G,‖c ψ‖^2=V := by
    change _=∑ψ∈S,_
    simp [c,apply_ite,ite_pow]
  have total : ∑x∈A,X (f x)=A.card*V := by
    dsimp only [X]
    rw [sum_comm,←variance,mul_sum]
    apply sum_congr rfl
    intro ψ _
    have pull : ∑x∈A,(c ψ*ψ (f x)).re = (c ψ*(∑x∈A,ψ (f x))).re := by
      rw [mul_sum,Complex.re_sum]
    rw [pull]
    have full : ∑x∈A,ψ (f x)=mapCoefficient A f ψ*(A.card:ℂ) := by
      rw [mapCoefficient,div_mul_cancel₀ _ az]
    rw [full,←mul_assoc]
    by_cases present : ψ∈S
    · rw [show c ψ=conj (mapCoefficient A f ψ) from ite_eq_left present,
        Complex.conj_mul',←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
      simp [mul_comm]
    · simp [c,present]
  have moment := mgf c cd
  rw [variance,Fintype.expect_eq_sum_div_card] at moment
  change (∑x:G,exp (X x))/(Fintype.card G:ℝ)≤exp (V/2) at moment
  have tangent (x : G) : exp V*(1+(X x-V))≤exp (X x) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (X x-V)) (exp_pos V).le
    rw [←exp_add,add_sub_cancel] at t
    simpa [add_comm] using t
  have sumt := sum_le_sum (s:=A) (fun x _ => tangent (f x))
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,total] at sumt
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_self,add_zero] at sumt
  have sub : (∑x∈A,exp (X (f x)))≤(D:ℝ)*∑y:G,exp (X y) := by
    calc
      _ = ∑y:G,∑x∈A.filter (fun x => f x=y),exp (X (f x)) :=
        (sum_fiberwise_of_maps_to (fun x (_ : x∈A) => mem_univ (f x)) _).symm
      _ = ∑y:G,((A.filter (fun x => f x=y)).card:ℝ)*exp (X y) := by
        apply sum_congr rfl
        intro y _
        rw [←nsmul_eq_mul,←sum_const]
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast fibers y) (exp_pos _).le)

  have cmp : exp V*A.card≤((D:ℝ)*Fintype.card G)*exp (V/2) :=
    sumt.trans (sub.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left ((div_le_iff₀ gp).mp moment) (Nat.cast_nonneg D : (0:ℝ)≤D)))
  have fac : exp V = exp (V/2)*exp (V/2) := by rw [←exp_add]; congr 1; ring
  rw [fac] at cmp
  have mid : exp (V/2)≤((D:ℝ)*Fintype.card G)/A.card := (le_div_iff₀ ap).mpr
    ((mul_le_mul_iff_left₀ (exp_pos (V/2))).mp (by simpa [mul_assoc,mul_comm,mul_left_comm] using cmp))
  have lg := log_le_log (exp_pos _) mid
  rw [log_exp] at lg
  linarith

/-- Chang's inequality bounds the total normalized Fourier energy on any
dissociated frequency set. -/
theorem chang (A : Finset G) (ha : A.Nonempty) (S : Finset (Char G))
    (hs : AddDissociated (↑S : Set (Char G))) :
    (∑ψ∈S,‖coefficient A ψ‖^2) ≤ 2*log ((Fintype.card G:ℝ)/A.card) := by
  have fibers (y : G) : (A.filter (fun x => id x=y)).card≤1 := by
    exact card_le_one.mpr (fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simpa [mapCoefficient,coefficient] using chang_map A ha id fibers S hs

/-- The Fourier coefficient of the uniform probability on a set, with the
negative sign convention of Mathlib's unnormalized discrete transform. -/
def cyclicCoefficient {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (ξ : ZMod p) : ℂ :=
  (∑a∈A,ZMod.stdAddChar (-(a*ξ)))/(A.card:ℂ)

private def scaledDual {p : ℕ} [Fact p.Prime] (ξ : ZMod p) (nz : ξ≠0) :
    ZMod p ≃+ Char (ZMod p) := by
  let f : ZMod p→+Char (ZMod p) :=
    { toFun := fun u => ZMod.stdAddChar.mulShift (-ξ*u)
      map_zero' := by ext x; simp
      map_add' := by
        intro a b
        ext x
        simp [AddChar.add_apply,mul_add,add_mul,AddChar.map_add_eq_mul] }
  apply AddEquiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Char]⟩
  intro a b h
  have eq := AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar p)
    (show ZMod.stdAddChar.mulShift (-ξ*a)=ZMod.stdAddChar.mulShift (-ξ*b) from h)
  exact mul_left_cancel₀ (neg_ne_zero.mpr nz) eq

private theorem scaledDual_apply {p : ℕ} [Fact p.Prime] (ξ : ZMod p) (nz : ξ≠0)
    (s x : ZMod p) : scaledDual ξ nz s x=ZMod.stdAddChar ((-ξ*s)*x) := rfl

/-- The normalized Fourier coefficient of the multiset image f(A). -/
def cyclicMap {ι : Type*} {p : ℕ} [NeZero p] (A : Finset ι) (f : ι→ZMod p) (ξ : ZMod p) : ℂ :=
  (∑a∈A,ZMod.stdAddChar (-(f a*ξ)))/(A.card:ℂ)

set_option maxHeartbeats 300000 in
/-- The cyclic Chang bound includes the fiber-size cost for multiset images. -/
theorem cyclic_map {ι : Type*} {p : ℕ} [Fact p.Prime] (A : Finset ι) (f : ι→ZMod p)
    {D : ℕ} (fibers : ∀y,(A.filter (fun x => f x=y)).card≤D) (S : Finset (ZMod p))
    (ha : A.Nonempty) (hs : AddDissociated (↑S : Set (ZMod p))) {ξ : ZMod p} (nz : ξ≠0) :
    (∑s∈S,‖cyclicMap A f (s*ξ)‖^2)≤2*log (((D:ℝ)*p)/A.card) := by
  let E := scaledDual ξ nz
  let U := S.map E.toEquiv.toEmbedding
  have eq : (↑U : Set (Char (ZMod p)))=E.symm ⁻¹' (↑S : Set (ZMod p)) := by
    ext χ
    change (χ∈U)↔E.symm χ∈S
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      change E.symm (E x)∈S
      rw [E.symm_apply_apply]; exact hx
    · intro h
      exact mem_map.mpr ⟨E.symm χ,h,E.apply_symm_apply χ⟩
  have ds : AddDissociated (↑U : Set (Char (ZMod p))) := by
    rw [eq]
    exact E.symm.addDissociated_preimage.mpr hs
  have res := chang_map A ha f (D:=D) (fun y => by
    convert fibers y using 1
    congr 1
    ext x
    simp) U ds
  have form (s : ZMod p) : mapCoefficient A f (E s)=cyclicMap A f (s*ξ) := by
    apply congrArg (fun z : ℂ => z/(A.card:ℂ))
    apply sum_congr rfl
    intro x _
    change ZMod.stdAddChar ((-ξ*s)*f x)=ZMod.stdAddChar (-(f x*(s*ξ)))
    exact congrArg ZMod.stdAddChar (by ring)
  calc
    _ = ∑ψ∈U,‖mapCoefficient A f ψ‖^2 := by
      dsimp only [U]
      rw [sum_map]
      exact sum_congr rfl (fun s _ => congrArg (fun z : ℂ => ‖z‖^2) (form s).symm)
    _ ≤ _ := by simpa only [ZMod.card] using res

set_option maxHeartbeats 300000 in
/-- Dissociation of multipliers bounds the Fourier energy of every nonzero
dilate of the corresponding frequency list. -/
theorem cyclic {p : ℕ} [Fact p.Prime] (A S : Finset (ZMod p)) (ha : A.Nonempty)
    (hs : AddDissociated (↑S : Set (ZMod p))) {ξ : ZMod p} (nz : ξ≠0) :
    (∑s∈S,‖cyclicCoefficient A (s*ξ)‖^2)≤2*log ((p:ℝ)/A.card) := by
  have fibers (y : ZMod p) : (A.filter (fun x => id x=y)).card≤1 :=
    card_le_one.mpr (fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simpa [cyclicMap,cyclicCoefficient] using cyclic_map A id fibers S ha hs nz

theorem invariant {p : ℕ} [Fact p.Prime] {g : ZMod p} (gp : g≠0) {A : Finset (ZMod p)}
    (stable : A.image (g*·)=A) (ξ : ZMod p) : cyclicCoefficient A (g*ξ)=cyclicCoefficient A ξ := by
  unfold cyclicCoefficient
  congr 1
  conv_rhs => rw [←stable]
  rw [sum_image (fun a _ b _ ab => mul_left_cancel₀ gp ab)]
  apply sum_congr rfl
  intro a _
  rw [mul_left_comm,mul_assoc]

/-- When a set is fixed by multiplication with g, distinct dissociated
powers of g all carry the Fourier bias at the same chosen frequency. -/
theorem orbit {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (ha : A.Nonempty)
    {g ξ : ZMod p} (gp : g≠0) (nz : ξ≠0) (stable : A.image (g*·)=A)
    (n : ℕ) (hs : AddDissociated (↑((range n).image (g^·)) : Set (ZMod p)))
    (hc : ((range n).image (g^·)).card=n) :
    (n:ℝ)*‖cyclicCoefficient A ξ‖^2≤2*log ((p:ℝ)/A.card) := by
  have fixed (i : ℕ) : cyclicCoefficient A (g^i*ξ)=cyclicCoefficient A ξ := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',mul_assoc,invariant gp stable] using ih
  have bound := cyclic A _ ha hs nz
  have same : (∑s∈(range n).image (g^·),‖cyclicCoefficient A (s*ξ)‖^2) =
      ∑_s∈(range n).image (g^·),‖cyclicCoefficient A ξ‖^2 := by
    apply sum_congr rfl
    intro s h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [fixed]
  simpa only [same,sum_const,nsmul_eq_mul,hc] using bound

/-- An exact multiplier symmetry of order h forces small Fourier bias at every
nonzero frequency whenever the prime exceeds the cyclotomic norm bound. -/
theorem primitive {p h n : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (ha : A.Nonempty)
    {g ξ : ZMod p} (hh : 0<h) (hg : IsPrimitiveRoot g h) (nz : ξ≠0)
    (stable : A.image (g*·)=A) (hn : n≤h.totient) (large : n^h.totient<p) :
    (n:ℝ)*‖cyclicCoefficient A ξ‖^2≤2*log ((p:ℝ)/A.card) :=
  orbit A ha (hg.isUnit hh.ne').ne_zero nz stable n
    (Erdos142OrbitIndependence.powers_dissociated hh hg hn large)
    (Erdos142OrbitIndependence.powers_card hg hn)

/-- A degree-d power map has at most d preimages per value over a prime field. -/
theorem power_fiber {p d : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hd : 0<d) (y : ZMod p) :
    (A.filter (fun x => x^d=y)).card≤d := by
  let P := (Polynomial.X : Polynomial (ZMod p))^d-Polynomial.C y
  have sub : A.filter (fun x => x^d=y)⊆P.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hd y)).mpr
    simp [(mem_filter.mp hx).2]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C hd y))

/-- A pure polynomial phase on an invariant set is flat on each nonzero
frequency. The effective symmetry order is h / gcd(h,d). -/
theorem pure {p h n d : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (ha : A.Nonempty)
    {g ξ : ZMod p} (hh : 0<h) (hg : IsPrimitiveRoot g h) (nz : ξ≠0)
    (stable : A.image (g*·)=A) (hd : 0<d) (hn : n≤(h/h.gcd d).totient)
    (large : n^(h/h.gcd d).totient<p) :
    (n:ℝ)*‖cyclicMap A (fun x => x^d) ξ‖^2≤2*log (((d:ℝ)*p)/A.card) := by
  let f (x : ZMod p) := x^d
  let S := Erdos142OrbitIndependence.powers (g^d) n
  have gh := hg.pow_div_gcd d (Nat.gcd_pos_of_pos_left d hh).ne'
  have ord : 0<h/h.gcd d := Nat.div_pos (Nat.gcd_le_left d hh) (Nat.gcd_pos_of_pos_left d hh)
  have diss := Erdos142OrbitIndependence.powers_dissociated ord gh hn large
  have cmp := cyclic_map A f (power_fiber A hd) S ha diss nz
  have gp := (hg.isUnit hh.ne').ne_zero
  have inv (η : ZMod p) : cyclicMap A f (g^d*η)=cyclicMap A f η := by
    unfold cyclicMap
    congr 1
    conv_rhs => rw [←stable]
    rw [sum_image (fun a _ b _ ab => mul_left_cancel₀ gp ab)]
    apply sum_congr rfl
    intro a _
    simp only [f,mul_pow]
    congr 2
    ring
  have fixed (i : ℕ) : cyclicMap A f ((g^d)^i*ξ)=cyclicMap A f ξ := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',mul_assoc,inv] using ih
  have same : (∑s∈S,‖cyclicMap A f (s*ξ)‖^2)=∑_s∈S,‖cyclicMap A f ξ‖^2 := by
    apply sum_congr rfl
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    rw [fixed]
  rw [same,sum_const,nsmul_eq_mul] at cmp
  simpa only [S,Erdos142OrbitIndependence.powers_card gh hn] using cmp

end Erdos142OrbitSpectrum
