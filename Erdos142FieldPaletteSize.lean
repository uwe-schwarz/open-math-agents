import Erdos142FieldPalette
import Erdos142DigitLines
import Erdos142EightRadix
import Erdos142BohrUpper
import Erdos142SubThreshold

/-! Transfer an actual interval cap to an extension-field alphabet. The only
loss in cardinality is a choice of one ordinary half of each digit. -/
noncomputable section
namespace Erdos142General.FieldPalette
open Finset Erdos142DigitLines

variable {p s : ℕ} [Fact p.Prime]

private theorem read_inj : Function.Injective (digit (q:=p) (D:=s)) := by
  intro x y eq
  have h := Behrend.map_injOn (fun i => (x i).val_lt) (fun i => (y i).val_lt) eq
  exact funext (fun i => ZMod.val_injective _ (congrFun h i))

/-- Two ordinary halves in each digit suffice to transfer an interval cap
of length p^s to the full s-dimensional space over the prime field. -/
theorem vector_cap (p s : ℕ) [Fact p.Prime] :
    ∃ V : Finset (Fin s → ZMod p), ThreeAPFree (V : Set (Fin s → ZMod p)) ∧
      rothNumberNat (p^s)≤2^s*V.card := by
  classical
  obtain ⟨A,fit,sz,free⟩ := rothNumberNat_spec (p^s)
  let view (x : Fin s → ZMod p) : Fin (p^s) :=
    ⟨digit x,Erdos142Eight.map_lt_pow (fun i => (x i).val_lt)⟩
  have bij : Function.Bijective view :=
    (Fintype.bijective_iff_injective_and_card view).mpr ⟨fun _ _ h =>
      read_inj (congrArg Fin.val h),by simp [ZMod.card]⟩
  let X := univ.filter (fun x : Fin s → ZMod p => digit x∈A)
  have whole : X.image digit=A := by
    ext a
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro ha
      obtain ⟨x,hx⟩ := bij.2 ⟨a,mem_range.mp (fit ha)⟩
      have eq : digit x=a := congrArg Fin.val hx
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq ▸ ha⟩,eq⟩
  have nX : X.card=rothNumberNat (p^s) := by
    rw [← card_image_of_injective X read_inj,whole,sz]
  let bin (x : Fin s → ZMod p) : Fin s → Bool := fun i => decide ((x i).val<(p+1)/2)
  let piece (b : Fin s → Bool) := X.filter (fun x => bin x=b)
  obtain ⟨b,_,top⟩ := (univ : Finset (Fin s → Bool)).exists_max_image
    (fun b => (piece b).card) univ_nonempty
  refine ⟨piece b,?_,?_⟩
  · intro x hx y hy z hz eq
    have bits {u : Fin s → ZMod p} (hu : u∈piece b) := (mem_filter.mp hu).2
    have vals {u : Fin s → ZMod p} (hu : u∈piece b) := (mem_filter.mp (mem_filter.mp hu).1).2
    have coords (i : Fin s) : (x i).val+(z i).val=(y i).val+(y i).val := by
      have modEq : (x i).val+(z i).val ≡ (y i).val+(y i).val [MOD p] := by
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        simpa using congrFun eq i
      have xx := (x i).val_lt
      have yy := (y i).val_lt
      have zz := (z i).val_lt
      have bx := congrFun (bits hx) i
      have byy := congrFun (bits hy) i
      have bz := congrFun (bits hz) i
      rcases h : b i with _|_ <;> simp [bin,h] at bx byy bz
      · have l : (x i).val+(z i).val = ((x i).val+(z i).val-p)+p := by omega
        have r : (y i).val+(y i).val = ((y i).val+(y i).val-p)+p := by omega
        unfold Nat.ModEq at modEq
        rw [l,r,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at modEq
        omega
      · unfold Nat.ModEq at modEq
        rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at modEq
    apply read_inj
    apply free (vals hx) (vals hy) (vals hz)
    unfold digit
    rw [← map_add,← map_add]
    exact congrArg (Behrend.map p) (funext coords)
  · calc
      _ = X.card := nX.symm
      _ = ∑ b ∈ (univ : Finset (Fin s → Bool)), (piece b).card :=
        card_eq_sum_card_fiberwise (fun x _ => mem_univ (bin x))
      _ ≤ ∑ _ ∈ (univ : Finset (Fin s → Bool)), (piece b).card := sum_le_sum top
      _ = _ := by simp

private theorem zero_step {L : Type*} [Field L] {S : Finset L} {k : ℕ} (hk : 3≤k)
    (free : ThreeAPFree (S : Set L)) (u v : L) (sites : ∀ i<k, u+(i:L)*v∈S) : v=0 := by
  have h0 : u∈S := by simpa using sites 0 (by omega)
  have h1 : u+v∈S := by simpa using sites 1 (by omega)
  have h2 : u+2*v∈S := by simpa using sites 2 (by omega)
  have eq := free h0 h1 h2 (by ring)
  linear_combination -eq

private theorem encoder_of_size {p k s : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin s → ZMod p)) (hk : 3≤k)
    (h : ∀ m≤p^s, rothNumberNat (p^s)≤2^s*m →
      p^s*(p^s-m)^rothNumberNat (p/2)<(p^s)^rothNumberNat (p/2)) :
    ∃ g : K → ZMod p, NormTags.Encoder k g := by
  classical
  obtain ⟨V,fV,vsize⟩ := vector_cap p s
  let C := V.map e.symm.toEquiv.toEmbedding
  have memC (x : K) : x∈C ↔ e x∈V := by simp [C]
  obtain ⟨A,fit,sz,fa⟩ := rothNumberNat_spec (p/2)
  let T := A.image (fun i : ℕ => (i:ZMod p))
  obtain ⟨tsize,fT⟩ := Erdos142BohrUpper.cyclic_embedding (by omega : 2*(p/2)≤p) fit fa
  change T.card=A.card at tsize
  have qsize : Fintype.card K=p^s := by simpa [ZMod.card] using Fintype.card_congr e.toEquiv
  apply exists_encoder T C (zero_step hk fT)
  · apply zero_step hk
    intro x hx y hy z hz eq
    apply e.injective
    apply fV ((memC x).mp hx) ((memC y).mp hy) ((memC z).mp hz)
    simpa only [map_add] using congrArg e eq
  · rw [qsize,tsize,sz]
    exact h C.card (qsize ▸ card_le_univ C) (by simpa [C] using vsize)

/-- Sufficient finite sizes for encoding a field of cardinality p^s by
a single p-valued tag. The input m can come from any certified interval
construction through the displayed three-term bound. -/
theorem encoder_from_intervals {p k s m : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin s → ZMod p)) (hk : 3≤k)
    (lower : 2^s*m≤rothNumberNat (p^s)) (h : p^s*(p^s-m)^rothNumberNat (p/2) <
      (p^s)^rothNumberNat (p/2)) : ∃ g : K → ZMod p, NormTags.Encoder k g := by
  apply encoder_of_size e hk
  intro n _ hn
  have : m≤n := Nat.le_of_mul_le_mul_left (lower.trans hn) (by positivity)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) h

private theorem enough_of_log {q a n : ℕ} (hq : 0<q) (ha : a≤q)
    (big : (q:ℝ)*Real.log q<(a:ℝ)*n) : q*(q-a)^n<q^n := by
  have pos : 0<(q:ℝ) := by exact_mod_cast hq
  have ratio : ((q:ℝ)-a)/q≤Real.exp (-(a:ℝ)/q) := by
    have id : ((q:ℝ)-a)/q= -(a:ℝ)/q+1 := by field_simp; ring
    rw [id]
    exact Real.add_one_le_exp _
  have delta : 0≤(q:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast ha)
  have pw := pow_le_pow_left₀ (div_nonneg delta pos.le) ratio n
  have gain : (q:ℝ)*Real.exp ((n:ℝ)*(-(a:ℝ)/q))<1 := by
    calc
      _ = Real.exp (Real.log q+(n:ℝ)*(-(a:ℝ)/q)) := by rw [Real.exp_add,Real.exp_log pos]
      _ < 1 := by rw [Real.exp_lt_one_iff]; field_simp; nlinarith
  rw [div_pow,←Real.exp_nat_mul] at pw
  have bnd := lt_of_le_of_lt (mul_le_mul_of_nonneg_left pw pos.le) gain
  rw [← mul_div_assoc, div_lt_one (pow_pos pos n)] at bnd
  exact_mod_cast (by simpa [Nat.cast_sub ha] using bnd :
    ((q:ℝ)*((q-a:ℕ):ℝ)^n)<(q:ℝ)^n)

/-- A real-valued criterion involving only cap bounds on the two alphabets. -/
theorem encoder_of_density {p s k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin s → ZMod p)) (hk : 3≤k)
    (h : (2:ℝ)^s*(p:ℝ)^s*Real.log ((p:ℝ)^s) <
      (rothNumberNat (p^s):ℝ)*rothNumberNat (p/2)) : ∃ g : K → ZMod p, NormTags.Encoder k g := by
  apply encoder_of_size e hk
  intro n hn lo
  apply enough_of_log (pow_pos (Fact.out : p.Prime).pos _) hn
  push_cast
  have lo' : (rothNumberNat (p^s):ℝ)≤(2:ℝ)^s*n := by exact_mod_cast lo
  have up := h.trans_le (mul_le_mul_of_nonneg_right lo' (Nat.cast_nonneg _))
  have pos : 0<(2:ℝ)^s := by positivity
  exact lt_of_mul_lt_mul_left (by convert up using 1 <;> ring) pos.le

private theorem logarithmic_sizes {p s : ℕ} [Fact p.Prime]
    (large : 1024≤Real.log (p:ℝ)) (dim : (s:ℝ)≤Real.log p/1024) :
    (2:ℝ)^s*(p:ℝ)^s*Real.exp (Real.log p/2)≤
      3*((rothNumberNat (p^s):ℝ)*rothNumberNat (p/2)) ∧
      3*Real.log ((p:ℝ)^s)<Real.exp (Real.log p/2) := by
  let L := Real.log (p:ℝ)
  let m := p/2
  have lp : 1024≤L := large
  have ds : (s:ℝ)≤L/1024 := dim
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have mp : 0 < m := by dsimp [m]; have := (Fact.out : p.Prime).two_le; omega
  have m3 : (p:ℝ)/3≤(m:ℝ) := by
    have h : p≤3*m := by dsimp [m]; have := (Fact.out : p.Prime).two_le; omega
    have h' : (p:ℝ)≤3*m := by exact_mod_cast h
    linarith
  have lm : Real.log (m:ℝ)≤L := Real.log_le_log (by exact_mod_cast mp)
    (by exact_mod_cast Nat.div_le_self p 2)
  have sqBlock : Real.sqrt ((s:ℝ)*L)≤L/32 := Real.sqrt_le_iff.mpr
    ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_right ds (by linarith : 0≤L)]⟩
  have sqPalette : Real.sqrt (Real.log (m:ℝ))≤L/32 := Real.sqrt_le_iff.mpr
    ⟨by linarith,by nlinarith [mul_nonneg (by linarith : 0≤L) (sub_nonneg.mpr lp)]⟩
  have block : (p:ℝ)^s*Real.exp (-L/8)≤(rothNumberNat (p^s):ℝ) := by
    have b := Behrend.roth_lower_bound (N:=p^s)
    push_cast at b
    rw [Real.log_pow] at b
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      -L/8≤ -4*Real.sqrt ((s:ℝ)*L))) (by positivity)).trans b
  have palette : (p:ℝ)/3*Real.exp (-L/8)≤(rothNumberNat m:ℝ) :=
    (mul_le_mul m3 (Real.exp_le_exp.mpr (by linarith : -L/8≤ -4*Real.sqrt (Real.log (m:ℝ))))
      (Real.exp_nonneg _) (Nat.cast_nonneg m)).trans (Behrend.roth_lower_bound (N:=m))
  have bits : (2:ℝ)^s≤Real.exp (L/4) := by
    have two : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (Real.exp 1)^s := pow_le_pow_left₀ (by norm_num) two _
      _ = Real.exp (s:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have cost : 3*((s:ℝ)*L)<Real.exp (L/2) := by
    have small := mul_le_mul_of_nonneg_right ds (by linarith : 0≤L)
    nlinarith [Real.quadratic_le_exp_of_nonneg (by linarith : 0≤L/2)]
  have expL : Real.exp L=(p:ℝ) := Real.exp_log pp
  have id : Real.exp (L/4)*Real.exp (L/2)/3=
      ((p:ℝ)/3)*Real.exp (-L/8)*Real.exp (-L/8) := by
    rw [← expL]
    calc
      _ = Real.exp (L/4+L/2)/3 := by rw [Real.exp_add]
      _ = Real.exp (L+-L/8+-L/8)/3 := by congr 2; ring
      _ = _ := by simp only [Real.exp_add]; ring
  have scalar : (2:ℝ)^s*Real.exp (L/2)/3 ≤ (p:ℝ)/3*Real.exp (-L/8)*Real.exp (-L/8) := by
    rw [←id]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bits (Real.exp_nonneg _)) (by norm_num)
  have h := mul_le_mul_of_nonneg_left scalar (pow_pos pp s).le
  have up := mul_le_mul block palette (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_,by simpa only [Real.log_pow] using cost⟩
  change (2:ℝ)^s*(p:ℝ)^s*Real.exp (L/2)≤3*((rothNumberNat (p^s):ℝ)*rothNumberNat m)
  nlinarith only [h,up]

/-- One p-valued tag encodes logarithmically many coordinates, using the
explicit Behrend estimate for both finite alphabets. -/
theorem logarithmic_encoder {p s k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (e : K ≃ₗ[ZMod p] (Fin s → ZMod p)) (hk : 3≤k)
    (large : 1024≤Real.log (p:ℝ)) (dim : (s:ℝ)≤Real.log p/1024) :
    ∃ g : K → ZMod p, NormTags.Encoder k g := by
  apply encoder_of_density e hk
  obtain ⟨h,gap⟩ := logarithmic_sizes large dim
  have tt := mul_lt_mul_of_pos_left gap (show 0<(2:ℝ)^s*(p:ℝ)^s by
    have : 0 < p := (Fact.out : p.Prime).pos
    positivity)
  nlinarith only [h,tt]

/-- Pullbacks of translated field caps are base caps whenever constant-label
fibers are caps. Averaging gives an upper bound for every fully retained chart. -/
theorem alphabet_ceiling {d k : ℕ} [NeZero d] {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hk : 3≤k) (B : Finset (ZMod d)) (f : ZMod d → K)
    (af : NormTags.AffineOnRows k B f)
    (fib : ∀ y, Folds.Free k (B.filter (fun x => f x=y))) (C : Finset K)
    (cap : ∀ a s : K, (∀ i<k, a+(i:K)*s∈C) → s=0) :
    C.card*B.card≤Fintype.card K*r k d := by
  classical
  let part (h : K) := B.filter (fun x => f x+h∈C)
  have per (h : K) : (part h).card≤r k d := by
    have free : Folds.Free k (part h) := by
      intro a s terms
      by_contra ne
      obtain ⟨u,v,he⟩ := af a s ne (fun i hi => (mem_filter.mp (terms i hi)).1)
      have vz := cap (u+h) v (fun i hi => by
        have site := (mem_filter.mp (terms i hi)).2
        rw [he i hi] at site
        convert site using 1; ring)
      exact ne (fib u a s (fun i hi => mem_filter.mpr ⟨(mem_filter.mp (terms i hi)).1,
        by simpa [vz] using he i hi⟩))
    have pos := NeZero.pos d
    have wid : d≤(k-1)*d := by simpa using Nat.mul_le_mul_right d (show 1≤k-1 by omega)
    exact Nat.le_of_mul_le_mul_left (Erdos142ExteriorPeriod.crop (by omega : 2≤k) pos _
      (ParityLift.boundedFree free (by omega : d-1<d)) wid) pos
  have mass (x : ZMod d) : (univ.filter (fun h : K => f x+h∈C)).card=C.card := by
    have h := Equiv.sum_comp (Equiv.addLeft (f x)) (fun y : K => if y∈C then (1:ℕ) else 0)
    calc
      _ = ∑ i : K, if f x+i∈C then 1 else 0 := card_filter ..
      _ = ∑ i : K, if i∈C then 1 else 0 := h
      _ = _ := by simp
  calc
    _ = ∑ x∈B, (univ.filter (fun h : K => f x+h∈C)).card := by simp [mass,Nat.mul_comm]
    _ = ∑ h : K, (part h).card := by simp only [part,card_filter]; exact sum_comm
    _ ≤ ∑ _ : K, r k d := sum_le_sum (fun h _ => per h)
    _ = _ := by simp

/-- A finite obstruction at the original interval width. -/
theorem retained_ceiling {p d k : ℕ} [NeZero d] {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hk : 3≤k) (hp : 2≤p) (B : Finset (ZMod d)) (f : ZMod d → K)
    (af : NormTags.AffineOnRows k B f)
    (fib : ∀ y, Folds.Free k (B.filter (fun x => f x=y))) (C : Finset K)
    (cap : ∀ a s : K, (∀ i<k, a+(i:K)*s∈C) → s=0) :
    rothNumberNat (p/2)*C.card*B.card≤Fintype.card K*r k (p*d) := by
  have first := alphabet_ceiling hk B f af fib C cap
  have wider : 2*(p/2)*d≤p*d := Nat.mul_le_mul_right _ (by omega)
  have product := (Erdos142SubThreshold.pilot_lift hk (by omega : 0<p/2) d).trans (r_mono k wider)
  nlinarith only [Nat.mul_le_mul_left (rothNumberNat (p/2)) first,
    Nat.mul_le_mul_left (Fintype.card K) product]

/-- Despite exact encodability, no affine chart with cap fibers in this
range of dimensions retains a fixed proportion of the true interval maximum
when the number of tags grows. -/
theorem logarithmic_ceiling {p d s k : ℕ} [Fact p.Prime] [NeZero d] {K : Type*}
    [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (e : K ≃ₗ[ZMod p] (Fin s → ZMod p)) (hk : 3≤k)
    (large : 1024≤Real.log (p:ℝ)) (dim : (s:ℝ)≤Real.log p/1024)
    (B : Finset (ZMod d)) (f : ZMod d → K) (af : NormTags.AffineOnRows k B f)
    (fib : ∀ y, Folds.Free k (B.filter (fun x => f x=y))) :
    Real.exp (Real.log p/2)*B.card≤3*(r k (p*d):ℝ) := by
  classical
  obtain ⟨V,fV,sz⟩ := vector_cap p s
  let C := V.map e.symm.toEquiv.toEmbedding
  have memC (x : K) : x∈C ↔ e x∈V := by simp [C]
  have cap : ThreeAPFree (C : Set K) := by
    intro x hx y hy z hz eq
    apply e.injective
    exact fV ((memC x).mp hx) ((memC y).mp hy) ((memC z).mp hz) (by simpa using congrArg e eq)
  have result := retained_ceiling hk (Fact.out : p.Prime).two_le B f af fib C (zero_step hk cap)
  have qsize : Fintype.card K=p^s := by simpa [ZMod.card] using Fintype.card_congr e.toEquiv
  rw [qsize,show C.card=V.card by simp [C]] at result
  have paid := Nat.mul_le_mul_right (rothNumberNat (p/2)*B.card) sz
  have bound : rothNumberNat (p^s)*rothNumberNat (p/2)*B.card≤2^s*p^s*r k (p*d) := by
    nlinarith only [paid,Nat.mul_le_mul_left (2^s) result]
  have br : (rothNumberNat (p^s):ℝ)*rothNumberNat (p/2)*B.card≤
      (2:ℝ)^s*(p:ℝ)^s*r k (p*d) := by exact_mod_cast bound
  have lower := mul_le_mul_of_nonneg_right (logarithmic_sizes large dim).1 (Nat.cast_nonneg B.card)
  have pos : 0<(2:ℝ)^s*(p:ℝ)^s := by have := (Fact.out : p.Prime).pos; positivity
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [br,lower]

end Erdos142General.FieldPalette
