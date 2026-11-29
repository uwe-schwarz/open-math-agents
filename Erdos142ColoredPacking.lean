import Erdos142PrimeOrbits
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A bounded palette of phases lets one pack exactly symmetric copies
with a fixed number of choices per frequency. -/
noncomputable section
namespace Erdos142ColoredPacking
open Finset Erdos142General Erdos142General.Folds Erdos142PrimeOrbits
open scoped Classical

private theorem positive_floor {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι→ℝ) (pos : ∀ i, 0<v i) :
    ∃δ:ℝ, 0<δ ∧ ∀i, 8*δ<v i := by
  obtain ⟨i,_,le⟩ := univ.exists_min_image v univ_nonempty
  exact ⟨v i/9,div_pos (pos i) (by norm_num),fun j => by linarith [pos i,le j (mem_univ _)]⟩

/-- A fixed finite palette separates every mixed midpoint relation by a
positive amount on the unit circle. -/
theorem palette : ∃ ψ : Fin 64 → ℂ, ∃ δ : ℝ, 0<δ ∧ (∀ i, ‖ψ i‖=1) ∧
    ∀ i j l, ¬(i=j ∧ l=j) → 8*δ<‖ψ i*ψ l-ψ j*ψ j‖ := by
  let Q := 2^64-1
  letI : NeZero Q := ⟨by decide⟩
  let ψ (i : Fin 64) := ZMod.stdAddChar ((2:ZMod Q)^i.val)
  let good (t : Fin 64 × Fin 64 × Fin 64) := t.1=t.2.1 ∧ t.2.2=t.2.1
  let gap (t : Fin 64 × Fin 64 × Fin 64) := ‖ψ t.1*ψ t.2.2-ψ t.2.1*ψ t.2.1‖
  have pos (t) (ht : ¬good t) : 0<gap t := by
    apply norm_pos_iff.mpr
    intro h
    have eq := sub_eq_zero.mp h
    dsimp [ψ] at eq
    rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul] at eq
    obtain ⟨a,b⟩ := OrbitCaps.mersenne_separates (d:=64) (by decide) _ t.1.isLt
      _ t.2.1.isLt _ t.2.2.isLt (ZMod.injective_stdAddChar eq)
    exact ht ⟨Fin.ext a,Fin.ext b⟩
  obtain ⟨δ,dp,sm⟩ := positive_floor (fun t => if good t then 1 else gap t) (fun t => by
    split_ifs with ht
    · norm_num
    · exact pos t ht)
  refine ⟨ψ,δ,dp,fun i => AddChar.norm_apply ..,?_⟩
  intro i j l neq
  have b := sm (i,j,l)
  simpa only [if_neg (show ¬good (i,j,l) from neq)] using b

variable {p : ℕ} [Fact p.Prime]

private theorem small_phase {j M : ℕ} (mp : 0<M) (hj : j≤p/M) :
    ‖ZMod.stdAddChar (j:ZMod p)-1‖≤2*Real.pi/(M:ℝ) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have prod : (j:ℝ)*M≤p := by exact_mod_cast (Nat.le_div_iff_mul_le mp).mp hj
  have eq : ZMod.stdAddChar (j:ZMod p)=Complex.exp (Complex.I*((2*Real.pi*j/p:ℝ):ℂ)) := by
    have h := ZMod.stdAddChar_coe (N:=p) (j:ℤ)
    push_cast at h ⊢
    rw [h]
    congr 1
    ring
  rw [eq]
  have b := @Real.norm_exp_I_mul_ofReal_sub_one_le (2*Real.pi*j/p)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at b
  apply b.trans
  rw [div_le_div_iff₀ pp mr]
  nlinarith only [mul_le_mul_of_nonneg_left prod (by positivity : 0≤2*Real.pi)]

private theorem product_error {a b u v : ℂ} (hb : ‖b‖=1) (hu : ‖u‖=1) :
    ‖a*b-u*v‖≤‖a-u‖+‖b-v‖ := by
  rw [show a*b-u*v=(a-u)*b+u*(b-v) by ring]
  exact (norm_add_le ..).trans_eq (by rw [norm_mul,norm_mul,hb,hu,mul_one,one_mul])

/-- A single translation meets all prescribed phase cells. If every mixed
triple of labels can be rotated into three separated cells, the number of
bins per frequency is independent of the number of labels. -/
theorem pack_cells {k M : ℕ} (hk : 3≤k) (mp : 0<M) {δ : ℝ} (step : 2*Real.pi/(M:ℝ)≤δ)
    (T L : Finset (ZMod p)) (f : L→ℂ) (unit : ∀u, ‖f u‖=1)
    (units : ∀t:T,t.val≠0)
    (approx : ∀θ:L→ℂ, (∀u, ‖θ u‖=1) → ∃v:ZMod p, ∀u:L, ‖ZMod.stdAddChar (u.val*v)-θ u‖≤δ)
    (cover : ∀i j l:T, ¬(i=j ∧ l=j) → ∃γ:ZMod p,
      ∃hi:γ*i.val∈L, ∃hj:γ*j.val∈L, ∃hl:γ*l.val∈L,
      8*δ<‖f ⟨_,hi⟩*f ⟨_,hl⟩-f ⟨_,hj⟩*f ⟨_,hj⟩‖) :
    ∃A : Finset (ZMod p), Free k A ∧ T.card*r k (p/2)≤M^L.card*A.card ∧
      (∀u : ZMod p, u≠0 → (∀t∈T,u*t∈T) → A.image (u*·)=A) ∧
      ∀x∈A, ∃t:T, ∀γ:ZMod p, ∀ mem:γ*t.val∈L, ‖ZMod.stdAddChar (γ*x)-f ⟨_,mem⟩‖≤2*δ := by
  let W := p/M+1
  have wide : p≤M*W := by
    have := Nat.mod_add_div p M
    have := Nat.mod_lt p mp
    change _≤M*(p/M+1)
    rw [Nat.mul_add,Nat.mul_one]; omega
  obtain ⟨S,free,size⟩ := OrbitCaps.interval_fiber (k:=k) (by omega) (Fact.out : p.Prime).pos
  obtain ⟨B,sub,count,base,loc⟩ := bins L S mp (Nat.succ_pos _) wide
  let c (u:L) := ZMod.stdAddChar ((base u:ℕ):ZMod p)
  have cn (u:L) : ‖c u‖=1 := AddChar.norm_apply ..
  have cz (u:L) : c u≠0 := by intro e; have := cn u; rw [e,norm_zero] at this; norm_num at this
  obtain ⟨v,hit⟩ := approx (fun u => f u/c u) (fun u => by rw [norm_div,unit,cn,div_one])
  have cell (u:L) (x:ZMod p) (hx:x∈B) : ‖ZMod.stdAddChar (u.val*(v+x))-f u‖≤2*δ := by
    obtain ⟨j,hj,eq⟩ := loc u x hx
    let a := ZMod.stdAddChar (u.val*v)
    let b := ZMod.stdAddChar (j:ZMod p)
    have ac : ‖a*c u-f u‖≤δ := by
      have e : a*c u-f u=(a-f u/c u)*c u := by field_simp [cz]
      rw [e,norm_mul,cn,mul_one]
      exact hit u
    have b1 : ‖b-1‖≤δ := (small_phase mp (by dsimp [W] at hj; omega : j≤p/M)).trans step
    have an : ‖a*c u‖=1 := by rw [norm_mul,cn,AddChar.norm_apply,mul_one]
    rw [mul_add,eq,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    change ‖a*(c u*b)-f u‖≤_
    have rewrite : a*(c u*b)-f u=a*c u*(b-1)+(a*c u-f u) := by ring
    rw [rewrite]
    have tri := norm_add_le (a*c u*(b-1)) (a*c u-f u)
    rw [norm_mul,an,one_mul] at tri
    linarith
  have same (i j l:T) (x:ZMod p) (hx:x∈B) (y:ZMod p) (hy:y∈B) (z:ZMod p) (hz:z∈B)
      (rel:i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y)) : i=j ∧ l=j := by
    by_contra mix
    obtain ⟨γ,hi,hj,hl,gap⟩ := cover i j l mix
    let u : L := ⟨_,hi⟩
    let w : L := ⟨_,hj⟩
    let s : L := ⟨_,hl⟩
    let phase (a:L) (b:ZMod p) := ZMod.stdAddChar (a.val*(v+b))
    have eq : phase u x*phase s z=phase w y*phase w y := by
      dsimp [phase]
      rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
      apply congrArg ZMod.stdAddChar
      dsimp [u,w,s]
      linear_combination γ*rel
    have dist (a b:L) (x:ZMod p) (hx:x∈B) (y:ZMod p) (hy:y∈B) :
        ‖phase a x*phase b y-f a*f b‖≤4*δ := by
      have e := product_error (a:=phase a x) (v:=f b) (show ‖phase b y‖=1 from AddChar.norm_apply ..) (unit a)
      linarith only [e,cell a x hx,cell b y hy]
    have bound := norm_sub_le_norm_sub_add_norm_sub (f u*f s) (phase u x*phase s z) (f w*f w)
    rw [eq] at bound
    have d := dist u s x hx z hz
    rw [eq,norm_sub_rev (phase w y*phase w y) (f u*f s)] at d
    change 8*δ<‖f u*f s-f w*f w‖ at gap
    linarith [dist w w y hy y hy]
  obtain ⟨A,af,ac,st,img⟩ := unite_image hk T B v units (fun a d t => free a d (fun i hi => sub (t i hi))) same
  have coverA (x:ZMod p) (hx:x∈A) : ∃t:T, ∀γ:ZMod p, ∀ mem:γ*t.val∈L,
      ‖ZMod.stdAddChar (γ*x)-f ⟨_,mem⟩‖≤2*δ := by
    rw [img] at hx
    obtain ⟨⟨t,b⟩,tb,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hb⟩ := mem_product.mp tb
    refine ⟨⟨t,ht⟩,fun γ hm => ?_⟩
    simpa only [mul_assoc] using cell ⟨γ*t,hm⟩ b hb
  refine ⟨A,af,?_,st,coverA⟩
  rw [←size,ac]
  calc
    _ ≤ T.card*(M^L.card*B.card) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

theorem pack {k M : ℕ} (hk : 3≤k) (mp : 0<M) {δ : ℝ} (step : 2*Real.pi/(M:ℝ)≤δ)
    (T L : Finset (ZMod p)) (f : L→ℂ) (unit : ∀u, ‖f u‖=1)
    (units : ∀t:T,t.val≠0)
    (approx : ∀θ:L→ℂ, (∀u, ‖θ u‖=1) → ∃v:ZMod p, ∀u:L, ‖ZMod.stdAddChar (u.val*v)-θ u‖≤δ)
    (cover : ∀i j l:T, ¬(i=j ∧ l=j) → ∃γ:ZMod p,
      ∃hi:γ*i.val∈L, ∃hj:γ*j.val∈L, ∃hl:γ*l.val∈L,
      8*δ<‖f ⟨_,hi⟩*f ⟨_,hl⟩-f ⟨_,hj⟩*f ⟨_,hj⟩‖) :
    ∃A : Finset (ZMod p), Free k A ∧ T.card*r k (p/2)≤M^L.card*A.card ∧
      ∀u : ZMod p, u≠0 → (∀t∈T,u*t∈T) → A.image (u*·)=A := by
  obtain ⟨A,af,sz,st,_⟩ := pack_cells hk mp step T L f unit units approx cover
  exact ⟨A,af,sz,st⟩

end Erdos142ColoredPacking
