import Erdos142PairPacking
import Erdos142ColoredPairCover
import Erdos142OrbitGuard

/-! A guarded pair cover imposes an orbit of prime order at a cost whose
logarithm is O(sqrt(h) log(h)). -/
noncomputable section
namespace Erdos142PrimePairGuard
open Finset Erdos142General Erdos142General.Folds Erdos142PairPacking
open scoped Classical

private theorem palette : ∃ψ : Fin 2→ℂ, ∃δ:ℝ, 0<δ ∧ (∀i, ‖ψ i‖=1) ∧
    ∀i j l, i≠j → 4*δ<‖ψ l-ψ j*ψ j/ψ i‖ := by
  obtain ⟨φ,δ,dp,unit,gap⟩ := Erdos142ColoredPacking.palette
  let t (i : Fin 2) : Fin 64 := ⟨i.val,i.isLt.trans (by decide)⟩
  let ψ := fun i => φ (t i)
  refine ⟨ψ,δ,dp,fun i => unit _,?_⟩
  intro i j l diff
  have ne : t i≠t j := fun eq => diff (Fin.ext (congrArg (fun a:Fin 64 => a.val) eq))
  have b := gap (t i) (t j) (t l) (fun h => ne h.1)
  have nz : ψ i≠0 := by intro z; have u := unit (t i); change ‖ψ i‖=1 at u; rw [z,norm_zero] at u; norm_num at u
  have eq : ψ i*ψ l-ψ j*ψ j=ψ i*(ψ l-ψ j*ψ j/ψ i) := by field_simp [nz]
  change 8*δ<‖ψ i*ψ l-ψ j*ψ j‖ at b
  rw [eq,norm_mul,show ‖ψ i‖=1 from unit _,one_mul] at b
  linarith

/-- Uniform in k. The orbit order and field characteristic appear only
in integer inequalities. No symmetry is assumed of the interval source. -/
theorem invariant : ∃D : ℕ, 0<D ∧ ∀ {p h k : ℕ} [Fact p.Prime], h.Prime →
    64≤h → 3≤k → ∀g:ZMod p, IsPrimitiveRoot g h → (D*h^4)^h<p →
    ∃d:ℕ, d^2≤16*h ∧ ∃A:Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2)≤2*(D*h^3)^d*A.card := by
  obtain ⟨ψ,δ,dp,unit,gap⟩ := palette
  obtain ⟨b,big⟩ := exists_nat_gt (1/δ+384)
  have br : (384:ℝ)<b := by linarith [one_div_pos.mpr dp]
  have bn : 384<b := by exact_mod_cast br
  let D := 8*b^2
  have dn : 0<D := by dsimp [D]; positivity
  refine ⟨D,dn,?_⟩
  intro p h k inst hh hi hk g pg admissible
  letI : NeZero h := ⟨hh.ne_zero⟩
  let M := 64*h
  let K := D*h^3
  let ρ : ℝ := 1/((b:ℝ)*h)
  have hr : (0:ℝ)<h := by exact_mod_cast hh.pos
  have bpos : (0:ℝ)<b := by linarith
  have rp : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨C,card⟩ := Erdos142ColoredPairCover.cover_card_squared (h:=h) (by omega)
  have room : C.sites.card+1<h := by
    by_contra! ge
    have hh2 : h≤C.sites.card+1 := by omega
    have e := Nat.pow_le_pow_left hh2 2
    have ch := card_le_univ C.sites
    simp only [ZMod.card] at ch
    nlinarith only [e,card,ch,hi,Nat.mul_le_mul_left h hi]
  have bound : ((h-1)*K)^(h-1)<p := by
    have a := Nat.mul_le_mul_right K (Nat.sub_le h 1)
    have a' : (h-1)*K≤D*h^4 := by convert a using 1 <;> dsimp [K] <;> ring
    exact ((Nat.pow_le_pow_left a' _).trans (Nat.pow_le_pow_right
      (Nat.mul_pos dn (pow_pos hh.pos 4)) (Nat.sub_le h 1))).trans_lt admissible
  have mp : 0<M := Nat.mul_pos (by decide) hh.pos
  have mk : M≤K := by
    have h3 := Nat.pow_le_pow_right hh.pos (by decide : 1≤3)
    rw [pow_one] at h3
    have bd : 64≤D := by dsimp [D]; nlinarith only [bn,sq_nonneg (b:ℤ)]
    exact Nat.mul_le_mul bd h3
  let θ (i:C.sites) := ψ (C.color i.val)
  have size : 8*(C.sites.card:ℝ)≤(K:ℝ)*ρ^2 := by
    have eq : (K:ℝ)*ρ^2=8*h := by dsimp [K,D,ρ]; push_cast; field_simp
    rw [eq]
    exact_mod_cast Nat.mul_le_mul_left 8 (by omega : C.sites.card≤h)
  have fee : 16*h*(forbidden ψ).card≤M := by
    have e : (forbidden ψ).card≤4 := by simpa using forbidden_size ψ
    dsimp [M]; nlinarith only [Nat.mul_le_mul_left (16*h) e]
  obtain ⟨G,weight,ph⟩ := Erdos142OrbitGuard.prime_guarded hh pg C.sites θ (forbidden ψ)
    (fun _ => unit _) (forbidden_unit unit) room bound rp mp mk size fee
  have rsmall : ρ≤δ := by
    have a : 1<(b:ℝ)*δ := (div_lt_iff₀ dp).mp (by linarith : 1/δ<(b:ℝ))
    have hone : (1:ℝ)≤h := by exact_mod_cast hh.pos
    apply (div_le_iff₀ (mul_pos bpos hr)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hone (mul_nonneg bpos.le dp.le),a]
  have forbiddenW : 3*ρ≤1/(2*(M:ℝ)) := by
    dsimp [ρ,M]
    push_cast
    have d : (0:ℝ)<128*h := by positivity
    have b : (0:ℝ)<(b:ℝ)*h := mul_pos bpos hr
    field_simp
    nlinarith only [br]
  obtain ⟨A,free,stable,res⟩ := Erdos142PairPacking.pack hh.one_lt hk g pg C.sites C.color C.covers ψ unit ρ
    (fun i j l neq => (mul_le_mul_of_nonneg_left rsmall (by norm_num)).trans_lt (gap i j l neq)) G
    (fun x hx a ha => (ph x hx).1 ⟨a,ha⟩)
    (fun x hx a ha z hz => forbiddenW.trans_lt ((ph x hx).2 a ha z hz))
  refine ⟨C.sites.card,card,A,free,stable,?_⟩
  have posp := (Fact.out : p.Prime).pos
  apply Nat.le_of_mul_le_mul_left (c:=p) _ posp
  calc
    p*(h*r k (p/2)) ≤ (2*K^C.sites.card*G.card)*(h*r k (p/2)) := Nat.mul_le_mul_right _ weight
    _ = (2*K^C.sites.card)*(h*r k (p/2)*G.card) := by ring
    _ ≤ (2*K^C.sites.card)*(p*A.card) := Nat.mul_le_mul_left _ res
    _ = _ := by dsimp [K]; ring

end Erdos142PrimePairGuard
