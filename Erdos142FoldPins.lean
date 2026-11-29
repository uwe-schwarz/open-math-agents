import Erdos142NormTags
import Erdos142CompletionLinks

/-! Determination of the affine coordinates of an occupied residue by
three-term progressions through two pins in other layers of an integer fold. -/
noncomputable section
namespace Erdos142General.FoldPins
open Finset NormTags

variable {d : ℕ} {K : Type*} [Field K]

private theorem chart_midpoint {B : Finset (ZMod d)} {f : ZMod d → K}
    (aff : AffineOnRows 3 B f) {a b c : ZMod d}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (eq : a+c=b+b) :
    f a+f c=f b+f b := by
  by_cases same : b=a
  · subst b
    have := add_left_cancel eq
    simp [this]
  have nz : b-a≠0 := sub_ne_zero.mpr same
  have last : a+2*(b-a)=c := by linear_combination -eq
  have middle : a+(b-a)=b := by abel
  have sites : ∀ (i : ℕ), i<3 → a+(i:ZMod d)*(b-a)∈B := by
    intro i hi
    interval_cases i
    · simpa using ha
    · simpa only [Nat.cast_one,one_mul,middle] using hb
    · simpa only [Nat.cast_ofNat,last] using hc
  obtain ⟨u,v,h⟩ := aff a (b-a) nz sites
  have e₀ := h 0 (by decide)
  have e₁ := h 1 (by decide)
  have e₂ := h 2 (by decide)
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,
    middle,Nat.cast_ofNat,last] at e₀ e₁ e₂
  rw [e₀,e₁,e₂]
  ring

/-- The residue can occupy any of the three roles. The completing integer
point and the original occupied point need only agree modulo the fold. -/
theorem recover {B : Finset (ZMod d)} {f g : ZMod d → K} (two : (2:K)≠0)
    (aff : AffineOnRows 3 B f) (agg : AffineOnRows 3 B g)
    {x y a b : ℤ} (layer : (y:ZMod d)=(x:ZMod d))
    (hx : (x:ZMod d)∈B) (ha : (a:ZMod d)∈B) (hb : (b:ZMod d)∈B)
    (ga : f a=g a) (gb : f b=g b) (edge : Erdos142CompletionLinks.Completes y a b) :
    f x=g x := by
  rcases edge with h|h|h
  · have e : (a:ZMod d)+b=(x:ZMod d)+x := by
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,two_mul,layer] using
        congrArg (fun v : ℤ => (v:ZMod d)) h
    have ef := chart_midpoint aff ha hx hb e
    have eg := chart_midpoint agg ha hx hb e
    rw [ga,gb,eg] at ef
    apply (mul_left_cancel₀ two)
    simpa only [two_mul] using ef.symm
  · have e : (x:ZMod d)+b=(a:ZMod d)+a := by
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,two_mul,layer] using
        congrArg (fun v : ℤ => (v:ZMod d)) h
    have ef := chart_midpoint aff hx ha hb e
    have eg := chart_midpoint agg hx ha hb e
    rw [ga,gb,←eg] at ef
    exact add_right_cancel ef
  · have e : (x:ZMod d)+a=(b:ZMod d)+b := by
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,two_mul,layer] using
        congrArg (fun v : ℤ => (v:ZMod d)) h
    have ef := chart_midpoint aff hx hb ha e
    have eg := chart_midpoint agg hx hb ha e
    rw [ga,gb,←eg] at ef
    exact add_right_cancel ef

/-- An integer representative of this residue is known to complete a
progression with two pins. -/
def witnessed (P : Finset (ZMod d)) (x : ZMod d) : Prop :=
  ∃ y a b : ℤ, (y:ZMod d)=x ∧ (a:ZMod d)∈P ∧ (b:ZMod d)∈P ∧
    Erdos142CompletionLinks.Completes y a b

/-- Counts distinct restrictions to the occupied domain. Values of globally
defined charts off that domain need never be guessed. -/
theorem family_bound [Fintype K] (two : (2:K)≠0) (B P : Finset (ZMod d))
    (V : Finset (ZMod d → K)) (sub : P⊆B)
    (covered : ∀ x∈B, x∈P ∨ witnessed P x)
    (valid : ∀ f∈V, AffineOnRows 3 B f)
    (separates : ∀ f∈V, ∀ g∈V, (∀ x∈B, f x=g x) → f=g) :
    V.card ≤ Fintype.card K ^ P.card := by
  classical
  let evalPins (f : V) : P → K := fun x => f.val x.val
  have injective : Function.Injective evalPins := by
    intro f g eq
    have agree (z : ZMod d) (hz : z∈P) : f.val z=g.val z :=
      congrFun eq ⟨z,hz⟩
    apply Subtype.ext
    apply separates _ f.property _ g.property
    intro z hz
    rcases covered z hz with pin|⟨y,a,b,hy,ha,hb,edge⟩
    · exact agree z pin
    · subst z
      exact recover two (valid _ f.property) (valid _ g.property)
        (x:=y) rfl hz (sub ha) (sub hb) (agree _ ha) (agree _ hb) edge
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective evalPins injective

/-- Across offsets injective in the chosen parameter, at most |D| alternate
layers per source can land in the uncovered host D. -/
theorem layers_budget {ι κ : Type*} [DecidableEq ι] (A D : Finset ι)
    (M : Finset κ) (alt : ι → κ → ι) (inj : ∀ x∈A, Set.InjOn (alt x) (↑M)) :
    (∑ e∈M, (A.filter (fun x => alt x e ∈ D)).card) ≤ A.card*D.card := by
  classical
  have each (x : ι) (hx : x∈A) : (M.filter (fun e => alt x e∈D)).card ≤ D.card := by
    let W := M.filter (fun e => alt x e∈D)
    have wi : Set.InjOn (alt x) (↑W) :=
      (inj x hx).mono (fun _ h => (mem_filter.mp h).1)
    calc
      W.card = (W.image (alt x)).card := (card_image_of_injOn wi).symm
      _ ≤ D.card := card_le_card (by
        intro y hy
        obtain ⟨e,he,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp he).2)
  calc
    _ = ∑ x∈A, (M.filter (fun e => alt x e∈D)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _∈A, D.card := sum_le_sum each
    _ = _ := by simp

end Erdos142General.FoldPins
