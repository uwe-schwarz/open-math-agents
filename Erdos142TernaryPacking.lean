import Erdos142PerfectPeriods
import Erdos142BoxPacking

/-! A Boolean cube and all its translates inside a three-term cap
force an injective enlargement to ternary digits. -/
noncomputable section
namespace Erdos142TernaryPacking
open Finset Erdos142PerfectPeriods
open scoped Classical
variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

def value {n : ℕ} (h : I → G) (u : I → Fin n) : G := ∑ i,(u i).val • h i

private def evaluate (h : I → G) : (I → ℤ) →+ G where
  toFun z := ∑i,z i • h i
  map_zero' := by simp
  map_add' a b := by simp [add_zsmul,sum_add_distrib]

omit [DecidableEq G] in
/-- A cube inside a three-term cap can be enlarged by one digit on each
axis while keeping every base and every word distinct. -/
theorem ternary_injective {A B : Finset G} (h : I → G) (nz : ∀ i,h i≠0)
    (free : Free A) (hit : ∀ b∈B,∀ u : I → Fin 2, b+value h u∈A) :
    Function.Injective (fun z : B × (I → Fin 3) => (z.1:G)+value h z.2) := by
  classical
  have axes (i : I) : evaluate h (Pi.single i 1)≠0 := by
    simpa [evaluate,Pi.single_apply,ite_smul] using nz i
  have cap : Erdos142BoxPacking.Avoids 2 (↑A : Set G) := by
    intro x d walk
    exact free x d (by simpa using walk 0 (by decide))
      (by simpa using walk 1 (by decide))
      (by simpa [two_zsmul,add_assoc] using walk 2 (by decide))
  have box (b : G) (hb : b∈B) (z : I → ℤ) (inside : Erdos142BoxPacking.Inside 2 z) :
      b+evaluate h z ∈ A := by
    let u (i : I) : Fin 2 := ⟨(z i).toNat,by have := inside i; omega⟩
    have eq : value h u=evaluate h z := by
      apply sum_congr rfl
      intro i _
      change (z i).toNat • h i=z i • h i
      rw [← natCast_zsmul, Int.toNat_of_nonneg (inside i).1]
    rw [←eq]; exact hit b hb u
  have inj := Erdos142BoxPacking.injective (I:=I) (L:=2) (by decide)
    (evaluate h) axes (↑A) (↑B) cap box
  intro x y eq
  apply inj (a₁:=x) (a₂:=y)
  simpa only [evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul,value] using eq

omit [DecidableEq G] in
theorem packing [Fintype G] {A B : Finset G} (h : I → G) (nz : ∀ i,h i≠0)
    (free : Free A) (hit : ∀ b∈B,∀ u : I → Fin 2, b+value h u∈A) :
    B.card*3^Fintype.card I ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective _ (ternary_injective h nz free hit)

theorem subsets_packing [Fintype G] (A B H : Finset G) (nz : ∀ h∈H,h≠0)
    (free : Free A) (hit : ∀ b∈B, ∀ S⊆H,b+∑h∈S,h∈A) :
    B.card*3^H.card ≤ Fintype.card G := by
  classical
  have box (b) (hb : b∈B) (u : H → Fin 2) : b+value (fun i : H => (i:G)) u∈A := by
    let S := H.filter (fun g => ∃ hg : g∈H, (u ⟨g,hg⟩).val=1)
    have inS (i : H) : (i:G)∈S ↔ (u i).val=1 := by simp [S,i.property]
    have eq : value (fun i : H => (i:G)) u = ∑h∈S,h := by
      unfold value
      calc
        _ = ∑i : H, if (i:G)∈S then (i:G) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases e : (u i).val=1
          · simp [e,(inS i).mpr e]
          · have z : (u i).val=0 := by have := (u i).isLt; omega
            have ns : (i:G)∉S := fun hh=>e ((inS i).mp hh)
            simp [z,ns]
        _ = _ := by
          have conv := Finset.sum_coe_sort H (fun g : G => if g∈S then g else 0)
          change _ = ∑h∈S,h
          exact conv.trans (by rw [←sum_filter]; congr 1; ext x; simp [S])
    rw [eq]; exact hit b hb S (filter_subset ..)
  simpa using packing (fun i : H => (i:G)) (fun i=>nz i i.property) free box

theorem perfect [Fintype G] (A H : Finset G) (an : A.Nonempty) (free : Free A)
    (nz : ∀ g∈H,g≠0) (signs : ∀ g∈H,-g∉H) (cov : ∀ g∈H,Covers A g) :
    3^H.card*A.card ≤ 2^H.card*Fintype.card G := by
  obtain ⟨B,_,card,rep⟩ := decompose A H an free nz signs cov
  have p := subsets_packing A B H nz free (fun b hb S hS=>
    (rep _).mpr ⟨b,hb,S,hS,rfl⟩)
  rw [←card]; nlinarith only [Nat.mul_le_mul_left (2^H.card) p]

theorem robust [Fintype G] (A H : Finset G) (free : Free A)
    (nz : ∀ g∈H,g≠0) (signs : ∀ g∈H,-g∉H) (u : ℕ)
    (few : ∀ g∈H,(missed A g).card≤u) :
    3^H.card*A.card ≤ 2^H.card*Fintype.card G+
      3^H.card*(∑j∈range H.card,6^j)*u := by
  obtain ⟨B,hit,size⟩ := robust_cube A H free nz signs u few
  have p := subsets_packing A B H nz free hit
  nlinarith only [Nat.mul_le_mul_left (2^H.card) p,Nat.mul_le_mul_left (3^H.card) size]

end Erdos142TernaryPacking
