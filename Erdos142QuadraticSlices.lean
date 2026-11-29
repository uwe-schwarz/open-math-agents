import Erdos142QuadraticAtomResult

/-! Restriction to a fixed number of low digits removes the ambient dimension from the
minimum alphabet size in the relative progression-free bound on a quadratic atom. -/

noncomputable section
namespace Erdos142QuadraticAtoms
open Finset Erdos142General Erdos142DigitLines

variable {q d : ℕ} [Fact q.Prime]

private def lowDigits : (Fin d → ZMod q) →ₗ[ZMod q] (Fin (d+1) → ZMod q) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i
    induction i using Fin.lastCases <;> simp [Pi.add_apply]
  map_smul' c x := by
    funext i
    induction i using Fin.lastCases <;> simp [Pi.smul_apply]

private theorem snoc_decompose (x : Fin d → ZMod q) (z : ZMod q) :
    Fin.snoc x z = lowDigits x + Fin.snoc (0 : Fin d → ZMod q) z := by
  funext i
  induction i using Fin.lastCases <;> simp [lowDigits, Pi.add_apply]

omit [Fact q.Prime] in
theorem digit_snoc (x : Fin d → ZMod q) (z : ZMod q) :
    digit (Fin.snoc x z) = digit x + z.val*q^d := by
  simp only [digit, Behrend.map_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

theorem card_snoc (p : (Fin (d+1) → ZMod q) → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ z : ZMod q, (univ.filter (fun x : Fin d → ZMod q => p (Fin.snoc x z))).card := by
  classical
  simp only [Finset.card_filter]
  let e := Fin.snocEquiv (fun _ : Fin (d+1) => ZMod q)
  rw [← Fintype.sum_equiv e (fun x => if p (e x) then 1 else 0) (fun x => if p x then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type]
  rfl

def UniformAt (q d r k a b : ℕ) [Fact q.Prime] : Prop :=
  ∀ (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin d → ZMod q))
    (L : Fin r → (Fin d → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (A : Finset ℕ), APFree k A →
      a * ((atom B L c).filter (fun x => digit x ∈ A)).card ≤ b * (atom B L c).card

theorem uniform_succ {r k a b : ℕ} (low : UniformAt q d r k a b) :
    UniformAt q (d+1) r k a b := by
  classical
  intro B L c A hf
  have slice (z : ZMod q) :
      a * (univ.filter (fun x : Fin d → ZMod q => InAtom B L c (Fin.snoc x z) ∧ digit (Fin.snoc x z) ∈ A)).card ≤
      b * (univ.filter (fun x : Fin d → ZMod q => InAtom B L c (Fin.snoc x z))).card := by
    let E := lowDigits (q := q) (d := d)
    let v : Fin (d+1) → ZMod q := Fin.snoc (0 : Fin d → ZMod q) z
    let B' i := (B i).compl₁₂ E E
    let L' i := (B i v + (B i).flip v + L i).comp E
    let c' i := c i - B i v v - L i v
    let shift := z.val*q^d
    let A' := (univ.image (@digit q d)).filter (fun n => n+shift∈A)
    have free : APFree k A' := by
      intro s h terms
      apply hf (s+shift) h
      intro j hj
      simpa only [add_right_comm s shift] using (mem_filter.mp (terms j hj)).2
    have ha (x : Fin d → ZMod q) : digit x ∈ A' ↔ digit (Fin.snoc x z) ∈ A := by
      simp [A', digit_snoc, shift, mem_image_of_mem _ (mem_univ x)]
    have hr (x : Fin d → ZMod q) : InAtom B' L' c' x ↔ InAtom B L c (Fin.snoc x z) := by
      rw [snoc_decompose]
      unfold InAtom
      apply forall_congr'
      intro i
      change B i (E x) (E x) + ((B i v) (E x) + (B i (E x)) v + L i (E x)) = c i - B i v v - L i v ↔
        B i (E x+v) (E x+v) + L i (E x+v) = c i
      simp only [map_add, LinearMap.add_apply]
      constructor <;> intro h <;> linear_combination h
    have leftEq : (atom B' L' c').filter (fun x => digit x∈A') =
        univ.filter (fun x => InAtom B L c (Fin.snoc x z) ∧ digit (Fin.snoc x z) ∈ A) := by
      ext x
      simp [atom, hr, ha]
    have rightEq : atom B' L' c' = univ.filter (fun x => InAtom B L c (Fin.snoc x z)) := by
      ext x
      simp [atom, hr]
    have h := low B' L' c' A' free
    rw [leftEq, rightEq] at h
    exact h
  have sum := Finset.sum_le_sum (s := univ) (fun z _ => slice z)
  simp only [←Finset.mul_sum] at sum
  rw [←card_snoc (fun x => InAtom B L c x ∧ digit x ∈ A), ←card_snoc (InAtom B L c)] at sum
  simpa only [atom, Finset.filter_filter] using sum

/-- The lower bound on the prime alphabet depends only on the number of active low digits.
All remaining digits may range freely subject to the original quadratic constraints. -/
theorem integer_atom_sliced_at_scale {D r k M : ℕ} (K : ℕ)
    (B : Fin r → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
    (L : Fin r → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin r → ZMod q)
    (hd : 4*(r+1)^2 ≤ d) (hdD : d ≤ D) (hq : (2*d*M*K)^(3*(r+1)) ≤ q)
    (hM : 0<M) (hK : 0<K) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    K*M*((atom B L c).filter (fun x => digit x∈A)).card ≤
      (K+1)*Erdos142General.r k M*(atom B L c).card := by
  have run : UniformAt q D r k (K*M) ((K+1)*Erdos142General.r k M) := by
    clear B L c
    induction D, hdD using Nat.le_induction with
    | base =>
      intro B L c A hA
      exact integer_atom_at_scale K B L c hd hq hM hK hk hA
    | succ n hn ih => exact uniform_succ ih
  exact run B L c A hf

end Erdos142QuadraticAtoms
