import Erdos142Result
import Erdos142CapTransfer

/-! The same planar block controls progression-free sets in every odd
prime field. The digit-histogram loss is polynomial in the dimension. -/

namespace Erdos142Torus

open Finset MeasureTheory

noncomputable def embedDigit {p : ℕ} [NeZero p] (off : ℝ) (x : ZMod p) : ℝ :=
  Int.fract (off + (x.val : ℝ)/p)

theorem embedDigit_coe {p : ℕ} [NeZero p] (off : ℝ) (x : ZMod p) :
    (embedDigit off x : UnitAddCircle) = (off : UnitAddCircle) + ZMod.toAddCircle x := by
  rw [embedDigit,AddCircle.coe_fract,AddCircle.coe_add,ZMod.toAddCircle_apply]

theorem embedDigit_mid {p : ℕ} [NeZero p] (off : ℝ) {x y z : ZMod p}
    (h : x+z=y+y) : ∃ i : ℤ, embedDigit off x + embedDigit off z = 2*embedDigit off y+i := by
  have he : ((embedDigit off x+embedDigit off z-(embedDigit off y+embedDigit off y) : ℝ) :
      UnitAddCircle)=0 := by
    simp only [AddCircle.coe_sub,AddCircle.coe_add,embedDigit_coe]
    rw [add_add_add_comm,← map_add, h, map_add]
    abel
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  simp only [zsmul_eq_mul,mul_one] at hj
  exact ⟨j,by linarith⟩

/-- In every odd prime field, some integer m at least the certified block
area times p² gives m^n points up to a polynomial factor in dimension 2n. -/
theorem finite_field_lower (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ m : ℕ, certifiedArea*(p:ℝ)^2 ≤ m ∧ ∀ n : ℕ,
      m^n ≤ (n+1)^m * addRothNumber (univ : Finset (Fin n → ZMod p × ZMod p)) := by
  classical
  let grid (x : ZMod p × ZMod p) : Point := ((x.1.val:ℝ)/p,(x.2.val:ℝ)/p)
  obtain ⟨b,hb⟩ := exists_offset (univ : Finset (ZMod p × ZMod p)) grid measurable_block block_unit
  let S := hitIndices univ grid Block b
  let pos (x : ZMod p × ZMod p) : Point := (embedDigit b.1 x.1,embedDigit b.2 x.2)
  have mem {x} (hx : x ∈ S) : pos x ∈ Block := (mem_filter.mp hx).2
  have inj (t : ℝ) : Function.Injective (embedDigit (p:=p) t) := by
    intro x y he
    have hh := congrArg (fun u : ℝ => (u : UnitAddCircle)) he
    simpa only [embedDigit_coe,add_right_inj,ZMod.toAddCircle_inj] using hh
  have injp : Function.Injective pos := by
    intro x y he
    exact Prod.ext (inj _ (congrArg Prod.fst he)) (inj _ (congrArg Prod.snd he))
  have ht : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact (Nat.not_le.mpr hp) (Nat.le_of_dvd (by decide) hd)
  have gap {x y z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (he : x+z=y+y)
      (hne : x ≠ y) : 2*blockWeight (pos y) < blockWeight (pos x)+blockWeight (pos z) := by
    obtain ⟨i,hi⟩ := embedDigit_mid b.1 (show x.1+z.1=y.1+y.1 from congrArg Prod.fst he)
    obtain ⟨j,hj⟩ := embedDigit_mid b.2 (show x.2+z.2=y.2+y.2 from congrArg Prod.snd he)
    have hb' := block_gap (mem hx) (mem hy) (mem hz) ⟨i,j,hi,hj⟩
    have diff : pos x ≠ pos z := by
      intro hh
      have hh' := injp hh
      subst z
      apply hne
      apply Prod.ext
      · apply mul_left_cancel₀ ht
        simpa [two_mul] using congrArg Prod.fst he
      · apply mul_left_cancel₀ ht
        simpa [two_mul] using congrArg Prod.snd he
    by_cases e₁ : (pos x).1=(pos z).1
    · have e₂ : (pos x).2 ≠ (pos z).2 := fun he' => diff (Prod.ext e₁ he')
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e₂), sq_nonneg ((pos x).1-(pos z).1)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e₁), sq_nonneg ((pos x).2-(pos z).2)]
  refine ⟨S.card, ?_, fun n => Erdos142CapTransfer.tensor_cap_bound S
    (fun x => blockWeight (pos x)) (fun _ hx _ hy _ hz => gap hx hy hz) n⟩
  calc
    certifiedArea*(p:ℝ)^2 ≤ volume.real Block*(p:ℝ)^2 :=
      mul_le_mul_of_nonneg_right block_volume_real_lower (sq_nonneg _)
    _ ≤ _ := by simpa only [S,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using hb

end Erdos142Torus
