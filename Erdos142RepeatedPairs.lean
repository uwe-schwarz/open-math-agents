import Erdos142DyadicOrbit
import Erdos142ColoredPairCover

/-! A deterministic repeated colored-pair cover. Above a base cyclic group
we take successive twofold lifts. A separate base column reads each bit of
the lift, so a pair in the same fiber is separated on every simultaneous
translation into one suitable column. -/
noncomputable section
namespace Erdos142RepeatedPairs
open Finset Erdos142DyadicOrbit
open scoped Classical

/-- The modulus after s successive twofold lifts of the base modulus n. -/
@[reducible] def tower (n : ℕ) : ℕ→ℕ
  | 0 => n
  | s+1 => 2*tower n s

theorem tower_eq (n s : ℕ) : tower n s=2^s*n := by
  induction s with
  | zero => simp [tower]
  | succ s ih => rw [tower,ih,pow_succ']; ring

instance tower_nonzero (n s : ℕ) [NeZero n] : NeZero (tower n s) where
  out := by rw [tower_eq]; exact Nat.mul_ne_zero (by positivity) (NeZero.ne n)

/-- Reduction to the bottom of the tower. -/
def base (n : ℕ) : (s:ℕ)→ ZMod (tower n s)→+*ZMod n
  | 0 => RingHom.id _
  | s+1 => (base n s).comp proj

/-- Bit j of the s-bit fiber label; j≥s returns false. -/
def bit (n : ℕ) : (s:ℕ)→ℕ→ZMod (tower n s)→Bool
  | 0, _, _ => false
  | s+1, j, x => if j=s then sign x else bit n s j (proj x)

private theorem bit_witness (n : ℕ) [NeZero n] (s : ℕ) (a b : ZMod (tower n s))
    (ne : a≠b) (eq : base n s a=base n s b) :
    ∃ j<s, ∀t:ZMod (tower n s),bit n s j (a+t)≠bit n s j (b+t) := by
  induction s with
  | zero => exact (ne eq).elim
  | succ s ih =>
    let a' : ZMod (tower n s) := proj a
    let b' : ZMod (tower n s) := proj b
    by_cases low : a'=b'
    · refine ⟨s,Nat.lt_succ_self _,fun t h=>ne ?_⟩
      have same : proj (a+t)=proj (b+t) := by rw [map_add,map_add]; exact congrArg (·+proj t) low
      have signs : sign (a+t)=sign (b+t) := by simpa only [bit,eq_self,ite_true] using h
      apply add_right_cancel (b:=t)
      apply ZMod.val_injective
      rw [split_val (a+t),split_val (b+t),same,signs]
    · obtain ⟨j,hj,sep⟩ := ih a' b' low eq
      refine ⟨j,by omega,fun t h => sep (proj t) ?_⟩
      simpa only [bit,ite_eq_right hj.ne,map_add,a',b'] using h

theorem base_surjective (n s : ℕ) [NeZero n] : Function.Surjective (base n s) := by
  intro a
  exact ⟨(a.val:ZMod (tower n s)),by rw [map_natCast,ZMod.natCast_zmod_val]⟩

def fiber (n s : ℕ) [NeZero n] (u : ZMod n) : Finset (ZMod (tower n s)) := univ.filter (fun x=>base n s x=u)

@[simp] theorem mem_fiber {n s : ℕ} [NeZero n] {x : ZMod (tower n s)} {u : ZMod n} :
    x∈fiber n s u ↔ base n s x=u := by simp [fiber]

/-- Every bottom residue has exactly one lift for each s-bit label. -/
theorem fiber_card (n s : ℕ) [NeZero n] (u:ZMod n) : (fiber n s u).card=2^s := by
  have cmp (v w : ZMod n) : (fiber n s v).card≤(fiber n s w).card := by
    obtain ⟨t,ht⟩ := base_surjective n s (w-v)
    have sub : (fiber n s v).image (·+t)⊆fiber n s w := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [mem_fiber,map_add,mem_fiber.mp hx,ht]
      abel
    simpa only [card_image_of_injective _ (add_left_injective t)] using card_le_card sub
  have eq (v : ZMod n) : (fiber n s v).card=(fiber n s u).card := le_antisymm (cmp ..) (cmp ..)
  have all := card_eq_sum_card_fiberwise (s:=(univ:Finset (ZMod (tower n s))))
    (t:=(univ:Finset (ZMod n))) (f:=base n s) (fun _ _=>mem_univ _)
  have match_card (v : ZMod n) : (univ.filter (fun x=>base n s x=v)).card=(fiber n s v).card := by
    rfl
  simp_rw [match_card] at all
  simp only [card_univ,ZMod.card,eq,sum_const,nsmul_eq_mul,tower_eq] at all
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (by simpa [Nat.mul_comm] using all.symm)

structure Cover (n s : ℕ) [NeZero n] where
  sites : Finset (ZMod (tower n s))
  columns : Finset (ZMod n)
  complete : ∀x, x∈sites ↔ base n s x∈columns
  color : ZMod (tower n s)→Fin 2×Bool
  witness : ∀a b:ZMod (tower n s),a≠b → ∃u:ZMod n,∀t∈fiber n s u,
    a+t∈sites ∧ b+t∈sites ∧ color (a+t)≠color (b+t)

/-- All 2^s shifts in one fiber distinguish each given pair. -/
theorem lift {n s : ℕ} [NeZero n] (room : s≤n) (K : Erdos142ColoredPairCover.Cover n) :
    ∃ C : Cover n s, C.sites.card≤2^s*(K.sites.card+s) := by
  let anchors := (range s).image (fun i:ℕ=>(i:ZMod n))
  let cols := K.sites ∪ anchors
  let active := cols.biUnion (fiber n s)
  let color (x:ZMod (tower n s)) := (K.color (base n s x),bit n s (base n s x).val x)
  have mem (x : ZMod (tower n s)) : x∈active ↔ base n s x∈cols := by
    simp [active]
  have hits (a b:ZMod (tower n s)) (ne:a≠b) : ∃u:ZMod n,∀t∈fiber n s u,
      a+t∈active ∧ b+t∈active ∧ color (a+t)≠color (b+t) := by
    by_cases eq : base n s a=base n s b
    · obtain ⟨j,hj,sep⟩ := bit_witness n s a b ne eq
      refine ⟨(j:ZMod n)-base n s a,fun t ht=>?_⟩
      have aa : base n s (a+t)=(j:ZMod n) := by rw [map_add,mem_fiber.mp ht]; abel
      have bb : base n s (b+t)=(j:ZMod n) := by rwa [map_add,←eq,←map_add]
      have anchor : (j:ZMod n)∈cols := mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hj))
      refine ⟨(mem _).mpr (aa ▸ anchor),(mem _).mpr (bb ▸ anchor),?_⟩
      intro h
      have bh := congrArg Prod.snd h
      dsimp only [color] at bh
      rw [aa,bb,ZMod.val_natCast_of_lt (lt_of_lt_of_le hj room)] at bh
      exact sep t bh
    · obtain ⟨u,ha,hb,sep⟩ := K.covers (base n s a) (base n s b) eq
      refine ⟨u,fun t ht=>?_⟩
      have aa : base n s (a+t)∈K.sites := by simpa only [map_add,mem_fiber.mp ht] using ha
      have bb : base n s (b+t)∈K.sites := by simpa only [map_add,mem_fiber.mp ht] using hb
      refine ⟨(mem _).mpr (mem_union_left _ aa),(mem _).mpr (mem_union_left _ bb),?_⟩
      intro h
      exact sep (by simpa only [color,map_add,mem_fiber.mp ht] using congrArg Prod.fst h)
  refine ⟨⟨active,cols,mem,color,hits⟩,?_⟩
  calc
    _ ≤ ∑u∈cols,(fiber n s u).card := card_biUnion_le
    _ = 2^s*cols.card := by simp [fiber_card,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_union_le .. |>.trans
      (Nat.add_le_add_left (card_image_le.trans_eq (card_range _)) _))

end Erdos142RepeatedPairs
