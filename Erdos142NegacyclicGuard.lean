import Erdos142GuardVolume
import Erdos142PairPacking
import Erdos142ColoredPairCover

/-! A square-root-sized active palette, with sparse exclusions on the other
digits, gives an improved cardinality transfer at negacyclic moduli. -/
noncomputable section
namespace Erdos142NegacyclicGuard
open Finset Erdos142DyadicOrbit Erdos142PairPacking Erdos142General Erdos142General.Folds
open scoped Classical ComplexConjugate

private theorem quotient_gap {u v w : ℂ} (hu : ‖u‖=1) :
    ‖u*w-v*v‖=‖w-v*v/u‖ := by
  have nz : u≠0 := by intro eq; simp [eq] at hu
  rw [show u*w-v*v=u*(w-v*v/u) by field_simp [nz],norm_mul,hu,one_mul]

set_option maxRecDepth 4000 in
/-- The loss is at most 2(Dm)^(2(sqrt(m)+1)), uniformly in the original
interval extremizer and progression length, for radix b at least 8Dm. -/
theorem packing : ∃D:ℕ, 0<D ∧ ∀ m≥16, ∀ b≥8*(D*m), ∀ k≥3,
    ∃ A : Finset (ZMod (b^m+1)), Free k A ∧ A.image ((b:ZMod (b^m+1))*·)=A ∧
      (2*m)*r k ((b^m+1)/2)≤2*(D*m)^(2*(m.sqrt+1))*A.card := by
  obtain ⟨ψ,δ,δp,unit,swap,sep⟩ := signed_palette
  let F := forbidden ψ
  let U := F ∪ F.image (conj : ℂ→ℂ)
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/δ)
  let D := 1+J+82*U.card
  refine ⟨D,by dsimp [D]; omega,?_⟩
  intro m hm b hb k hk
  let Q := D*m
  let p := b^m+1
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero (2*m) := ⟨by omega⟩
  let _ : NeZero p := ⟨by dsimp [p]; omega⟩
  have Dp : 0<D := by dsimp [D]; omega
  have mp : 0 < m := by omega
  have Qp : 0<Q := Nat.mul_pos Dp mp
  let _ : NeZero Q := ⟨Qp.ne'⟩
  have qr : (0:ℝ)<Q := by exact_mod_cast Qp
  have b2 : 2≤b := by change 8*Q≤b at hb; omega
  have bp : 0<(b:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<b))
  have bb : 8*(Q:ℝ)≤b := by exact_mod_cast hb
  have jQ : J≤Q := (show J≤D by dsimp [D]; omega).trans (Nat.le_mul_of_pos_right D mp)
  have small : 6/(Q:ℝ)≤δ := by
    have jc : (J:ℝ)≤Q := by exact_mod_cast jQ
    apply (div_le_iff₀ qr).mpr
    have h := (div_lt_iff₀ δp).mp hJ
    nlinarith only [h,mul_le_mul_of_nonneg_right jc δp.le]
  let g := (b:ZMod p)
  have hg : IsPrimitiveRoot g (2*m) := Erdos142NegacyclicApproximation.radix_primitive b2 mp
  have ng : g^m= -1 := Erdos142NegacyclicApproximation.radix_half_turn
  obtain ⟨c,cs⟩ := Erdos142ColoredPairCover.cover_of_sixteen hm
  let inc (i : Fin 2) : Fin 64 := i.castLE (by decide)
  have ci : Function.Injective inc := fun _ _ e=>Fin.ext (congrArg (fun t:Fin 64 => t.val) e)
  let col (a : ZMod m) : Fin 64 := inc (c.color a)
  let colors (a : ZMod (2*m)) : Label := (sign a,col (proj a))
  let full := univ.filter (fun a:ZMod (2*m)=>proj a∈c.sites)
  let pos (a : ZMod m) : Fin m := ⟨a.val,ZMod.val_lt a⟩
  let S := c.sites.image pos
  have eqS (a : ZMod m) : pos a∈S ↔ a∈c.sites := by
    have inj : Function.Injective pos := fun a b e=> ZMod.val_injective _ (congrArg (fun t:Fin m=>t.val) e)
    exact inj.mem_finset_image
  have unitθ (i : Fin m) : ‖ψ (false,col ((i.val:ℕ):ZMod m))‖=1 := unit _
  have hit (a b' : ZMod (2*m)) (diff : a≠b') : ∃t, a+t∈full ∧ b'+t∈full ∧ colors (a+t)≠colors (b'+t) := by
    have nc : c.sites.Nonempty := by
      let _ : Fact (1 < m) := ⟨by omega⟩
      obtain ⟨t,occ,_⟩ := c.covers 0 1 zero_ne_one
      exact ⟨_,occ⟩
    have cc (u v:ZMod m) (ne:u≠v) : ∃w,u+w∈c.sites ∧ v+w∈c.sites ∧ col (u+w)≠col (v+w) := by
      obtain ⟨w,aa,bb,d⟩ := c.covers u v ne
      exact ⟨w,aa,bb,fun e=>d (ci e)⟩
    obtain ⟨w,a₁,a₂,ne⟩ := rotate_pair c.sites nc col cc a b' diff
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,a₁⟩,mem_filter.mpr ⟨mem_univ _,a₂⟩,ne⟩
  have budget : 2*m*(41*U.card)≤Q := by
    dsimp only [Q,D]
    nlinarith only [Nat.zero_le (m*J),Nat.zero_le m]
  have net (θ : Fin m→ℂ) (uθ : ∀i,‖θ i‖=1) : ∃x:ZMod p,∀i:Fin m,‖ZMod.stdAddChar (g^i.val*x)-θ i‖≤1/(Q:ℝ) := by
    obtain ⟨x,ax⟩ := Erdos142NegacyclicApproximation.approximate b2 mp θ uθ
    refine ⟨x,fun i=>(ax i).trans ?_⟩
    rw [div_le_div_iff₀ bp qr]
    have one : (1:ℝ)≤Q := by exact_mod_cast Qp
    nlinarith only [bb,one,mul_le_mul_of_nonneg_right Real.pi_lt_four.le qr.le]
  obtain ⟨G,volume,fit⟩ := Erdos142GuardVolume.guarded (Q:=Q) mp (fun i:Fin m=>g^i.val) net S
    (fun i=>ψ (false,col ((i.val:ℕ):ZMod m))) (fun i _=>unitθ i) U budget
  have active (x : ZMod p) (hx : x∈G) (a : ZMod (2*m)) (ha:a∈full) :
      ‖ZMod.stdAddChar (g^a.val*x)-ψ (colors a)‖≤6/(Q:ℝ) := by
    have hh := (fit x hx).1 (pos (proj a)) ((eqS _).mpr (mem_filter.mp ha).2)
    simp only [pos,ZMod.natCast_zmod_val] at hh
    change ‖ZMod.stdAddChar (orbit g a*x)-ψ (sign a,col (proj a))‖≤_
    rw [signed_phase ng]
    cases e : sign a <;> simpa only [eq_self,Bool.false_eq_true,ite_true,ite_false,swap,←map_sub,Complex.norm_conj] using hh
  have passive (x : ZMod p) (hx : x∈G) (a : ZMod (2*m)) (ha:a∉full)
      (w:ℂ) (hw:w∈F) : 3*(6/(Q:ℝ))<‖ZMod.stdAddChar (g^a.val*x)-w‖ := by
    have out : pos (proj a)∉S := fun h=>ha (mem_filter.mpr ⟨mem_univ _,(eqS _).mp h⟩)
    have each := (fit x hx).2 _ out
    change 3*(6/(Q:ℝ))<‖ZMod.stdAddChar (orbit g a*x)-w‖
    rw [signed_phase ng,show 3*(6/(Q:ℝ))=18/(Q:ℝ) by ring]
    have wu : w∈U := mem_union_left (F.image (conj : ℂ→ℂ)) hw
    have wcu : conj w∈U := mem_union_right F (mem_image_of_mem (conj : ℂ→ℂ) hw)
    change ∀v∈U,18/(Q:ℝ)<‖ZMod.stdAddChar (g^(proj a).val*x)-v‖ at each
    cases e : sign a
    · exact each w wu
    · have h := each (conj w) wcu
      change 18/(Q:ℝ)<‖conj (ZMod.stdAddChar (g^(proj a).val*x))-w‖
      rw [show w=conj (conj w) from (Complex.conj_conj _).symm,←map_sub,Complex.norm_conj]
      exact h
  have gaps (i j l : Label) (ne:i≠j) : 4*(6/(Q:ℝ))<‖ψ l-ψ j*ψ j/ψ i‖ := by
    have h := sep i j l (fun both=>ne both.1)
    rw [quotient_gap (unit i)] at h
    linarith
  obtain ⟨A,af,stable,sz⟩ := pack (by omega : 1<2*m) hk g hg full colors hit ψ unit _
    gaps G active passive
  refine ⟨A,af,stable,?_⟩
  have cp : 0<p := NeZero.pos p
  have d : S.card≤2*(m.sqrt+1) := card_image_le.trans cs
  have t := Nat.mul_le_mul_left ((2*m)*r k (p/2)) volume
  have s := Nat.mul_le_mul_left (2*Q^S.card) sz
  have first : (2*m)*r k (p/2)≤2*Q^S.card*A.card := by
    apply Nat.le_of_mul_le_mul_right (c:=p) _ cp
    nlinarith only [t,s]
  exact first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right Qp d)))

end Erdos142NegacyclicGuard
