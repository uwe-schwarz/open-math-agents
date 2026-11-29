import Erdos142RepeatedPairs
import Erdos142RepeatedGuard
import Erdos142NegacyclicGuard

/-! Packing using one taboo-free digit per inactive fiber of the exponent
group, and a fixed-width arc on each active digit. -/
noncomputable section
namespace Erdos142RepeatedPacking
open Finset Erdos142DyadicOrbit Erdos142PairPacking Erdos142General Erdos142General.Folds
open Erdos142RepeatedPairs
open scoped Classical ComplexConjugate

private def embed : Fin 2×Bool → Fin 64 := fun a =>
  ((Fintype.equivFin (Fin 2×Bool)) a).castLE (by decide)

private theorem embed_inj : Function.Injective embed := by
  intro a b h
  apply (Fintype.equivFin _).injective
  exact Fin.ext (congrArg (fun z:Fin 64=>z.val) h)

private def full {n s : ℕ} [NeZero n] (C : Erdos142RepeatedPairs.Cover n s) :=
  univ.filter fun x:ZMod (2*tower n s)=>proj x∈C.sites

private def shade {n s : ℕ} [NeZero n] (C : Erdos142RepeatedPairs.Cover n s) (x : ZMod (2*tower n s)) :
    Label := (sign x,embed (C.color (proj x)))

private theorem witnesses {n s : ℕ} [NeZero n] (C : Erdos142RepeatedPairs.Cover n s)
    (neC : C.sites.Nonempty) (a b:ZMod (2*tower n s)) (diff:a≠b) :
    ∃u:ZMod n, ∀t:ZMod (2*tower n s),base n s (proj t)=u →
      a+t∈full C ∧ b+t∈full C ∧ shade C (a+t)≠shade C (b+t) := by
  by_cases eq : proj a=proj b
  · obtain ⟨site,hs⟩ := neC
    refine ⟨base n s site-base n s (proj a),fun t ht=>?_⟩
    have low : proj (a+t)=proj (b+t) := by simp only [map_add,eq]
    have h₁ : base n s (proj (a+t))=base n s site := by rw [map_add,map_add,ht]; abel
    have ha : proj (a+t)∈C.sites := (C.complete _).mpr (h₁ ▸ (C.complete _).mp hs)
    refine ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,low ▸ ha⟩,?_⟩
    intro same
    have upper : sign (a+t)=sign (b+t) := congrArg Prod.fst same
    apply diff
    apply add_right_cancel (b:=t)
    apply ZMod.val_injective
    rw [split_val (a+t),split_val (b+t),low,upper]
  · obtain ⟨u,win⟩ := C.witness (proj a) (proj b) eq
    refine ⟨u,fun t ht=>?_⟩
    obtain ⟨aa,bb,ne⟩ := win (proj t) (mem_fiber.mpr ht)
    refine ⟨mem_filter.mpr ⟨mem_univ _,by rwa [map_add]⟩,
      mem_filter.mpr ⟨mem_univ _,by rwa [map_add]⟩,?_⟩
    intro same
    exact ne (embed_inj (by simpa only [shade,map_add] using congrArg Prod.snd same))

private theorem quotient_gap {u v w : ℂ} (hu : ‖u‖=1) :
    ‖u*w-v*v‖=‖w-v*v/u‖ := by
  have nz : u≠0 := by intro eq; simp [eq] at hu
  rw [show u*w-v*v=u*(w-v*v/u) by field_simp [nz],norm_mul,hu,one_mul]

set_option maxRecDepth 4000 in
/-- For h=2^(s+1)n, w=2^s, all 2^s witnesses lie over a single bottom
residue. There is one absolute radix threshold and a fixed base for the
cardinality loss. -/
theorem packing : ∃Q:ℕ, 0<Q ∧ ∀ n≥16, ∀s≤n, 2*n≤2^(2^s) → ∀ b≥8*Q, ∀ k≥3,
    let m := tower n s
    ∃ A : Finset (ZMod (b^m+1)), Free k A ∧ A.image ((b:ZMod (b^m+1))*·)=A ∧
      (2*m)*r k ((b^m+1)/2)≤2*Q^(2^s*(2*(n.sqrt+1)+s))*A.card := by
  obtain ⟨ψ,δ,δp,unit,swap,sep⟩ := signed_palette
  let F := forbidden ψ
  let U := F ∪ F.image (conj : ℂ→ℂ)
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/δ)
  let Q := 1+J+82*U.card
  have Qp : 0<Q := by dsimp [Q]; omega
  have qr : (0:ℝ)<Q := by exact_mod_cast Qp
  let _ : NeZero Q := ⟨Qp.ne'⟩
  have small : 6/(Q:ℝ)≤δ := by
    have jc : (J:ℝ)≤Q := by exact_mod_cast (by dsimp [Q]; omega : J≤Q)
    apply (div_le_iff₀ qr).mpr
    have hh := (div_lt_iff₀ δp).mp hJ
    nlinarith only [hh,mul_le_mul_of_nonneg_right jc δp.le]
  refine ⟨Q,Qp,?_⟩
  intro n hn s room plenty b hb k hk
  let _ : NeZero n := ⟨by omega⟩
  let m := tower n s
  let p := b^m+1
  have mp : 0 < m := NeZero.pos (tower n s)
  let _ : NeZero p := ⟨by dsimp [p]; omega⟩
  let g := (b:ZMod p)
  have b2 : 2≤b := by omega
  have gp : IsPrimitiveRoot g (2*m) := Erdos142NegacyclicApproximation.radix_primitive b2 mp
  have ng : g^m= -1 := Erdos142NegacyclicApproximation.radix_half_turn
  obtain ⟨K,ks⟩ := Erdos142ColoredPairCover.cover_of_sixteen hn
  obtain ⟨C,cc⟩ := Erdos142RepeatedPairs.lift room K
  have ne : C.sites.Nonempty := by
    have one : 1 < m := by
      dsimp [m]
      rw [tower_eq]
      have v := Nat.le_mul_of_pos_left n (Nat.two_pow_pos s)
      omega
    let _ : Fact (1 < tower n s) := ⟨one⟩
    obtain ⟨t,all⟩ := C.witness 0 1 zero_ne_one
    obtain ⟨t',ht'⟩ := base_surjective n s t
    exact ⟨_,(all t' (mem_fiber.mpr ht')).1⟩
  let pos (a : ZMod m) : Fin m := ⟨a.val,ZMod.val_lt a⟩
  have pi : Function.Injective pos := fun a b e=>ZMod.val_injective _ (congrArg (fun u:Fin m=>u.val) e)
  let S := C.sites.image pos
  let I := (univ : Finset (ZMod n))\C.columns
  let W (j : I) := (fiber n s j.val).image pos
  have outside (j : I) : Disjoint S (W j) := by
    apply disjoint_left.mpr
    intro i hi inw
    obtain ⟨v,vm,rfl⟩ := mem_image.mp inw
    have cv := (C.complete v).mp (pi.mem_finset_image.mp hi)
    rw [mem_fiber.mp vm] at cv
    exact (mem_sdiff.mp j.property).2 cv
  have wide (j : I) : 2^s≤(W j).card := by
    dsimp only [W]
    rw [card_image_of_injective _ pi,fiber_card]
  have budget : 2*Fintype.card I≤2^(2^s) := by
    have size : I.card≤n := (card_le_card (sdiff_subset (s:=univ) (t:=C.columns))).trans_eq (by simp)
    simpa only [Fintype.card_coe] using (Nat.mul_le_mul_left 2 size).trans plenty
  have net (θ : Fin m→ℂ) (uθ : ∀i,‖θ i‖=1) : ∃x:ZMod p,∀i:Fin m,‖ZMod.stdAddChar (g^i.val*x)-θ i‖≤1/(Q:ℝ) := by
    have bp : 0<(b:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<b))
    have bb : 8*(Q:ℝ)≤b := by exact_mod_cast hb
    obtain ⟨x,ax⟩ := Erdos142NegacyclicApproximation.approximate b2 mp θ uθ
    refine ⟨x,fun i=>(ax i).trans ?_⟩
    rw [div_le_div_iff₀ bp qr]
    have one : (1:ℝ)≤Q := by exact_mod_cast Qp
    nlinarith only [bb,one,mul_le_mul_of_nonneg_right Real.pi_lt_four.le qr.le]
  let θ (i : Fin m) := ψ (false,embed (C.color ((i.val:ℕ):ZMod m)))
  obtain ⟨G,gc,keep⟩ := Erdos142RepeatedGuard.guarded (Q:=Q) (fun i:Fin m=>g^i.val) net S θ
    (fun i=>unit _) U (by dsimp only [Q]; omega) W outside wide budget
  have active (x : ZMod p) (hx:x∈G) (a:ZMod (2*m)) (ha:a∈full C) :
      ‖ZMod.stdAddChar (g^a.val*x)-ψ (shade C a)‖≤6/(Q:ℝ) := by
    have e := (keep x hx).1 (pos (proj a)) (mem_image_of_mem pos (mem_filter.mp ha).2)
    simp only [pos,θ,ZMod.natCast_zmod_val] at e
    change ‖ZMod.stdAddChar (orbit g a*x)-ψ (sign a,embed (C.color (proj a)))‖≤_
    rw [signed_phase ng]
    cases h : sign a <;> simpa only [eq_self,Bool.false_eq_true,ite_true,ite_false,swap,←map_sub,Complex.norm_conj] using e
  have witness (z:ZMod p) (hz:z∈G) (a b' c:ZMod (2*m)) (ab:a≠b') :
      ∃t:ZMod (2*m),a+t∈full C ∧ b'+t∈full C ∧ shade C (a+t)≠shade C (b'+t) ∧
      (c+t∈full C ∨ 3*(6/(Q:ℝ))<‖ZMod.stdAddChar (g^(c+t).val*z)-
        ψ (shade C (b'+t))*ψ (shade C (b'+t))/ψ (shade C (a+t))‖) := by
    obtain ⟨u,all⟩ := witnesses C ne a b' ab
    let v := base n s (proj c)+u
    by_cases incol : v∈C.columns
    · obtain ⟨v',hv⟩ := base_surjective n s u
      obtain ⟨t,ht⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) v'
      change proj t=v' at ht
      obtain ⟨ha,hb,hd⟩ := all t (ht ▸ hv)
      refine ⟨t,ha,hb,hd,Or.inl (mem_filter.mpr ⟨mem_univ _,(C.complete _).mpr ?_⟩)⟩
      simpa only [map_add,ht,hv,v] using incol
    · let j : I := ⟨v,mem_sdiff.mpr ⟨mem_univ _,incol⟩⟩
      obtain ⟨i,iw,pass⟩ := (keep z hz).2 j
      obtain ⟨y,ym,rfl⟩ := mem_image.mp iw
      have vy : base n s y=v := mem_fiber.mp ym
      obtain ⟨t,ht⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) (y-proj c)
      change proj t=y-proj c at ht
      have hcol : base n s (proj t)=u := by rw [ht,map_sub,vy]; dsimp [v]; abel
      obtain ⟨ha,hb',hd⟩ := all t hcol
      have ct : proj (c+t)=y := by rw [map_add,ht]; abel
      let w := ψ (shade C (b'+t))*ψ (shade C (b'+t))/ψ (shade C (a+t))
      have wf : w∈F := mem_image.mpr ⟨(shade C (a+t),shade C (b'+t)),mem_univ _,rfl⟩
      have wu : w∈U := mem_union_left (F.image (conj : ℂ→ℂ)) wf
      have wcu : conj w∈U := mem_union_right F (mem_image_of_mem (conj : ℂ→ℂ) wf)
      refine ⟨t,ha,hb',hd,Or.inr ?_⟩
      change 3*(6/(Q:ℝ))<‖ZMod.stdAddChar (orbit g (c+t)*z)-w‖
      rw [signed_phase ng,ct,show 3*(6/(Q:ℝ))=18/(Q:ℝ) by ring]
      change ∀v∈U,18/(Q:ℝ)<‖ZMod.stdAddChar (g^y.val*z)-v‖ at pass
      cases e : sign (c+t)
      · exact pass w wu
      · change 18/(Q:ℝ)<‖conj (ZMod.stdAddChar (g^y.val*z))-w‖
        rw [show w=conj (conj w) from (Complex.conj_conj _).symm,←map_sub,Complex.norm_conj]
        exact pass (conj w) wcu
  have gaps (i j l : Label) (ne:i≠j) : 4*(6/(Q:ℝ))<‖ψ l-ψ j*ψ j/ψ i‖ := by
    have h := sep i j l (fun both=>ne both.1)
    rw [quotient_gap (unit i)] at h
    linarith
  obtain ⟨A,af,st,sz⟩ := pack_witness (by omega : 1<2*m) hk g gp (full C) (shade C) ψ unit _
    gaps G active witness
  refine ⟨A,af,st,?_⟩
  have cp : 0<p := NeZero.pos p
  have d : S.card≤2^s*(2*(n.sqrt+1)+s) := card_image_le.trans (cc.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ks _)))
  have used := Nat.mul_le_mul_left ((2*m)*r k (p/2)) gc
  have bound := Nat.mul_le_mul_left (2*Q^S.card) sz
  have first : (2*m)*r k (p/2)≤2*Q^S.card*A.card := by
    apply Nat.le_of_mul_le_mul_right (c:=p) _ cp
    nlinarith only [used,bound]
  exact first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right Qp d)))

private theorem three_log {v : ℕ} (hv : 16≤v) : 3*(Nat.log 2 v+1)≤v := by
  have basic (j : ℕ) (hj : 4≤j) : 3*(j+1)≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j le ih => rw [pow_succ]; omega
  exact (basic _ (Nat.le_log_of_pow_le (by decide) hv)).trans
    (Nat.pow_log_le_self 2 (by omega))

/-- At every sufficiently large dyadic half-order m=2^v the exponent of
the fixed cardinality factor is at most the integer square root of 50mv. -/
theorem dyadic : ∃Q:ℕ, 0<Q ∧ ∀ v≥16, ∀ b≥8*Q, ∀ k≥3,
    let m := 2^v
    ∃ A : Finset (ZMod (b^m+1)), Free k A ∧ A.image ((b:ZMod (b^m+1))*·)=A ∧
      (2*m)*r k ((b^m+1)/2)≤2*Q^(50*m*v).sqrt*A.card := by
  obtain ⟨Q,Qp,main⟩ := packing
  refine ⟨Q,Qp,?_⟩
  intro v hv b hb k hk
  let s := Nat.log 2 v+1
  let n := 2^(v-s)
  let w := 2^s
  have sv : 3*s≤v := three_log hv
  have sl : 5 ≤ s := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hv)
  have width : v<w := Nat.lt_pow_succ_log_self (by decide) v
  have wv : w≤2*v := by
    dsimp [w,s]
    rw [pow_succ]
    linarith [Nat.pow_log_le_self 2 (by omega : v≠0)]
  have big : 2^(2*s)≤n := Nat.pow_le_pow_right (by decide) (by omega)
  have s2 : s^2≤n := by
    have g := Nat.two_mul_sq_add_one_le_two_pow_two_mul s
    omega
  have hs : s≤n.sqrt := Nat.le_sqrt'.mpr s2
  have hn : 16≤n := (Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤2*s by omega)).trans big
  have plenty : 2*n≤2^(2^s) := by
    change 2*2^(v-s)≤2^w
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have split : w*n=2^v := by
    dsimp [w,n]
    rw [←pow_add,show s+(v-s)=v by omega]
  have tw : tower n s=2^v := (tower_eq n s).trans split
  have cap := main n hn s (hs.trans (Nat.sqrt_le_self _)) plenty b hb k hk
  dsimp only at cap
  rw [tw] at cap
  obtain ⟨A,af,st,sz⟩ := cap
  refine ⟨A,af,st,sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right Qp (Nat.le_sqrt'.mpr ?_))))⟩
  have bound : 2*(n.sqrt+1)+s≤5*n.sqrt := by omega
  calc
    (2^s*(2*(n.sqrt+1)+s))^2 ≤ (w*(5*n.sqrt))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left w bound) 2
    _ = (w*25)*(w*n.sqrt^2) := by ring
    _ ≤ (2*v*25)*(w*n) := Nat.mul_le_mul (Nat.mul_le_mul_right 25 wv)
      (Nat.mul_le_mul_left w (Nat.sqrt_le' n))
    _ = 50*2^v*v := by rw [split]; ring

end Erdos142RepeatedPacking
