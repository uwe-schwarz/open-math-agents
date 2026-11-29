import Erdos142NegacyclicApproximation
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.ZMod.ValMinAbs

/-! Count points of a cyclic character orbit inside prescribed phase guards. -/
noncomputable section
namespace Erdos142GuardVolume
open Finset Real Erdos142FourierIncrement Erdos142NegacyclicApproximation
open scoped Classical ComplexConjugate

/-- A uniform net on the product torus gives a lower counting bound for all
robust windows. The finite product grid is averaged over common orbit shifts. -/
theorem product_occupancy {p Q m : ℕ} [NeZero p] [NeZero Q]
    (freq : Fin m→ZMod p) {ε : ℝ}
    (net : ∀ θ : Fin m→ℂ, (∀i,‖θ i‖=1) → ∃x:ZMod p,∀i,‖ZMod.stdAddChar (freq i*x)-θ i‖≤ε)
    (good : Fin m→ℂ→Prop) (U : Fin m→ZMod p→Finset (ZMod Q)) (C : Fin m→ℕ)
    (count : ∀ i x, C i≤(U i x).card)
    (robust : ∀ i x a, a∈U i x → ∀ w:ℂ,
        ‖w-ZMod.stdAddChar (freq i*x)*ZMod.stdAddChar a‖≤ε → good i w) :
    let S := univ.filter fun x:ZMod p=>∀i,good i (ZMod.stdAddChar (freq i*x))
    p*(∏i,C i)≤Q^m*S.card := by
  let S := univ.filter fun x:ZMod p=>∀i,good i (ZMod.stdAddChar (freq i*x))
  let V (x : ZMod p) := Fintype.piFinset (fun i=>U i x)
  let X (u : Fin m→ZMod Q) := univ.filter (fun x=>u∈V x)
  have cm (x : ZMod p) : (∏i,C i)≤(V x).card := by
    dsimp only [V]
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun i _ => count _ _
  have cs (u : Fin m→ZMod Q) : (X u).card≤S.card := by
    obtain ⟨v,hv⟩ := net (fun i=>ZMod.stdAddChar (u i)) (fun _=>AddChar.norm_apply ..)
    have sub : (X u).image (·+v)⊆S := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      refine mem_filter.mpr ⟨mem_univ _,fun i=>robust i x (u i)
        (Fintype.mem_piFinset.mp (mem_filter.mp hx).2 i) _ ?_⟩
      rw [mul_add,AddChar.map_add_eq_mul,←mul_sub,norm_mul,AddChar.norm_apply,one_mul]
      exact hv i
    simpa only [card_image_of_injective _ (add_left_injective v)] using card_le_card sub
  calc
    _ = ∑ _x : ZMod p, ∏i,C i := by simp
    _ ≤ ∑ x,(V x).card := sum_le_sum fun x _=>cm x
    _ = ∑ u,(X u).card := by
      simp only [X,card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _u : Fin m→ZMod Q,S.card := sum_le_sum fun u _=>cs u
    _ = _ := by simp [S]


private theorem char_cast {Q : ℕ} [NeZero Q] (a : ℤ) :
    ZMod.stdAddChar (a : ZMod Q)=phase ((a:ℝ)/Q) := by
  rw [ZMod.stdAddChar_coe,phase]
  push_cast
  congr 1
  ring

/-- One mesh point of an arbitrarily rotated regular Q-gon comes within π/Q
of any prescribed unit point. -/
theorem mesh_hit (Q : ℕ) [NeZero Q] (z w : ℂ) (uz : ‖z‖=1) (uw : ‖w‖=1) :
    ∃ a : ZMod Q, ‖z*ZMod.stdAddChar a-w‖≤Real.pi/Q := by
  let t := (w/z).arg/(2*Real.pi)
  let a := round ((Q:ℝ)*t)
  have qp : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  have zn : z≠0 := by intro e; simp [e] at uz
  have target : phase t=w/z := phase_arg _ (by simp [uw,uz])
  have near : |(a:ℝ)/Q-t|≤(1/2)/Q := by
    rw [show (a:ℝ)/Q-t=(a-(Q:ℝ)*t)/Q by field_simp,abs_div,abs_of_pos qp,
      div_le_div_iff_of_pos_right qp,abs_sub_comm]
    exact abs_sub_round _
  refine ⟨(a:ZMod Q),?_⟩
  rw [char_cast,show z*phase ((a:ℝ)/Q)-w=z*(phase ((a:ℝ)/Q)-phase t) by
    rw [target,mul_sub,mul_div_cancel₀ _ zn],norm_mul,uz,one_mul]
  calc
    _ ≤ _ := phase_lipschitz _ _
    _ ≤ 2*Real.pi*((1/2)/Q) := mul_le_mul_of_nonneg_left near (by positivity)
    _ = _ := by ring

/-- The chord length bounds the normalized shortest residue from below. -/
theorem chord_lower {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    4*(x.valMinAbs.natAbs:ℝ) ≤ Q*‖ZMod.stdAddChar x-1‖ := by
  let t := (x.valMinAbs:ℝ)/Q
  have qp : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  have eq : ZMod.stdAddChar x=Complex.exp (Complex.I*(((2*Real.pi*t:ℝ):ℂ))) := by
    calc
      _ = ZMod.stdAddChar (x.valMinAbs:ZMod Q) := by rw [ZMod.coe_valMinAbs]
      _ = _ := by rw [char_cast,phase]; dsimp [t]; push_cast; congr 1; ring
  have s : |(x.valMinAbs:ℝ)|=(x.valMinAbs.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  have abs_t : |t|=(x.valMinAbs.natAbs:ℝ)/Q := by rw [show t=(x.valMinAbs:ℝ)/Q from rfl,abs_div,s,abs_of_pos qp]
  have hh : (x.valMinAbs.natAbs:ℝ)*2≤Q := by
    exact_mod_cast ((Nat.le_div_iff_mul_le (by decide : 0<2)).mp (ZMod.natAbs_valMinAbs_le x))
  have t2 : |t|≤1/2 := by rw [abs_t]; apply (div_le_iff₀ qp).mpr; linarith
  have half : |Real.pi*t|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left t2 pi_pos.le]
  have jordan := Real.mul_abs_le_abs_sin half
  rw [abs_mul,abs_of_pos pi_pos] at jordan
  have simpl : 2/Real.pi*(Real.pi*|t|)=2*|t| := by field_simp
  rw [simpl,abs_t] at jordan
  rw [eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [show 2*Real.pi*t/2=Real.pi*t by ring]
  have e := mul_le_mul_of_nonneg_left jordan qp.le
  field_simp at e
  nlinarith only [e]

/-- A ball of chord radius D/Q contains at most 2D+1 points of an arbitrarily
rotated regular Q-gon. Its center need not have unit norm. -/
theorem mesh_count (Q D : ℕ) [NeZero Q] (z w : ℂ) (uz : ‖z‖=1) :
    (univ.filter fun a:ZMod Q=>‖z*ZMod.stdAddChar a-w‖≤(D:ℝ)/Q).card≤2*D+1 := by
  let S := univ.filter fun a:ZMod Q=>‖z*ZMod.stdAddChar a-w‖≤(D:ℝ)/Q
  change S.card≤_
  by_cases ne : S.Nonempty
  · obtain ⟨b,hb⟩ := ne
    have qp : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
    let f (a:ZMod Q) := (a-b).valMinAbs
    have fit (a:ZMod Q) (ha:a∈S) : f a∈Icc (-(D:ℤ)) D := by
      have d : ‖z*ZMod.stdAddChar a-z*ZMod.stdAddChar b‖≤(D:ℝ)/Q+D/Q :=
        (norm_sub_le_norm_sub_add_norm_sub (z*ZMod.stdAddChar a) w (z*ZMod.stdAddChar b)).trans
        (add_le_add (mem_filter.mp ha).2 (by simpa only [norm_sub_rev w] using (mem_filter.mp hb).2))
      have eq : ‖z*ZMod.stdAddChar a-z*ZMod.stdAddChar b‖ =
          ‖ZMod.stdAddChar (a-b)-1‖ := by
        rw [←mul_sub,norm_mul,uz,one_mul]
        rw [show ZMod.stdAddChar a-ZMod.stdAddChar b =
            ZMod.stdAddChar b*(ZMod.stdAddChar (a-b)-1) by
              rw [mul_sub,←AddChar.map_add_eq_mul,add_sub_cancel,mul_one],norm_mul,AddChar.norm_apply,one_mul]
      rw [eq] at d
      have e := (chord_lower (a-b)).trans (mul_le_mul_of_nonneg_left d qp.le)
      have rat : (Q:ℝ)*((D:ℝ)/Q+D/Q)=2*D := by field_simp; ring
      rw [rat] at e
      have ef : (f a).natAbs≤D := by exact_mod_cast (show ((f a).natAbs:ℝ)≤D by dsimp [f]; linarith)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have inj : Function.Injective f := fun a c h => sub_left_inj.mp (ZMod.valMinAbs_inj.mp h)
    have h := card_le_card (image_subset_iff.mpr fit)
    rw [card_image_of_injective _ inj,Int.card_Icc] at h
    omega
  · simp [not_nonempty_iff_eq_empty.mp ne]


private lemma leak (a z n : ℕ) :
    (a+z)^(n+1)≤a^n*(a+z)+n*z*(a+z)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k := Nat.mul_le_mul_right (a+z) ih
    have f := Nat.mul_le_mul_right (z*(a+z)) (Nat.pow_le_pow_left (Nat.le_add_right a z) n)
    simp only [pow_succ] at k ⊢
    nlinarith only [k,f]

private lemma retained {m n Q z : ℕ} (mp : 0 < m) (nle : n≤ m) (qp : 0<Q)
    (cost : 2*m*z≤Q) : Q^n ≤ 2*(Q-z)^n := by
  have zle : z≤Q := (Nat.le_mul_of_pos_left _ (by omega : 0<2*m)).trans cost
  have many := leak (Q-z) z n
  rw [Nat.sub_add_cancel zle,pow_succ] at many
  have budget : 2*n*z≤Q := (Nat.mul_le_mul_right z (Nat.mul_le_mul_left 2 nle)).trans cost
  have ex := Nat.mul_le_mul_right (Q^n) budget
  apply Nat.le_of_mul_le_mul_right (c:=Q) _ qp
  nlinarith only [many,ex]

/-- The guard occupies at least 1/(2Q^d) of the group, where d is the
number of active coordinates. Each active coordinate is within 6/Q of
its target; every inactive coordinate is farther than 18/Q from the taboo set. -/
theorem guarded {p m Q : ℕ} [NeZero p] [NeZero Q] (mp : 0 < m) (freq : Fin m→ZMod p)
    (net : ∀ θ : Fin m→ℂ, (∀i,‖θ i‖=1) → ∃x:ZMod p,∀i,‖ZMod.stdAddChar (freq i*x)-θ i‖≤1/(Q:ℝ))
    (S : Finset (Fin m)) (θ : Fin m→ℂ) (unit : ∀i∈S,‖θ i‖=1)
    (taboo : Finset ℂ) (budget : 2*m*(41*taboo.card)≤Q) :
    ∃ G : Finset (ZMod p), p≤2*Q^S.card*G.card ∧ ∀x∈G,
      (∀i∈S,‖ZMod.stdAddChar (freq i*x)-θ i‖≤6/(Q:ℝ)) ∧
      (∀i∉S,∀c∈taboo,18/(Q:ℝ)<‖ZMod.stdAddChar (freq i*x)-c‖) := by
  let q := (Q:ℝ)
  have qp : 0<q := by dsimp [q]; exact_mod_cast NeZero.pos Q
  let z (i : Fin m) (x : ZMod p) := ZMod.stdAddChar (freq i*x)
  let near (i : Fin m) (x : ZMod p) (c : ℂ) := univ.filter
    fun a:ZMod Q=>‖z i x*ZMod.stdAddChar a-c‖≤20/q
  let bad (i : Fin m) (x : ZMod p) := taboo.biUnion (near i x)
  let U (i : Fin m) (x : ZMod p) := if i∈S then
      univ.filter (fun a:ZMod Q=> ‖z i x*ZMod.stdAddChar a-θ i‖≤Real.pi/q)
    else univ\bad i x
  let C (i : Fin m) := if i∈S then 1 else Q-41*taboo.card
  have count (i : Fin m) (x : ZMod p) : C i≤(U i x).card := by
    by_cases hi : i∈S
    · simp only [C,U,hi,ite_true,one_le_card]
      obtain ⟨a,ha⟩ := mesh_hit Q (z i x) (θ i) (AddChar.norm_apply ..) (unit _ hi)
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    · have cc (c : ℂ) : (near i x c).card≤41 := mesh_count Q 20 _ c (AddChar.norm_apply ..)
      have bb : (bad i x).card≤41*taboo.card := calc
        _ ≤ ∑ c∈taboo,(near i x c).card := card_biUnion_le
        _ ≤ ∑ _c∈taboo, 41 := sum_le_sum (fun c _=>cc c)
        _ = _ := by simp [mul_comm]
      simp only [C,U,hi,ite_false,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
      omega
  let good (i : Fin m) (w : ℂ) := if i∈S then ‖w-θ i‖≤6/q else ∀c∈taboo,18/q<‖w-c‖
  have safe (i : Fin m) (x : ZMod p) (a : ZMod Q) (ha : a∈U i x) (w : ℂ)
      (hw : ‖w-z i x*ZMod.stdAddChar a‖≤1/q) : good i w := by
    by_cases hit : i∈S
    · simp only [U,hit,ite_true,mem_filter,mem_univ,true_and] at ha
      simp only [good,hit,ite_true]
      apply (norm_sub_le_norm_sub_add_norm_sub w (z i x*ZMod.stdAddChar a) (θ i)).trans
      have h := add_le_add hw ha
      have fit : 1/q+Real.pi/q≤6/q := by rw [←add_div,div_le_div_iff_of_pos_right qp]; linarith [pi_lt_four]
      exact h.trans fit
    · simp only [U,hit,ite_false,mem_sdiff,mem_univ,true_and] at ha
      simp only [good,hit,ite_false]
      intro c hc
      have far : 20/q<‖z i x*ZMod.stdAddChar a-c‖ := by
        by_contra! no
        exact ha (mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
      have tri := norm_sub_le_norm_sub_add_norm_sub (z i x*ZMod.stdAddChar a) w c
      rw [norm_sub_rev (z i x*ZMod.stdAddChar a) w] at tri
      have fee : 1/q+18/q≤20/q := by rw [←add_div,div_le_div_iff_of_pos_right qp]; norm_num
      linarith
  let G := univ.filter fun x:ZMod p=>∀i,good i (z i x)
  have result : p*(∏ i,C i)≤Q^m*G.card := by
    have base := product_occupancy freq net good U C count safe
    apply base.trans_eq
    congr 2
    ext x
    simp [G,z]
  have pr : (∏ i,C i)=(Q-41*taboo.card)^(m-S.card) := by
    rw [show (∏ i,C i)=(∏i,if i∈Sᶜ then Q-41*taboo.card else 1) by
      apply prod_congr rfl;intro i _;by_cases h:i∈S <;> simp [C,h]]
    rw [Fintype.prod_ite_mem]
    simp [Finset.card_compl]
  have le : S.card≤ m := by simpa using card_le_univ S
  have keep := retained (n:=m-S.card) mp (Nat.sub_le ..) (NeZero.pos Q) budget
  have hn : Q^m = Q^S.card*Q^(m-S.card) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [pr,hn] at result
  have fee := Nat.mul_le_mul_left p keep
  refine ⟨G,Nat.le_of_mul_le_mul_right (c:=Q^(m-S.card)) (by nlinarith only [fee,result])
    (pow_pos (NeZero.pos Q) _),?_⟩
  intro x hx
  have each := (mem_filter.mp hx).2
  exact ⟨fun i hi=>by simpa [good,hi] using each i,fun i hi=>by simpa [good,hi] using each i⟩

end Erdos142GuardVolume
