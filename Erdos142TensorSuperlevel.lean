import Erdos142AffineTensor

/-! Transfer of high local difference counts through a common family of
affine copies of the source and of both endpoint sets. -/
noncomputable section
namespace Erdos142TensorSuperlevel
open Finset Erdos142AffineTensor Erdos142IntersectionMoments Erdos142ParallelogramShapes
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def read (v : Frame p) (x : ZMod p) := v.1.val*x+v.2

def hits (S Y Z : Finset (ZMod p)) (b : ℝ) :=
  (Y ×ˢ Z).filter (fun q => q.1≠q.2 ∧ b≤((fiber S (q.1-q.2)).card:ℝ)/p)

private theorem pair_count (T : Finset (ZMod p × ZMod p))
    (off : ∀ q ∈ T, q.1 ≠ q.2) (x y : ZMod p) (hne : x≠y) :
    (univ.filter (fun v : Frame p => (read v x,read v y) ∈ T)).card = T.card := by
  let u (q : ZMod p × ZMod p) := (q.1-q.2)/(x-y)
  have nz (q) (hq : q∈T) : u q ≠ 0 := div_ne_zero (sub_ne_zero.mpr (off q hq)) (sub_ne_zero.mpr hne)
  let back (q) (hq : q∈T) : Frame p :=
    (⟨u q,mem_erase.mpr ⟨nz q hq,mem_univ _⟩⟩,q.1-u q*x)
  have at_x (q) (hq : q∈T) : read (back q hq) x = q.1 := by
    simp [read,back]
  have at_y (q) (hq : q∈T) : read (back q hq) y = q.2 := by
    dsimp [read,back,u]
    field_simp [sub_ne_zero.mpr hne]
    ring
  refine card_bij' (fun v _ => (read v x,read v y)) back ?_ ?_ ?_ ?_
  · intro v hv; exact (mem_filter.mp hv).2
  · intro q hq; simpa [at_x,at_y] using hq
  · intro v hv
    have same : u (read v x,read v y) = v.1.val := by
      dsimp [u,read]
      field_simp [sub_ne_zero.mpr hne]
      ring
    exact Prod.ext (Subtype.ext same) (by dsimp only [back]; rw [same]; simp [read])
  · intro q hq; exact Prod.ext (at_x q hq) (at_y q hq)

private theorem all_copies (T : Finset (ZMod p × ZMod p))
    (off : ∀ q ∈ T, q.1≠q.2) (x y : ZMod p) (hne : x≠y) (m : ℕ) :
    Erdos142IntersectionMoments.avg (fun w : Fin m → Frame p =>
      if ∀ i, (read (w i) x,read (w i) y)∈T then (1:ℝ) else 0) =
      ((T.card:ℝ)/Fintype.card (Frame p))^m := by
  let f (v : Frame p) := if (read v x,read v y)∈T then (1:ℝ) else 0
  have per (w : Fin m → Frame p) : (if ∀ i, (read (w i) x,read (w i) y)∈T then (1:ℝ) else 0) =
      ∏ i, f (w i) := by
    by_cases h : ∀ i, (read (w i) x,read (w i) y)∈T
    · simp [h,f]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact (ite_eq_right h).trans (prod_eq_zero (mem_univ j) (show f (w j)=0 by simp [f,hj])).symm
  simp_rw [per]
  rw [product_mean]
  simp [Erdos142IntersectionMoments.avg,f,sum_boole,pair_count T off x y hne]

/-- A single prescribed pair survives in a true high-level set with the
predicted product probability up to the local-count variance penalty. -/
theorem pair_transfer (S Y Z : Finset (ZMod p)) (n : ℕ) (x y : ZMod p) (hxy : x≠y)
    {b ε : ℝ} (hb : 0≤b) (he : 0<ε) :
    (((hits S Y Z b).card:ℝ)/Fintype.card (Frame p))^(n+2) ≤
      Erdos142IntersectionMoments.avg (fun w : Fin (n+2) → Frame p =>
        if (x,y) ∈ hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)
        then (1:ℝ) else 0) +
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+Erdos142Kloosterman.bound p)*(S.card:ℝ)^4/
        ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2))/ε^2 := by
  let H := hits S Y Z b
  let G (w : Fin (n+2) → Frame p) := hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)
  let P (w : Fin (n+2) → Frame p) := ∏ i, (((fiber S ((w i).1.val*(x-y))).card:ℝ)/p)
  let B (w : Fin (n+2) → Frame p) := ((fiber (tensor S w) (x-y)).card:ℝ)/p
  have hε : 0<ε^2 := sq_pos_of_pos he
  have per (w : Fin (n+2) → Frame p) :
      (if ∀ i, (read (w i) x,read (w i) y) ∈ H then (1:ℝ) else 0) ≤
      (if (x,y)∈G w then 1 else 0) + (B w-P w)^2/ε^2 := by
    by_cases hall : ∀ i, (read (w i) x,read (w i) y)∈H
    · rw [ite_eq_left hall]
      by_cases hit : (x,y)∈G w
      · rw [ite_eq_left hit]; linarith [div_nonneg (sq_nonneg (B w-P w)) hε.le]
      rw [ite_eq_right hit,zero_add,le_div_iff₀ hε,one_mul]
      have coord i := mem_filter.mp (hall i)
      have xx : x ∈ tensor Y w := mem_filter.mpr ⟨mem_univ _,fun i => (mem_product.mp (coord i).1).1⟩
      have yy : y ∈ tensor Z w := mem_filter.mpr ⟨mem_univ _,fun i => (mem_product.mp (coord i).1).2⟩
      have upper : B w < b^(n+2)-ε :=
        lt_of_not_ge (fun h => hit (mem_filter.mpr ⟨mem_product.mpr ⟨xx,yy⟩,hxy,h⟩))
      have lb : b^(n+2) ≤ P w := by
        rw [show b^(n+2)=∏ _i : Fin (n+2), b by simp]
        apply prod_le_prod₀ (fun _ _ => hb)
        intro i _
        have eq : read (w i) x-read (w i) y=(w i).1.val*(x-y) := by unfold read; ring
        simpa only [eq] using (coord i).2.2
      have gap : ε ≤ P w-B w := by linarith only [upper,lb]
      nlinarith only [pow_le_pow_left₀ he.le gap 2]
    · rw [ite_eq_right hall]
      split_ifs <;> positivity
  have vs := local_count S n (sub_ne_zero.mpr hxy)
  have expected := all_copies H (fun q hq => (mem_filter.mp hq).2.1) x y hxy (n+2)
  rw [←expected]
  apply (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun w _ => per w))
    (Nat.cast_nonneg _)).trans
  rw [sum_add_distrib,add_div,←sum_div]
  apply add_le_add_right
  change ((∑ w, (B w-P w)^2)/ε^2)/_ ≤ _
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right vs hε.le

def distinct (Y Z : Finset (ZMod p)) := (Y ×ˢ Z).filter (fun q => q.1≠q.2)

private def total (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  (univ : Finset (ZMod p)).offDiag

private theorem total_card : (total p).card = Fintype.card (Frame p) := by
  simp [total,offDiag_card,Frame,Erdos142Kloosterman.nz,Fintype.card_prod,ZMod.card,Nat.sub_mul]

private theorem output_off (Y Z : Finset (ZMod p)) {m : ℕ} (w : Fin m → Frame p)
    (x y : ZMod p) (xy : x≠y) :
    (x,y)∈distinct (tensor Y w) (tensor Z w) ↔ ∀ i, (read (w i) x,read (w i) y)∈distinct Y Z := by
  have nonzero (v : Frame p) : v.1.val≠0 := (mem_erase.mp v.1.property).1
  simp [distinct,tensor,xy,nonzero,read,forall_and]

private theorem avg_sum_fin {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (f : Ω → ι → ℝ) :
    Erdos142IntersectionMoments.avg (fun w => ∑ i ∈ I, f w i) =
      ∑ i ∈ I, Erdos142IntersectionMoments.avg (fun w => f w i) := by
  unfold Erdos142IntersectionMoments.avg
  rw [sum_comm,sum_div]

private theorem count_off (U : Finset (ZMod p × ZMod p)) (off : ∀ q∈U, q.1≠q.2) :
    (∑ q∈total p, (if q∈U then 1 else 0 : ℝ)) = U.card := by
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr]
  intro q hq
  exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,off q hq⟩

/-- The expected endpoint-pair count uses both endpoint sets from the same
sample, allowing them to be equal or have a large intersection. -/
theorem endpoint_pairs (Y Z : Finset (ZMod p)) (m : ℕ) :
    Erdos142IntersectionMoments.avg (fun w : Fin m → Frame p =>
      ((distinct (tensor Y w) (tensor Z w)).card:ℝ)) =
    (Fintype.card (Frame p):ℝ)*(((distinct Y Z).card:ℝ)/Fintype.card (Frame p))^m := by
  let I := distinct Y Z
  let V (w : Fin m → Frame p) := distinct (tensor Y w) (tensor Z w)
  have cnt (w : Fin m → Frame p) := count_off (V w) (fun q hq => (mem_filter.mp hq).2)
  change Erdos142IntersectionMoments.avg (fun w => ((V w).card:ℝ)) = _
  simp_rw [←cnt]
  rw [avg_sum_fin]
  have each (q) (hq : q ∈ total p) :
      Erdos142IntersectionMoments.avg (fun w => if q∈V w then (1:ℝ) else 0) =
      ((I.card:ℝ)/Fintype.card (Frame p))^m := by
    rcases q with ⟨x,y⟩
    have neq := (mem_offDiag.mp hq).2.2
    have eq (w : Fin m → Frame p) := output_off Y Z w x y neq
    simp only [V,eq]
    exact all_copies I (fun q hq => (mem_filter.mp hq).2) x y neq m
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,total_card]

/-- A lower bound on the expected cardinality of the high-level set among
actual endpoint pairs. Division by the endpoint-pair count yields the
fraction of successful pairs under the size-weighted frame distribution. -/
theorem many_pairs (S Y Z : Finset (ZMod p)) (n : ℕ) {b ε : ℝ} (hb : 0≤b) (he : 0<ε) :
    (Fintype.card (Frame p):ℝ)*((((hits S Y Z b).card:ℝ)/Fintype.card (Frame p))^(n+2) -
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+Erdos142Kloosterman.bound p)*(S.card:ℝ)^4/
        ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2))/ε^2) ≤
    Erdos142IntersectionMoments.avg (fun w : Fin (n+2) → Frame p =>
      ((hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)).card:ℝ)) := by
  let V (w : Fin (n+2) → Frame p) := hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)
  have cnt (w : Fin (n+2) → Frame p) := count_off (V w) (fun q hq => (mem_filter.mp hq).2.1)
  change _ ≤ Erdos142IntersectionMoments.avg (fun w => ((V w).card:ℝ))
  simp_rw [←cnt]
  rw [avg_sum_fin,←total_card,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨x,y⟩ hq
  apply sub_le_iff_le_add.mpr
  simpa only [total_card] using pair_transfer S Y Z n x y (mem_offDiag.mp hq).2.2 hb he

private theorem weighted_frame (T : Finset (ZMod p × ZMod p)) (off : ∀ q∈T,q.1≠q.2)
    (x y : ZMod p) (hne : x≠y) (f : ZMod p × ZMod p → ℝ) :
    Erdos142IntersectionMoments.avg (fun v : Frame p =>
      if (read v x,read v y)∈T then f (read v x,read v y) else 0) =
      (∑ q∈T, f q)/Fintype.card (Frame p) := by
  let F (v : Frame p) := (read v x,read v y)
  let I := univ.filter (fun v => F v ∈ T)
  have inj : Function.Injective F := by
    intro v w h
    have ex := congrArg Prod.fst h
    have ey := congrArg Prod.snd h
    change v.1.val*x+v.2=w.1.val*x+w.2 at ex
    change v.1.val*y+v.2=w.1.val*y+w.2 at ey
    have m : v.1.val=w.1.val := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination ex-ey
    exact Prod.ext (Subtype.ext m) (by rw [m] at ex; exact add_left_cancel ex)
  have sub : I.image F ⊆ T := image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
  have eq : I.image F = T := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj]; exact (pair_count T off x y hne).ge)
  unfold Erdos142IntersectionMoments.avg
  congr 1
  change (∑ v, if F v∈T then f (F v) else 0) = _
  rw [←sum_filter]
  change (∑ v∈I, f (F v)) = _
  exact (sum_image inj.injOn).symm.trans (congrArg (fun U => ∑ q∈U, f q) eq)

/-- Tensoring an inverse-moment estimate gives an exponentially small
proportion of missed pairs, with no independence assumption between the
source and its two endpoint sets. -/
theorem pair_inverse (S Y Z : Finset (ZMod p)) (n s : ℕ) (x y : ZMod p) (hxy : x≠y)
    {b ε : ℝ} (hb : 0<b) (he : 0<ε)
    (supported : ∀ q∈distinct Y Z, 0<(fiber S (q.1-q.2)).card) :
    let T := distinct Y Z
    let C (q : ZMod p × ZMod p) := ((fiber S (q.1-q.2)).card:ℝ)/p
    ((T.card:ℝ)/Fintype.card (Frame p))^(n+2) ≤
      Erdos142IntersectionMoments.avg (fun w : Fin (n+2) → Frame p =>
        if (x,y) ∈ hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)
        then (1:ℝ) else 0) + ((∑ q∈T,(b/C q)^s)/Fintype.card (Frame p))^(n+2) +
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+Erdos142Kloosterman.bound p)*(S.card:ℝ)^4/
        ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2))/ε^2 := by
  let T := distinct Y Z
  let F (v : Frame p) := (read v x,read v y)
  let C (q : ZMod p × ZMod p) := ((fiber S (q.1-q.2)).card:ℝ)/p
  let M (v : Frame p) := if F v∈T then (b/C (F v))^s else 0
  let P (w : Fin (n+2) → Frame p) := ∏ i, C (F (w i))
  let B (w : Fin (n+2) → Frame p) := ((fiber (tensor S w) (x-y)).card:ℝ)/p
  let G (w : Fin (n+2) → Frame p) := hits (tensor S w) (tensor Y w) (tensor Z w) (b^(n+2)-ε)
  have hε := sq_pos_of_pos he
  have positive (q : ZMod p × ZMod p) (hq : q∈T) : 0<C q :=
    div_pos (by exact_mod_cast supported q hq) (by exact_mod_cast (Fact.out : p.Prime).pos)
  have mn (v : Frame p) : 0 ≤ M v := by
    dsimp [M]; split_ifs with h
    · exact pow_nonneg (div_pos hb (positive _ h)).le _
    · rfl
  have per (w : Fin (n+2) → Frame p) :
      (if ∀ i, F (w i)∈T then (1:ℝ) else 0) ≤
      (if (x,y)∈G w then 1 else 0) + (∏ i, M (w i)) + (B w-P w)^2/ε^2 := by
    have err := div_nonneg (sq_nonneg (B w-P w)) hε.le
    have pn := prod_nonneg (s:=univ) (fun i _ => mn (w i))
    by_cases hall : ∀ i, F (w i)∈T
    · rw [ite_eq_left hall]
      by_cases yes : (x,y)∈G w
      · rw [ite_eq_left yes]; linarith only [err,pn]
      rw [ite_eq_right yes,zero_add]
      have endpoints := (output_off Y Z w x y hxy).mpr hall
      have fail : B w < b^(n+2)-ε := lt_of_not_ge (fun h => yes (mem_filter.mpr
        ⟨(mem_filter.mp endpoints).1,hxy,h⟩))
      by_cases low : P w ≤ b^(n+2)
      · have pos : 0<P w := prod_pos (fun i _ => positive _ (hall i))
        have ratio := (one_le_div pos).mpr low
        have bound := one_le_pow₀ ratio (n:=s)
        have mp : (∏ i, M (w i)) = (b^(n+2)/P w)^s := by
          simp only [M,hall,ite_true,prod_pow,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,P]
        linarith only [mp,bound,err]
      · have gap : ε ≤ P w-B w := by linarith only [not_le.mp low,fail]
        have e : 1 ≤ (B w-P w)^2/ε^2 := (le_div_iff₀ hε).mpr
          (by nlinarith only [pow_le_pow_left₀ he.le gap 2])
        linarith only [e,pn]
    · rw [ite_eq_right hall]
      split_ifs <;> linarith only [pn,err]
  have freq (v) : (F v).1-(F v).2 = v.1.val*(x-y) := by dsimp [F,read]; ring
  have vs := local_count S n (sub_ne_zero.mpr hxy)
  have r : Erdos142IntersectionMoments.avg (fun w => (B w-P w)^2) ≤
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+Erdos142Kloosterman.bound p)*(S.card:ℝ)^4/
        ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2)) := by
    simpa only [B,P,C,freq] using vs
  have ax := all_copies T (fun q hq => (mem_filter.mp hq).2) x y hxy (n+2)
  have ex := product_mean M (n+2)
  have one := weighted_frame T (fun q hq => (mem_filter.mp hq).2) x y hxy (fun q => (b/C q)^s)
  change Erdos142IntersectionMoments.avg M = _ at one
  rw [one] at ex
  dsimp only
  rw [←ax]
  apply (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun w _ => per w))
    (Nat.cast_nonneg _)).trans
  simp only [sum_add_distrib,add_div,←sum_div]
  rw [div_right_comm (∑ w, (B w-P w)^2) (ε^2)]
  dsimp only [Erdos142IntersectionMoments.avg] at ex r
  rw [ex]
  exact add_le_add_right (div_le_div_of_nonneg_right r hε.le) _

end Erdos142TensorSuperlevel
