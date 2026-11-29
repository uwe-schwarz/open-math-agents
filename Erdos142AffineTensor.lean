import Erdos142IntersectionMoments
import Erdos142ParallelogramShapes

/-! Conditional fluctuations of finite intersections of random affine
copies, with the individual fiber densities retained in the prediction. -/
noncomputable section
namespace Erdos142AffineTensor
open Finset Erdos142IntersectionMoments
open scoped Classical
variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

theorem product_mean (f : Ω → ℝ) (m : ℕ) :
    avg (fun w : Fin m → Ω => ∏ i, f (w i)) = (avg f)^m := by
  simp only [avg,←Fintype.sum_pow,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_pow,div_pow]

private theorem avg_sum' {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  unfold avg
  rw [sum_comm,sum_div]

/-- The mixed moment between intersection cardinality and the product of the
single-copy densities. The balance condition permits the individual masks
to have different sizes. -/
theorem mixed (A : Ω → Finset X) (η : Ω → ℝ) (μ : ℝ)
    (balance : ∀ x, avg (fun i => if x ∈ A i then η i else 0) = μ) (m : ℕ) :
    avg (fun w : Fin m → Ω => ((sample A w).card:ℝ)*(∏ i, η (w i))) =
      Fintype.card X * μ^m := by
  have expand (w : Fin m → Ω) : ((sample A w).card:ℝ)*(∏ i, η (w i)) =
      ∑ x : X, ∏ i, (if x ∈ A (w i) then η (w i) else 0) := by
    have cnt : ((sample A w).card:ℝ) = ∑ x : X, (if x ∈ sample A w then 1 else 0 : ℝ) := by simp
    rw [cnt,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h : ∀ i, x ∈ A (w i)
    · simp [sample,h]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have z : (∏ i, (if x ∈ A (w i) then η (w i) else 0)) = 0 :=
        prod_eq_zero (mem_univ j) (ite_eq_right hj)
      rw [z]
      simp [sample,h]
  simp_rw [expand]
  rw [avg_sum']
  have row (x : X) :
      avg (fun w : Fin m → Ω => ∏ i, (if x ∈ A (w i) then η (w i) else 0)) = μ^m := by
    exact (product_mean (fun i => if x ∈ A i then η i else 0) m).trans (by rw [balance])
  simp [row]

/-- The remaining fluctuation is precisely the excess of the m-th moment
of the two-site membership probability over its predicted baseline. -/
theorem residual (A : Ω → Finset X) (η : Ω → ℝ)
    (balance : ∀ x, avg (fun i => if x ∈ A i then η i else 0) = avg (fun i => η i^2)) (m : ℕ) :
    avg (fun w : Fin m → Ω => (((sample A w).card:ℝ) -
      (Fintype.card X:ℝ)*(∏ i, η (w i)))^2) =
      (∑ x, ∑ y, (event (two A x y))^m) -
        (Fintype.card X:ℝ)^2*(avg (fun i => η i^2))^m := by
  let D := (Fintype.card X:ℝ)
  let F (w : Fin m → Ω) := ((sample A w).card:ℝ)
  let P (w : Fin m → Ω) := ∏ i, η (w i)
  have id : avg (fun w => (F w-D*P w)^2) =
      avg (fun w => (F w)^2) - 2*D*avg (fun w => F w*P w) + D^2*avg (fun w => (P w)^2) := by
    have per (w) : (F w-D*P w)^2 = (F w)^2-2*D*(F w*P w)+D^2*(P w)^2 := by ring
    simp only [avg,per,sum_add_distrib,sum_sub_distrib,←mul_sum]
    ring
  have pw : avg (fun w => (P w)^2) = (avg (fun i => η i^2))^m := by
    simpa only [P,←prod_pow] using product_mean (fun i => η i^2) m
  rw [pw] at id
  dsimp only [D,F,P] at id
  rw [second,mixed A η _ balance m] at id
  rw [id]
  ring

/-- Variation of an m-th moment about the m-th power of the mean on [0,1]. -/
theorem jensen_gap [Nonempty Ω] (f : Ω → ℝ) (range' : ∀ i, f i ∈ Set.Icc 0 1) (n : ℕ) :
    avg (fun i => (f i)^(n+2)) - (avg f)^(n+2) ≤
    (((n:ℝ)+2)*((n:ℝ)+1)/2)*avg (fun i => (f i-avg f)^2) := by
  have pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have nonneg : 0 ≤ avg f := div_nonneg (sum_nonneg (fun i _ => (range' i).1)) pos.le
  have up : avg f ≤ 1 := by
    apply (div_le_iff₀ pos).mpr
    simpa using (sum_le_sum (s:=univ) (fun i _ => (range' i).2))
  have cmp (i : Ω) := power_upper n (range' i).1 nonneg (range' i).2 up
  have all := sum_le_sum (s:=univ) (fun i _ => cmp i)
  have z : (∑ i, (f i-avg f)) = 0 := by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg]
    field_simp
    ring
  simp only [one_pow,mul_one,sum_add_distrib,←mul_sum,z,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul] at all
  let c := (((n:ℝ)+2)*((n:ℝ)+1)/2)
  let v := avg f
  let T := ∑ i, (f i - v)^2
  change (∑ i, (f i)^(n+2)) ≤ (Fintype.card Ω:ℝ)*v^(n+2)+c*T at all
  change (∑ i, (f i)^(n+2))/(Fintype.card Ω:ℝ) - v^(n+2) ≤ c*(T/Fintype.card Ω)
  apply (le_of_mul_le_mul_right · pos)
  field_simp
  linarith only [all]

open Erdos142Kloosterman Erdos142ParallelogramShapes
variable {p : ℕ} [Fact p.Prime]
abbrev Frame (p : ℕ) [Fact p.Prime] := (nz p) × ZMod p

/-- Sites giving an ordered pair at input spacing one, in the indicated
affine copy of the original set. -/
def block (S : Finset (ZMod p)) (v : Frame p) :=
  univ.filter (fun x : ZMod p => v.1.val*x+v.2 ∈ fiber S v.1.val)

def weight (S : Finset (ZMod p)) (v : Frame p) : ℝ :=
  ((fiber S v.1.val).card:ℝ)/p

private theorem shift_row (F : Finset (ZMod p)) (a : ZMod p) :
    (univ.filter (fun b => a+b ∈ F)).card = F.card := by
  apply card_bij' (fun b _ => a+b) (fun x _ => x-a)
  · intro b hb; exact (mem_filter.mp hb).2
  · intro x hx; simpa using hx
  · intro b _; abel
  · intro x _; abel

private theorem weighted_balance (S : Finset (ZMod p)) (x : ZMod p) :
    Erdos142IntersectionMoments.avg (fun i => if x ∈ block S i then weight S i else 0) =
    Erdos142IntersectionMoments.avg (fun i => weight S i ^ 2) := by
  unfold Erdos142IntersectionMoments.avg
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [block,weight,mem_filter,mem_univ,true_and,sum_ite,shift_row,sum_const,nsmul_eq_mul,
    mul_zero,add_zero,card_univ,ZMod.card]
  have pp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

private theorem shape_pair (S : Finset (ZMod p)) (x y : ZMod p) :
    event (two (block S) x y) =
      (count S (y-x):ℝ)/(Fintype.card (Frame p):ℝ) := by
  unfold event
  congr 1
  norm_cast
  rw [card_eq_sum_ones]
  have P (v : Frame p) : v ∈ two (block S) x y ↔
      v.1.val*x+v.2 ∈ fiber S v.1.val ∧ v.1.val*y+v.2 ∈ fiber S v.1.val := by
    simp [two,one,block]
  have e : ∑ v ∈ two (block S) x y, 1 = ∑ v : Frame p,
      (if v.1.val*x+v.2 ∈ fiber S v.1.val ∧ v.1.val*y+v.2 ∈ fiber S v.1.val then 1 else 0 : ℕ) := by
    simp only [←P,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  change (∑ v ∈ two (block S) x y, 1) = _
  rw [e,Fintype.sum_prod_type,count,←sum_coe_sort (nz p) (fun d => Erdos142Sifting.diffCount (fiber S d) ((y-x)*d))]
  apply sum_congr rfl
  intro u _
  rw [sum_boole]
  unfold Erdos142Sifting.diffCount
  apply card_bij' (fun b _ => u.val*x+b) (fun a _ => a-u.val*x)
  · intro b hb
    obtain ⟨hx,hy⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨hx,by rwa [show u.val*x+b+(y-x)*u.val=u.val*y+b by ring]⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hx,by rwa [show u.val*y+(a-u.val*x)=a+(y-x)*u.val by ring]⟩
  · intro b _; abel
  · intro a _; abel

private theorem block_size (S : Finset (ZMod p)) (v : Frame p) :
    (block S v).card = (fiber S v.1.val).card := by
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ v.1.val (mem_erase.mp v.1.property).1).trans (Equiv.addRight v.2)
  change (univ.filter (fun x => e x ∈ fiber S v.1.val)).card = _
  apply card_bij' (fun x _ => e x) (fun a _ => e.symm a)
  · intro x hx; exact (mem_filter.mp hx).2
  · intro a ha; simpa using ha
  · intro x _; exact e.symm_apply_apply _
  · intro a _; exact e.apply_symm_apply _

private theorem sum_shape (f : ZMod p → ℝ) :
    (∑ x : ZMod p, ∑ y : ZMod p, f (y-x)) = (p:ℝ)*(∑ r, f r) := by
  have row (x : ZMod p) : (∑ y : ZMod p, f (y-x)) = ∑ r, f r := by
    simpa only [Equiv.coe_addRight,sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x)) f
  simp [row,ZMod.card]

/-- The true intersection of m independent invertible affine copies. -/
def tensor (S : Finset (ZMod p)) {m : ℕ} (w : Fin m → Frame p) :=
  univ.filter (fun x : ZMod p => ∀ i, (w i).1.val*x+(w i).2 ∈ S)

private theorem fiber_tensor (S : Finset (ZMod p)) {m : ℕ} (w : Fin m → Frame p) :
    sample (block S) w = fiber (tensor S w) 1 := by
  ext x
  simp only [sample,block,mem_filter,mem_univ,true_and,fiber,tensor,mul_add,mul_one,forall_and]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,fun i => by simpa only [add_right_comm] using hy i⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hx,fun i => by simpa only [add_right_comm] using hy i⟩

def shape (S : Finset (ZMod p)) (r : ZMod p) : ℝ :=
  (count S r:ℝ)/Fintype.card (Frame p)

private theorem identity (S : Finset (ZMod p)) (m : ℕ) :
    Erdos142IntersectionMoments.avg (fun w : Fin m → Frame p =>
      (((sample (block S) w).card:ℝ) - (p:ℝ)*(∏ i, weight S (w i)))^2) =
      (p:ℝ)^2*((Erdos142IntersectionMoments.avg (fun r => shape S r^m)) -
        (Erdos142IntersectionMoments.avg (fun i => weight S i^2))^m) := by
  have h := residual (block S) (weight S) (weighted_balance S) m
  simp only [ZMod.card,shape_pair] at h
  change _ = (∑ x : ZMod p, ∑ y : ZMod p, (shape S (y-x))^m)-_ at h
  rw [sum_shape (fun r => shape S r^m)] at h
  rw [h]
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  change _ = (p:ℝ)^2*((∑ r, shape S r^m)/Fintype.card (ZMod p)-_)
  rw [ZMod.card]
  field_simp

private theorem predicted (S : Finset (ZMod p)) :
    Erdos142IntersectionMoments.avg (fun i => weight S i^2) =
    Erdos142IntersectionMoments.avg (shape S) := by
  have h := identity S 1
  have per (w : Fin 1 → Frame p) : sample (block S) w = block S (w 0) := by ext; simp [sample,Fin.forall_fin_one]
  have pp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have z (w : Fin 1 → Frame p) : (((sample (block S) w).card:ℝ) -
      (p:ℝ)*(∏ i, weight S (w i)))=0 := by
    rw [per,block_size,Fin.prod_univ_one,weight]
    field_simp
    ring
  simp only [z,zero_pow (by decide : 2≠0),pow_one] at h
  rw [show Erdos142IntersectionMoments.avg (fun _ : Fin 1 → Frame p => (0:ℝ))=0 by simp [Erdos142IntersectionMoments.avg]] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ pp))).symm

private theorem frame_pos : (0:ℝ)<Fintype.card (Frame p) := by
  let _ : Nonempty (Frame p) := ⟨(⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩,0)⟩
  exact_mod_cast Fintype.card_pos

private theorem shape_range (S : Finset (ZMod p)) (r : ZMod p) : shape S r ∈ Set.Icc 0 1 := by
  have eq := shape_pair S 0 r
  simp only [sub_zero] at eq
  unfold shape
  rw [←eq]
  unfold event
  refine ⟨by positivity,(div_le_iff₀ (frame_pos (p:=p))).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast card_le_univ _

private theorem shape_var (S : Finset (ZMod p)) :
    Erdos142IntersectionMoments.avg (fun r => (shape S r -
      Erdos142IntersectionMoments.avg (shape S))^2) ≤
      (1+bound p)*(S.card:ℝ)^4/((p:ℝ)*(Fintype.card (Frame p):ℝ)^2) := by
  let T := (Fintype.card (Frame p):ℝ)
  have tp : 0<T := frame_pos
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sh : Erdos142IntersectionMoments.avg (shape S)=Erdos142ParallelogramShapes.avg S/T := by
    simp only [Erdos142IntersectionMoments.avg,shape,←sum_div,Erdos142ParallelogramShapes.avg,ZMod.card,T]
    ring
  rw [sh]
  change (∑ r : ZMod p, ((count S r:ℝ)/T-Erdos142ParallelogramShapes.avg S/T)^2)/
      Fintype.card (ZMod p) ≤ _
  simp only [←sub_div,div_pow,←sum_div,ZMod.card]
  change _ ≤ (1+bound p)*S.card^4/((p:ℝ)*T^2)
  rw [div_div,mul_comm (T^2) (p:ℝ)]
  exact div_le_div_of_nonneg_right (Erdos142ParallelogramShapes.variance S) (by positivity)

/-- For random affine copies in one prime field, the relative size of
the intersection's difference fiber at 1 tracks the product of the
individual fiber densities. The error is uniform in the source. -/
theorem unit_spacing (S : Finset (ZMod p)) (n : ℕ) :
    Erdos142IntersectionMoments.avg (fun w : Fin (n+2) → Frame p =>
      (((fiber (tensor S w) 1).card:ℝ)/(p:ℝ) - ∏ i, weight S (w i))^2) ≤
    (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+bound p)*(S.card:ℝ)^4/
      ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2)) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have id := identity S (n+2)
  rw [predicted] at id
  simp only [fiber_tensor] at id
  have row (w : Fin (n+2) → Frame p) :
      (((fiber (tensor S w) 1).card:ℝ)/p-∏ i,weight S (w i))^2 =
      (((fiber (tensor S w) 1).card:ℝ)-p*∏ i,weight S (w i))^2/(p:ℝ)^2 := by
    field_simp
  simp_rw [row]
  have av (f : (Fin (n+2) → Frame p) → ℝ) (c : ℝ) :
      Erdos142IntersectionMoments.avg (fun x => f x/c)=Erdos142IntersectionMoments.avg f/c := by
    simp only [Erdos142IntersectionMoments.avg,←sum_div]
    ring
  rw [av (fun w => (((fiber (tensor S w) 1).card:ℝ)-(p:ℝ)*∏ i,weight S (w i))^2),id,mul_div_cancel_left₀ _ (pow_ne_zero 2 pp.ne')]
  exact (jensen_gap (shape S) (shape_range S) n).trans
    (mul_le_mul_of_nonneg_left (shape_var S) (by positivity))

private def rotate {d : ZMod p} (hd : d≠0) : Frame p ≃ Frame p where
  toFun v := (⟨v.1.val*d,mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp v.1.property).1 hd,mem_univ _⟩⟩,v.2)
  invFun v := (⟨v.1.val/d,mem_erase.mpr ⟨div_ne_zero (mem_erase.mp v.1.property).1 hd,mem_univ _⟩⟩,v.2)
  left_inv _ := Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ hd)) rfl
  right_inv _ := Prod.ext (Subtype.ext (div_mul_cancel₀ _ hd)) rfl

/-- Mean-square control of the actual local difference counts at any fixed
nonzero spacing. The comparison retains each particular sampled slope. -/
theorem local_count (S : Finset (ZMod p)) (n : ℕ) {d : ZMod p} (hd : d≠0) :
    Erdos142IntersectionMoments.avg (fun w : Fin (n+2) → Frame p =>
      (((fiber (tensor S w) d).card:ℝ)/(p:ℝ) -
        ∏ i, ((fiber S ((w i).1.val*d)).card:ℝ)/(p:ℝ))^2) ≤
    (((n:ℝ)+2)*((n:ℝ)+1)/2)*((1+bound p)*(S.card:ℝ)^4/
      ((p:ℝ)*(Fintype.card (Frame p):ℝ)^2)) := by
  let E := Equiv.arrowCongr (Equiv.refl (Fin (n+2))) (rotate hd)
  have bc (w : Fin (n+2) → Frame p) (x : ZMod p) :
      x ∈ tensor S (E w) ↔ d*x ∈ tensor S w := by
    simp only [tensor,mem_filter,mem_univ,true_and]
    change (∀ i, ((w i).1.val*d)*x+(w i).2 ∈ S) ↔ _
    simp only [mul_assoc]
  have cardeq (w : Fin (n+2) → Frame p) :
      (fiber (tensor S (E w)) 1).card = (fiber (tensor S w) d).card := by
    have bi (x : ZMod p) : x ∈ fiber (tensor S (E w)) 1 ↔ d*x ∈ fiber (tensor S w) d := by
      simp only [fiber,mem_filter,bc,mul_add,mul_one]
    apply card_bij' (fun x _ => d*x) (fun y _ => y/d)
    · intro x hx; exact (bi _).mp hx
    · intro y hy
      apply (bi _).mpr
      rwa [mul_comm d,div_mul_cancel₀ _ hd]
    · intro x _; rw [mul_comm d,mul_div_cancel_right₀ _ hd]
    · intro y _; rw [mul_comm d,div_mul_cancel₀ _ hd]
  let R (w : Fin (n+2) → Frame p) := (((fiber (tensor S w) 1).card:ℝ)/p-∏ i, weight S (w i))^2
  have av : Erdos142IntersectionMoments.avg (fun w => R (E w)) = Erdos142IntersectionMoments.avg R :=
    congrArg (fun s : ℝ => s/Fintype.card (Fin (n+2) → Frame p)) (Equiv.sum_comp E R)
  simp only [R,cardeq] at av
  change Erdos142IntersectionMoments.avg (fun w => (((fiber (tensor S w) d).card:ℝ)/p -
      ∏ i, weight S ((E w) i))^2) ≤ _
  rw [av]
  exact unit_spacing S n

end Erdos142AffineTensor
