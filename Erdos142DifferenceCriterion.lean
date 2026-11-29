import Erdos142ReflectedGluing
import Erdos142PeriodicWindows

/-! A near-maximal set with few ordinary differences of either parity gives
a lower bound for doubling. All counts refer to the original interval cap. -/
noncomputable section
namespace Erdos142DifferenceCriterion
open Finset Filter Erdos142General Erdos142General.Periodic Erdos142ReflectedGluing
open Erdos142Erasure (shift shift_free)
open scoped Classical Asymptotics Topology

/-- Ordinary nonnegative differences with d+e odd. -/
def differences (A : Finset ℕ) (e : ℕ) : Finset ℕ :=
  ((A×ˢA).image (fun v=>v.1-v.2)).filter (fun d=>(d+e)%2=1)

/-- Even and odd reflected copy placements test the two parities separately. -/
theorem finite {k N e : ℕ} (hk : 3≤k) (ep : e≤1) (A : Finset ℕ)
    (af : A⊆range N) (ac : APFree k A) :
    2*A.card≤r k (2*N)+4*r k ((differences A e).card+1) := by
  let D := differences A e
  let h := D.card+1
  let M := N+h
  let T := D.image (fun d=>(2*M-1-e-d)/2)
  have hp : 0<h := by dsimp [h]; omega
  obtain ⟨s,sh,cost⟩ := Erdos142Erasure.translate (by omega : 0<k) hp ac T
  let C := shift A s
  let B := C\T
  have fit : C⊆range (N+s) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (by have := mem_range.mp (af hx); omega)
  have cap : APFree k B := fun a d hit=>shift_free (by omega : 0<k) ac s a d
    (fun j hj=>(mem_sdiff.mp (hit j hj)).1)
  have room : N+s+e≤M := by dsimp [M]; omega
  have empty : shift B e∩shadow M B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨shifted,shadowed⟩ := mem_inter.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp shifted
    obtain ⟨_,x,hx,y,hy,eq⟩ := mem_filter.mp shadowed
    obtain ⟨b₀,bb,bval⟩ := mem_image.mp (mem_sdiff.mp hb).1
    obtain ⟨x₀,xx,xval⟩ := mem_image.mp (mem_sdiff.mp hx).1
    have ybound := mem_range.mp (fit (mem_sdiff.mp hy).1)
    have delta : b₀-x₀∈D := mem_filter.mpr ⟨mem_image.mpr ⟨(b₀,x₀),mem_product.mpr ⟨bb,xx⟩,rfl⟩,by omega⟩
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨_,delta,by omega⟩)
  have base := translated hk room (sdiff_subset.trans fit) (sdiff_subset.trans fit) cap cap
  rw [empty,card_empty,add_zero,add_zero] at base
  have cheap : (C∩T).card≤r k h := by
    have tc : T.card≤h := (card_image_le (s:=D)).trans (by dsimp [h]; omega)
    have cmp := cost.trans (Nat.mul_le_mul_right (r k h) tc)
    exact Nat.le_of_mul_le_mul_left cmp hp
  have id := card_sdiff_add_card_inter C T
  have cc : C.card=A.card := card_image_of_injective _ (add_left_injective s)
  rw [cc] at id
  have up := r_add_le k (2*N) (2*h) (by omega)
  have twice := r_add_le k h h (by omega)
  rw [show 2*N+2*h=2*M by dsimp [M]; ring] at up
  rw [←two_mul] at twice
  change 2*A.card≤r k (2*N)+4*r k h
  change (C\T).card+(C\T).card≤r k (2*M) at base
  omega

/-- Sublinear windows carry a vanishing fraction of the full extremum,
uniformly in their position when applied to translates. -/
theorem small_windows {k : ℕ} (hk : 3≤k) (L : ℕ→ℕ)
    (sub : Tendsto (fun n : ℕ=>(L n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>(r k (L n):ℝ)/r k n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨j,large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).eventually_gt_atTop (1/ε)).exists
  have step (i m : ℕ) : 2^i*r k m≤r k (3^i*m) := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*m))
  have prec : (0:ℝ)<1/(3:ℝ)^j := by positivity
  filter_upwards [sub.eventually_lt_const prec,eventually_gt_atTop (0:ℕ)] with n little np
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
  have small : (3:ℝ)^j*L n ≤ n := by
    have comp := (div_lt_div_iff₀ nr (by positivity : (0:ℝ)<3^j)).mp little
    linarith
  have fit : 3^j*L n≤n := by exact_mod_cast small
  have cmp : (2:ℝ)^j*r k (L n)≤r k n := by exact_mod_cast (step j (L n)).trans (r_mono k fit)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) rp.le)]
  have zp : (0:ℝ)<2^j := by positivity
  calc
    _ ≤ 1/(2:ℝ)^j := (div_le_div_iff₀ rp zp).mpr (by nlinarith only [cmp])
    _ < ε := (div_lt_iff₀ zp).mpr (by linarith [(div_lt_iff₀ ep).mp large])

/-- It suffices to find one near-maximal cap per length with a sublinear
ordinary difference set of one parity. The chosen parity may vary. -/
theorem canonical {k : ℕ} (hk : 3≤k) (A : ℕ→Finset ℕ) (e : ℕ→ℕ)
    (fit : ∀n,A n⊆range n) (cap : ∀n,APFree k (A n)) (ep : ∀n,e n≤1)
    (near : Tendsto (fun n : ℕ=>((A n).card:ℝ)/r k n) atTop (𝓝 1))
    (few : Tendsto (fun n : ℕ=>((differences (A n) (e n)).card:ℝ)/n) atTop (𝓝 0)) :
    (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n) := by
  let L (n : ℕ) := (differences (A n) (e n)).card+1
  have sub : Tendsto (fun n : ℕ=>(L n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [L,Nat.cast_add,Nat.cast_one,add_div,add_zero] using few.add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have shrink := small_windows hk L sub
  have lower := near.sub ((tendsto_const_nhds (x:=(2:ℝ))).mul shrink)
  apply (canonical_iff_doubling hk).mpr
  apply Tendsto.squeeze' (by simpa using lower) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
    have b : 2*((A n).card:ℝ)≤(r k (2*n):ℝ)+4*r k (L n) := by
      exact_mod_cast finite hk (ep n) (A n) (fit n) (cap n)
    change ((A n).card:ℝ)/r k n-2*((r k (L n):ℝ)/r k n)≤(r k (2*n):ℝ)/(2*r k n)
    field_simp [rp.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) np
    apply (div_le_iff₀ (show 0<2*(r k n:ℝ) by positivity)).mpr
    simp only [one_mul,two_mul]
    exact_mod_cast r_add_le k n n (by omega)

end Erdos142DifferenceCriterion
