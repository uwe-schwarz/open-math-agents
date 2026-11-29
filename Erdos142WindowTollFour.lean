import Erdos142PeriodicDensity

/-! # The price of maximizing a nine-site window at cutoff four

A 3-progression-free subset of nine sites can contain five sites. In every
periodic word forbidding steps 1 through 4, each such window costs a unit
in the integer inequality 9|W| + (# five-site windows) ≤ 4p.
-/

namespace Erdos142WindowTollFour
open Finset Erdos142General Erdos142General.Periodic

private def potential : Array ℕ := #[
  0,5,1,10,0,6,6,0,0,5,2,11,2,11,0,0,
  0,5,1,10,0,0,8,0,0,7,9,16,0,0,0,0,
  0,5,1,10,0,6,6,0,0,5,0,0,4,13,0,0,
  0,5,3,12,5,0,12,0,0,0,0,0,0,0,0,0,
  0,5,1,10,0,7,8,0,0,0,2,0,2,0,0,0,
  0,5,1,10,0,0,0,0,0,0,9,0,0,0,0,0,
  0,5,1,11,0,8,8,0,1,0,0,0,8,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,5,1,10,0,6,6,0,0,5,3,12,4,13,0,0,
  0,5,0,0,0,0,0,0,0,7,0,0,0,0,0,0,
  0,5,2,12,0,6,6,0,0,0,0,0,0,0,0,0,
  0,5,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
  0,5,1,10,0,6,7,0,0,0,4,0,4,0,0,0,
  0,6,0,0,0,0,0,0,4,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def index (b : Fin 8 → Bool) : ℕ := ∑i:Fin 8,2^i.val*(b i).toNat
private def mass (b : Fin 9 → Bool) : ℕ := ∑i:Fin 9,(b i).toNat
private def legal (b : Fin 9 → Bool) : Prop :=
  ∀i : Fin 9, ∀d : Fin 5, 0<d.val → ∀ h : i.val+2*d.val<9,
    ¬(b i=true ∧ b ⟨i.val+d.val,by omega⟩=true ∧ b ⟨i.val+2*d.val,h⟩=true)

private instance (b : Fin 9 → Bool) : Decidable (legal b) := by unfold legal; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem step : ∀ b : Fin 9 → Bool, legal b →
    9*(b 0).toNat+(if 5≤mass b then 1 else 0)+potential[index (fun i=>b i.succ)]! ≤
      4+potential[index (fun i=>b i.castSucc)]! := by decide +kernel

private def sites {p : ℕ} (W : Finset (ZMod p)) (a : ZMod p) (j : ℕ) : Bool :=
  decide (a+(j:ZMod p)∈W)

/-- The number of occupied positions among a, a+1, …, a+8. -/
def window {p : ℕ} (W : Finset (ZMod p)) (a : ZMod p) : ℕ :=
  mass (fun j=>sites W a j.val)

private def state {p : ℕ} (W : Finset (ZMod p)) (a : ZMod p) : ℕ :=
  potential[index (fun j=>sites W a j.val)]!

private theorem clean {p : ℕ} {W : Finset (ZMod p)} (free : CyclicFree 3 4 p W) (a : ZMod p) :
    legal (fun j => sites W a j.val) := by
  intro i d pos _ hits
  simp only [sites,decide_eq_true_eq] at hits
  have zero := free (a+(i.val:ZMod p)) d.val (by omega) (by
    intro j hj
    interval_cases j
    · simpa using hits.1
    · simpa [Nat.cast_add,add_assoc] using hits.2.1
    · simpa [Nat.cast_add,add_assoc] using hits.2.2)
  omega

/-- Frequency bound valid for every finite period, including a nonminimal
period of an optimal or approximately optimal word. -/
theorem count {p : ℕ} [NeZero p] (W : Finset (ZMod p)) (free : CyclicFree 3 4 p W) :
    9*W.card+(univ.filter (fun a : ZMod p => 5≤window W a)).card≤4*p := by
  have single (a : ZMod p) : 9*(if a∈W then 1 else 0)+(if 5≤window W a then 1 else 0)+state W (a+1)
      ≤4+state W a := by
    have h := step _ (clean free a)
    have sh : (fun i : Fin 8 => sites W a i.succ.val)=(fun i : Fin 8 => sites W (a+1) i.val) := by
      funext i
      simp [sites,Nat.cast_add,add_assoc,add_comm (1:ZMod p)]
    rw [sh] at h
    change 9*(sites W a 0).toNat+(if 5≤window W a then 1 else 0)+state W (a+1)≤4+state W a at h
    have bit : (sites W a 0).toNat=(if a∈W then 1 else 0) := by
      by_cases hm : a∈W <;> simp [sites,hm]
    rwa [bit] at h
  have allBound := sum_le_sum (s:=univ) (fun a _ => single a)
  have cycle := Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (state W)
  change (∑a:ZMod p,state W (a+1))=∑a:ZMod p,state W a at cycle
  simp only [sum_add_distrib,←mul_sum,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id] at allBound
  rw [cycle] at allBound
  omega

/-- The periodic optimum at cutoff 4. -/
theorem optimum : rho 3 4=(4:ℝ)/9 := by
  apply le_antisymm
  · unfold rho
    apply csSup_le
    · exact ⟨0,1,by decide,∅,by intro a d _ h; exact (notMem_empty _ (h 0 (by decide))).elim,by simp⟩
    rintro _ ⟨p,pp,W,free,rfl⟩
    let _ : NeZero p := ⟨pp.ne'⟩
    have h := count W free
    have bound : 9*W.card≤4*p := by omega
    apply (div_le_div_iff₀ (by exact_mod_cast pp) (by norm_num : (0:ℝ)<9)).mpr
    exact_mod_cast (by omega : W.card*9≤4*p)
  · let W : Finset (ZMod 9) := {0,1,3,4}
    have check : ∀a : ZMod 9, ∀d : Fin 5,
        (∀j : Fin 3, a+((j.val*d.val:ℕ):ZMod 9)∈({0,1,3,4}:Finset (ZMod 9))) → d.val=0 := by decide +kernel
    have free : CyclicFree 3 4 9 W := fun a d hd h=>check a ⟨d,by omega⟩ (fun j=>h j j.isLt)
    have lower := of_period (k:=3) (D:=4) (by decide : 0<9) free
    have sz : W.card=4 := by decide +kernel
    simpa only [sz,Nat.cast_ofNat] using lower

/-- No maximizer of the periodic density can contain a maximal nine-site
interval cap. -/
theorem optimum_window {p : ℕ} (hp : 0<p) (W : Finset (ZMod p)) (free : CyclicFree 3 4 p W)
    (best : (W.card:ℝ)/p=rho 3 4) (a : ZMod p) : window W a≤4 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [optimum] at best
  have eq := (div_eq_div_iff (by exact_mod_cast hp.ne') (by norm_num : (9:ℝ)≠0)).mp best
  have natEq : W.card*9=4*p := by exact_mod_cast eq
  have h := count W free
  by_contra! full
  have pos : 0<(univ.filter (fun b : ZMod p => 5≤window W b)).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

/-- A period-fourteen word realizes the exact charge for two exceptional
windows. -/
theorem sharp_period : ∃ W : Finset (ZMod 14), CyclicFree 3 4 14 W ∧ W.card=6 ∧
    (univ.filter (fun a : ZMod 14=>5≤window W a)).card=2 := by
  let W : Finset (ZMod 14) := {0,2,6,8,9,13}
  have check : ∀a : ZMod 14, ∀d : Fin 5,
      (∀j : Fin 3, a+((j.val*d.val:ℕ):ZMod 14)∈W) → d.val=0 := by decide +kernel
  refine ⟨W,fun a d hd h=>check a ⟨d,by omega⟩ (fun j=>h j j.isLt),?_,?_⟩
  · decide +kernel
  · decide +kernel

/-- The exact reward at which a periodic word with five-site windows can
improve on the optimum density of the unweighted problem. -/
theorem reward (bonus : ℝ) :
    (∃ (q : ℕ) (W : Finset (ZMod (q+1))), CyclicFree 3 4 (q+1) W ∧
      4*((q:ℝ)+1)<9*(W.card+bonus*(univ.filter (fun a : ZMod (q+1)=>5≤window W a)).card)) ↔
      1/9<bonus := by
  constructor
  · rintro ⟨q,W,free,gain⟩
    by_contra! low
    let M := (univ.filter (fun a : ZMod (q+1)=>5≤window W a)).card
    have cap : 9*(W.card:ℝ)+M≤4*((q:ℝ)+1) := by exact_mod_cast count W free
    change 4*((q:ℝ)+1)<9*(W.card+bonus*M) at gain
    have scale := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) M)
    linarith
  · intro high
    obtain ⟨W,free,card,events⟩ := sharp_period
    refine ⟨13,W,free,?_⟩
    rw [card,events]
    push_cast
    linarith

theorem unrestricted : 5≤r 3 9 := by
  let C : Finset ℕ := {0,1,5,6,8}
  have fit : C⊆range 9 := by decide +kernel
  have no : ∀a : Fin 9, ∀d : Fin 9, a.val∈C → a.val+d.val∈C → a.val+2*d.val∈C → d.val=0 := by decide +kernel
  have free : APFree 3 C := by
    intro a d h
    have t₀ : a∈C := by simpa using h 0 (by decide)
    have t₁ : a+d∈C := by simpa using h 1 (by decide)
    have t₂ := h 2 (by decide)
    have ha := mem_range.mp (fit t₀)
    have hd := mem_range.mp (fit t₁)
    exact no ⟨a,ha⟩ ⟨d,by omega⟩ t₀ t₁ t₂
  have size : C.card=5 := by decide +kernel
  simpa only [size] using le_r fit free

/-- Five is the genuine unrestricted maximum at the critical length. -/
theorem unrestricted_exact : r 3 9=5 := by
  apply le_antisymm _ unrestricted
  obtain ⟨C,fit,free,card⟩ := r_spec (k:=3) (by decide) 9
  have check : ∀S∈(range 9).powerset,
      (∀a∈range 9, ∀d∈Icc 1 4, ¬(a∈S ∧ a+d∈S ∧ a+2*d∈S)) → S.card≤5 := by
    decide +kernel
  rw [←card]
  apply check _ (mem_powerset.mpr fit)
  intro a _ d hd h
  have zero := free a d (by intro j hj; interval_cases j <;> simp_all)
  have pos := (mem_Icc.mp hd).1
  omega

end Erdos142WindowTollFour
