import Erdos142SyncPacking
import Erdos142FlexibleResult
import Erdos142RadixValues
import Erdos142MaskedAsymptotic

/-! The 5/9 outer layer feeds ordinary quadratic radii into a flexible Rankin stack. -/

namespace Erdos142MaskedResult

open Filter Real Finset Erdos142General Erdos142FlexibleRadix Erdos142FlexibleResult
  Erdos142MultiAsymptotic Erdos142StackCounting

/-- Any outer layer of effective factor B may feed a certified sequence of
ordinary or alternating polynomial steps. -/
theorem outer_schedule {k n H J : ℕ} {s : ℕ → ℕ} {B : ℝ} (hB : 1<B)
    (hzero : s 0=0) (hs : Allowed k (n+1) s)
    (hfinite : ∀ᶠ b : ℕ in atTop, ∀ u N : ℕ, u^2≤b → N≤b^u → ∀ S : Finset ℕ,
      S⊆range (H*u*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*((u+1:ℕ):ℝ)^J*(H*u*b^2+1:ℕ)*B^u*r k N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+2 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t^(J+1)*exp (m*(2*log B*weight (radices s 1 n))^m⁻¹*t)*r k N := by
  let Bs := radices s 1 n
  have hc := certified_schedule (k:=k) (i:=1) (n:=n) (s:=s) (fun j _ hj => hs j (by omega))
  have posF : 0 < (2:ℝ)*4^n := by positivity
  apply (by
    simpa only [Bs,radices_length] using
      (Erdos142MaskedAsymptotic.optimize (Bs:=Bs) (f:=r k) (H:=H) (J:=J) hB
        posF (radices_gt_one s 1 n)) :
      (∀ᶠ b : ℕ in atTop, ∀ u N L : ℕ, u^2≤b → 0<N → N≤b^u →
        RadixStack Bs (H*u*b^2+1) L →
        (N:ℝ) ≤ (2*4^n)*((u+1:ℕ):ℝ)^J*B^u*L*r k N) → _)
  filter_upwards [hfinite] with b hb u N L hu hN hfit hstack
  let K := H*u*b^2+1
  have hK : 0<K := Nat.zero_lt_succ _
  obtain ⟨S,hsub,hS,hsize⟩ := exists_large_of_stack hstack hK hc
  have had : Admits k 2 0 S := by simpa [previous,nextAlt,hzero] using hS
  have hbound := hb u N hu hfit S hsub had
  have hinner : (K:ℝ) ≤ 4^n*(L:ℝ)*S.card := by
    have hh : K ≤ 4^n*L*S.card := by simpa only [Bs,radices_length] using hsize
    exact_mod_cast hh
  have hre : (N:ℝ)*S.card ≤ 2*((u+1:ℕ):ℝ)^J*K*B^u*r k N := hbound
  apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ (by exact_mod_cast hK)
  calc
    (K:ℝ)*N ≤ (4^n*L*S.card)*(N:ℝ) := by gcongr
    _ = (4^n*L)*((N:ℝ)*S.card) := by ring
    _ ≤ (4^n*L)*(2*((u+1:ℕ):ℝ)^J*K*B^u*r k N) := by gcongr
    _ = _ := by ring

/-- Use the two-band four-term mask before any allowed sequence of inner layers. -/
theorem masked_schedule {k n : ℕ} {s : ℕ → ℕ} (hk : 4≤k)
    (hzero : s 0=0) (hs : Allowed k (n+1) s) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+2 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t^2*exp (m*(2*log (9/5)*weight (radices s 1 n))^m⁻¹*t)*r k N := by
  apply outer_schedule (J:=1) (H:=16) (by norm_num) hzero hs
  simpa only [pow_one] using Erdos142MaskedPacking.eventually_masked hk

/-- The one-dimensional synchronized mask removes the outer tag-count loss. -/
theorem synchronized_schedule {k n : ℕ} {s : ℕ → ℕ} {B : ℝ} (hB : 1<B)
    (hzero : s 0=0) (hs : Allowed k (n+1) s)
    (hfinite : ∀ᶠ b : ℕ in atTop, ∀ u N : ℕ, u^2≤b → N≤b^u → ∀ S : Finset ℕ,
      S⊆range (4*u*b^2+1) → Admits k 2 0 S →
      (N:ℝ)*S.card ≤ 2*(4*u*b^2+1:ℕ)*B^u*r k N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+2 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t*exp (m*(2*log B*weight (radices s 1 n))^m⁻¹*t)*r k N := by
  simpa only [Nat.zero_add,pow_one] using outer_schedule (J:=0) (H:=4) hB hzero hs
    (by simpa only [pow_zero,mul_one] using hfinite)

/-- A stronger outer coefficient at every fixed progression length k≥4,
with all remaining radices specified by ordinary polynomial finite differences. -/
theorem every_length {k : ℕ} (hk : 4≤k) :
    let n := Nat.clog 2 k - 2
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let m : ℝ := (n+2 : ℕ)
      let t := (log N)^m⁻¹
      (N:ℝ) ≤ C*t^2*exp (m*(2*log (9/5)*weight (radices (fun _ => 0) 1 n))^m⁻¹*t)*r k N := by
  have hi : 1<Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using hk.trans_lt' (by decide : 2<4))
  have eq : Nat.clog 2 k-2+1=Nat.clog 2 k-1 := by omega
  apply masked_schedule hk rfl
  exact plain_allowed (eq ▸ Nat.pow_pred_clog_lt_self 2 (by omega))

/-- The maximal alternating schedule keeps all layers at lengths that are
at least four times the largest digit degree. -/
def alternating (i : ℕ) := 2^i-1

theorem alternating_allowed {k n : ℕ} (hk : 2^(n+2)≤k) : Allowed k (n+1) alternating := by
  intro i hi
  have pos : 0<2^i := by positivity
  have prior : previous alternating i ≤ alternating i := by
    cases i with
    | zero => simp [previous,alternating]
    | succ j =>
      change nextAlt (2^j) (2^j-1) ≤ 2^(j+1)-1
      have h : 0<2^j := by positivity
      rw [pow_succ']
      unfold nextAlt
      split <;> omega
  have size : 4*2^i≤k := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤n+2 by omega)
    apply le_trans _ hk
    simpa [pow_add,Nat.mul_comm] using hh
  refine ⟨prior,Nat.sub_le _ _,?_⟩
  by_cases e : 2^i-1=0 <;> simp only [samples,alternating,e,ite_true,ite_false] <;> omega

/-- Endpoint estimates written with the explicit list of inner radix factors. -/
def Endpoint (k : ℕ) (B : ℝ) (Bs : List ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
    let m : ℝ := (Bs.length+2 : ℕ)
    let t := (log N)^m⁻¹
    (N:ℝ) ≤ C*t*exp (m*(2*log B*weight Bs)^m⁻¹*t)*r k N

theorem eight_endpoint {k : ℕ} (hk : 8≤k) : Endpoint k (7/4) [3] := by
  have hl : radices alternating 1 1=[3] := by
    change [radix 2 1]=[3]
    rw [radix_two_one]
  have h := synchronized_schedule (n:=1) (s:=alternating) (B:=(7/4)) (by norm_num) rfl
    (alternating_allowed hk) (Erdos142SyncPacking.eventually_sync_eight hk)
  simpa only [Endpoint,hl,List.length_cons,List.length_nil] using h

theorem sixteen_endpoint {k : ℕ} (hk : 16≤k) : Endpoint k (45/28) [3,11] := by
  have hl : radices alternating 1 2=[3,11] := by
    change [radix 2 1,radix 4 3]=[3,11]
    rw [radix_two_one,radix_four_three]
  have h := synchronized_schedule (n:=2) (s:=alternating) (B:=(45/28)) (by norm_num) rfl
    (alternating_allowed hk) (Erdos142SyncPacking.eventually_sync_sixteen hk)
  simpa only [Endpoint,hl,List.length_cons,List.length_nil] using h

/-- At large progression lengths the outer inverse density can approach one
even with the full number of alternating layers. -/
theorem near_one_outer {B : ℝ} (hB : 1<B) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^(n+2)≤k → Endpoint k B (radices alternating 1 n) := by
  filter_upwards [Erdos142SyncPacking.eventually_sync_near_one B hB] with k hfin n hk
  simpa only [Endpoint,radices_length] using
    synchronized_schedule (n:=n) (s:=alternating) hB rfl (alternating_allowed hk) hfin

end Erdos142MaskedResult
