import Erdos142PeriodicWindows
import Erdos142PrimeDilation
import Mathlib.NumberTheory.Bertrand

/-! # Periodic density and growing progression length

Keeping all but one residue of a prime no larger than the progression
length gives a uniform comparison without a regularity assumption.
-/
noncomputable section
namespace Erdos142PrimeWindows
open Finset Filter Erdos142General Erdos142General.Periodic
open scoped Topology

/-- A prime residue lift can be iterated before the periodic repetition.
The cutoff enters only through the length of the final gap. -/
theorem padding {k p N : ℕ} (hp : p.Prime) (hpk : p≤k) (hn : 0<N) (j D : ℕ) :
    ((p-1 : ℕ):ℝ)^j*r k N ≤ ((p:ℝ)^j*N+D)*rho k D := by
  have many (i : ℕ) : (p-1)^i*r k N≤r k (p^i*N) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left (p-1) ih).trans (Erdos142PrimeDilation.prime_dilation hp hpk (p^i*N))
  have pos : 0<p^j*N+D := by have := Nat.mul_pos (pow_pos hp.pos j) hn; omega
  have fill := unrestricted_lower (k:=k) (n:=p^j*N) (D:=D) (hp.pos.trans_le hpk) pos
  have b := (div_le_iff₀ (by exact_mod_cast pos : 0<((p^j*N+D:ℕ):ℝ))).mp fill
  push_cast at b
  exact (show ((p-1:ℕ):ℝ)^j*r k N≤r k (p^j*N) by exact_mod_cast many j).trans
    (by simpa only [mul_comm (rho k D)] using b)

/-- With the step cutoff equal to the interval length the error is at
most 2/(p+1) of the unrestricted maximum, for every interval length. -/
theorem prime {k p N : ℕ} (hp : p.Prime) (hpk : p≤k) (hn : 0<N) :
    ((p:ℝ)-1)*r k N≤((p:ℝ)+1)*N*rho k N := by
  have h := padding hp hpk hn 1 N
  rw [pow_one,pow_one,Nat.cast_sub (by have := hp.one_lt; omega : 1≤p),Nat.cast_one] at h
  convert h using 1
  ring

/-- The relative error of the periodic expression at length N is at most
4/(k+2), uniformly in all positive N. -/
theorem uniform {k N : ℕ} (hk : 3≤k) (hn : 0<N) :
    0≤1-(N:ℝ)*rho k N/r k N ∧
    1-(N:ℝ)*rho k N/r k N≤4/((k:ℝ)+2) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  have kp : p≤k := by omega
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have rp : 0<(r k N:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) hn
  have bound := (le_div_iff₀ np).mp (show rho k N≤(r k N:ℝ)/N from at_same_length (by omega) hn)
  have upper : (N:ℝ)*rho k N/r k N≤1 := (div_le_one rp).mpr (by linarith)
  have one := prime hp kp hn
  let t := (N:ℝ)*rho k N/r k N
  have scale : t*r k N=(N:ℝ)*rho k N := by dsimp [t]; field_simp
  have opp : (p:ℝ)-1≤(p+1)*t := by
    apply le_of_mul_le_mul_right (a:=(r k N:ℝ)) _ rp
    rw [mul_assoc,scale]
    linarith only [one]
  have pp : 0<(p:ℝ)+1 := by positivity
  have kr : 0<(k:ℝ)+2 := by positivity
  have size : (k:ℝ)≤2*p := by exact_mod_cast (show k≤2*p by omega)
  refine ⟨sub_nonneg.mpr upper,?_⟩
  change 1-t≤_
  calc
    _ ≤ 2/((p:ℝ)+1) := (le_div_iff₀ pp).mpr (by nlinarith only [opp])
    _ ≤ _ := (div_le_div_iff₀ pp kr).mpr (by linarith only [size])

/-- Uniformity permits an arbitrary choice of positive interval lengths
as the forbidden progression length tends to infinity. -/
theorem growing (N : ℕ→ℕ) (hn : ∀k,0<N k) :
    Tendsto (fun k : ℕ=>(N k:ℝ)*rho k (N k)/r k (N k)) atTop (𝓝 1) := by
  have small : Tendsto (fun k : ℕ=>4/((k:ℝ)+2)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds)
  have err : Tendsto (fun k : ℕ=>1-(N k:ℝ)*rho k (N k)/r k (N k)) atTop (𝓝 0) :=
    Tendsto.squeeze' tendsto_const_nhds small
      (by filter_upwards [eventually_ge_atTop 3] with k large; exact (uniform large (hn k)).1)
      (by filter_upwards [eventually_ge_atTop 3] with k large; exact (uniform large (hn k)).2)
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub err

/-- The cutoff-one periodic density is exact. At N=1 the relative error
is consequently 1/k, giving the order of the uniform bound in k. -/
theorem unit {k : ℕ} (hk : 2≤k) : rho k 1=((k:ℝ)-1)/k := by
  have pk : 0<k := by omega
  have den : k-1+1=k := by omega
  have free : APFree k (range (k-1)) := by
    intro a d ts
    have lt := mem_range.mp (ts (k-1) (by omega))
    by_contra! h
    have lo := Nat.mul_le_mul_left (k-1) (show 1≤d by omega)
    omega
  have lo : k-1≤r k (k-1) := by simpa using le_r Subset.rfl free
  have hi : r k k≤k-1 := by
    obtain ⟨A,fit,fr,sz⟩ := r_spec pk k
    by_contra! large
    have eq := eq_of_subset_of_card_le fit (by rw [card_range,sz]; omega)
    have no := fr 0 1 (by intro j hj; simpa [eq] using hj)
    omega
  have lhs := unrestricted_lower (k:=k) (n:=k-1) (D:=1) pk (by omega)
  have rhs := unrestricted_upper (D:=1) hk
  simp only [Nat.mul_one,den] at rhs lhs
  have p : 0≤(k:ℝ) := by positivity
  have cast : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  rw [←cast]
  exact le_antisymm (rhs.trans (div_le_div_of_nonneg_right (by exact_mod_cast hi) p))
    ((div_le_div_of_nonneg_right (by exact_mod_cast lo) p).trans lhs)

end Erdos142PrimeWindows
