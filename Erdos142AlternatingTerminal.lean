import Erdos142AlternatingSlab
import Erdos142AlternatingRectifier
import Erdos142PolynomialTerminal
import Erdos142SignedScale

/-! Terminal thin-shell construction for long alternating polynomial trajectories. -/

namespace Erdos142AlternatingTerminal

open Finset Filter Polynomial Real Erdos142FlexibleRadix Erdos142InnerPolynomial
  Erdos142PolynomialTerminal Erdos142AlternatingSlab Erdos142PolynomialShell

theorem alternating {k D a s : ℕ} (hD : 2≤D) (hk : 4*D≤k) (ha : a ≤ s) (hs : s ≤ D-1) :
    Erdos142SignedScale.Slab (Admits k D a) (radix D s) := by
  let K := 2^D
  let U := cost D
  have hU : 1≤U := cost_ge_one D
  have hUp : 0<U := zero_lt_one.trans_le hU
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨1/(8*(8192*U*(K:ℝ)^2)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with b hb n N hn hnb _ hfit
  obtain ⟨data⟩ := exists_slab_data (Nat.zero_lt_of_lt (one_lt_radix D s)) hK hU hn hb hnb hfit
  refine ⟨data.A,data.sub,?_,data.count⟩
  intro z hz hmem
  have fit (i : Fin n) : Fits k D s (fun j => data.x (z j) i) :=
    Erdos142AlternatingRectifier.rectify ha _ _ hz (data.off i) (data.freq i)
      (fun j hj => data.mask _ (hmem j hj) i)
      (fun j _ => data.congruent _ i)
  choose p q hp hq he using fit
  have hq' (i : Fin n) : (q i).natDegree≤D-2 := by
    apply (degree_lt_succ_iff _ _).mp
    apply (hq i).trans_le
    exact_mod_cast (show s ≤ D-2+1 by omega)
  have hcoord (i : Fin n) (j : ℕ) (hj : j<k) :
      trajectory p q j i=data.x (z j) i := (he i j hj).symm
  have hper := periodic hD hk z (fun j hj => (mem_range.mp (data.sub (hmem j hj))).le)
    p q hp hq' data.freq data.off data.R data.Δ data.lo data.width_pos.le data.small
    (fun j hj i => (hcoord i j hj) ▸ data.congruent (z j) i)
    (fun j hj => by simpa only [hcoord _ j hj] using data.slab _ (hmem j hj))
    data.separated
  unfold Flat
  split
  · rename_i hzero
    subst a
    exact constant_even (by omega) z hz hper
  · exact hper

end Erdos142AlternatingTerminal
