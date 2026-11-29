import Erdos142EnergySwitch
import Erdos142KMPeriods

/-! Local density gain from a smoothed majorant with logarithmic walk length. -/

noncomputable section
namespace Erdos142EnergyPeriods
open Finset ZMod Erdos142AlmostPeriods Erdos142Bohr Erdos142BohrGeometry
open Erdos142BohrStep Erdos142LocalChang Erdos142EnergySwitch
open Erdos142KMPeriods
open scoped Pointwise
variable {P : ℕ} [NeZero P]

def words (j h : ℕ) := (2^32*(h+20)^2)*(j+3)
def budget (j h : ℕ) := 100*((j+1)*words j h+2)

theorem sample_ok (j h : ℕ) {L M : ℝ} (hM : 0≤M) (hL : L≤(2:ℝ)^(j+1)*M) :
    2*(3*((j+3:ℕ):ℝ)/words j h)^(j+3)*L ≤ M*(1/(4096*(h+20:ℝ)))^(2*(j+3)) := by
  let δ : ℝ := 1/(4096*((h:ℝ)+20))
  let p := j+3
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hn : 0<(words j h:ℝ) := by unfold words; positivity
  have b : 2*(3*(p:ℝ)/words j h)≤δ^2 := by
    rw [mul_div_assoc',div_le_iff₀ hn]
    dsimp [δ,p,words]
    push_cast
    field_simp
    nlinarith [sq_nonneg ((h:ℝ)+20), mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ((h:ℝ)+20))]
  have pw := pow_le_pow_left₀ (by positivity : 0≤2*(3*(p:ℝ)/words j h)) b p
  rw [mul_pow,←pow_mul] at pw
  have sm : 2*(2:ℝ)^(j+1)≤(2:ℝ)^p := by
    dsimp [p]; simp only [pow_add]; norm_num; linarith [show 0≤(2:ℝ)^j by positivity]
  change 2*(3*(p:ℝ)/words j h)^p*L≤M*δ^(2*p)
  calc
    _ ≤ 2*(3*(p:ℝ)/words j h)^p*((2:ℝ)^(j+1)*M) := by gcongr
    _ = M*((2*2^(j+1))*(3*(p:ℝ)/words j h)^p) := by ring
    _ ≤ M*((2:ℝ)^p*(3*(p:ℝ)/words j h)^p) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left pw hM

theorem budget_le {j h : ℕ} (hj : j≤10^5*(h+1)^2) : budget j h ≤ 10^32*(h+1)^6 := by
  let H := h+1
  have hH : 1≤H^2 := Nat.one_le_pow _ _ (by dsimp [H]; omega)
  have hJ : j+3≤200000*H^2 := by change j≤100000*H^2 at hj; omega
  have hh : h+20≤20*H := by dsimp [H]; omega
  have jp : 0<(h+20)^2*(j+3)^2 := by positivity
  have u : (j+1)*words j h ≤ 2^32*((h+20)^2*(j+3)^2) := by
    unfold words
    calc
      _ ≤ (j+3)*((2^32*(h+20)^2)*(j+3)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have r : budget j h ≤ 10^12*((h+20)^2*(j+3)^2) := by unfold budget; omega
  apply r.trans
  calc
    _ ≤ 10^12*((20*H)^2*(200000*H^2)^2) := by gcongr
    _ = (10^12*(20^2*200000^2))*H^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem radius_le {h d : ℕ} {u : ℝ} (hu : 0≤u) :
    u*(1/2:ℝ)^(10^7*(h+1):ℕ) / (((d:ℝ)+1)*10^45*((h:ℝ)+1)^6) ≤
      u*((1/2:ℝ)^h)^2/10000*tolerance h/(400000*((d:ℝ)+1)*(10^32*((h:ℝ)+1)^6)) := by
  have hi : h*2+(h+13) ≤ 10^7*(h+1) := by change _≤10000000*(h+1); omega
  have pw := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) hi
  rw [pow_add (1/2:ℝ) (h*2) (h+13),pow_mul (1/2:ℝ) h 2] at pw
  change (1/2:ℝ)^(10^7*(h+1):ℕ) ≤ ((1/2:ℝ)^h)^2*tolerance h at pw
  have c : 10000*(400000*((d:ℝ)+1)*(10^32*((h:ℝ)+1)^6)) ≤ ((d:ℝ)+1)*10^45*((h:ℝ)+1)^6 := by
    nlinarith only [show 0≤((d:ℝ)+1)*((h:ℝ)+1)^6 by positivity]
  have vz : 0≤tolerance h := by unfold tolerance; positivity
  calc
    _ ≤ u*(((1/2:ℝ)^h)^2*tolerance h)/(10000*(400000*((d:ℝ)+1)*(10^32*((h:ℝ)+1)^6))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left pw hu) (by positivity) c
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- The rank cost now has degree six in the dyadic density deficit, and the phase
tolerance depends only on that deficit. -/
theorem gain (Γ A M Z L : Finset (ZMod P)) {r ε : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hε : 0<ε) (hε1 : ε≤1) (reg : Regular Γ r ε) (j h : ℕ) (hj : j≤10^5*(h+1)^2)
    (hA : A.Nonempty) (hM : M.Nonempty) (hZ : Z.Nonempty) (hL : L.card≤2^(j+1)*M.card)
    (hsum : (Z+bohr Γ r).card≤2^(j+1)*Z.card)
    {T : ℝ} (hT : 0≤T) (high : ∀d∈L,T≤count A d) (hit : 1-1/128≤average M (avg L Z) 0) :
    ∃ (Λ : Finset (ZMod P)) (b : ℝ) (y : ZMod P), Λ.card≤Γ.card+10^32*(h+1)^6 ∧
      r*ε*tolerance h/(400000*((Γ.card:ℝ)+1)*(10^32*((h:ℝ)+1)^6))≤b ∧
      b≤1 ∧ Regular Λ b ε ∧
      (1-1/128-1/1024)*T/A.card-((1/2:ℝ)^h)/1024 ≤ avg A (bohr Λ b) y := by
  let p := j+3
  let n := words j h
  let δ : ℝ := 1/(4096*((h:ℝ)+20))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hs : (bohr Γ r).Nonempty := ⟨0,zero_mem Γ hr.le⟩
  have hn : p≤n := Nat.le_mul_of_pos_left _ (by change 0<2^32*(h+20)^2; positivity)
  have vol : (L.card:ℝ) ≤ (2:ℝ)^(j+1)*M.card := by exact_mod_cast hL
  obtain ⟨X,hX,sizeX,almost⟩ := almost_periods (by dsimp [p]; omega : 0<p) hn Z M L
    (bohr Γ r) hZ hM hs δ hδ.le (sample_ok j h (by positivity) vol)
  let l := (j+1)*n+1
  let ξ := (1/2:ℝ)^l
  have dense : ξ*(bohr Γ r).card≤(X.card:ℝ) := cluster_density sizeX hZ.card_pos hsum
  have rp : 0<ξ := by unfold ξ; positivity
  have νp : 0<tolerance h := by unfold tolerance; positivity
  have ν1 : tolerance h≤1 := by unfold tolerance; exact pow_le_one₀ (by norm_num) (by norm_num)
  have nc : X.Nonempty := card_pos.mp (by
    exact_mod_cast (mul_pos rp (by exact_mod_cast hs.card_pos : 0<((bohr Γ r).card:ℝ))).trans_le dense)
  have rb : rankBudget ξ≤10^32*(h+1)^6 := (rank_budget_power l).trans (budget_le hj)
  obtain ⟨Λ,b,rnk,lo,hi,regb,phase⟩ := refine_regular Γ X hr hr1 hε hε1 rp νp ν1 reg hX dense rb
  push_cast at lo
  have bp : 0<b := lt_of_lt_of_le (by positivity) lo
  obtain ⟨y,gy⟩ := switched_increment A M Z L X (bohr Λ b) hA hM hZ nc ⟨0,zero_mem Λ bp.le⟩
    hT νp.le (h+15) high hit almost (fun z hz k hk => phase k hk (-z) (neg_mem.mpr hz))
  refine ⟨Λ,b,y,rnk,by convert lo using 1 <;> norm_num,hi,regb,?_⟩
  have a : ((h+15:ℕ):ℝ)*(2*δ)≤1/1024 := by dsimp [δ]; push_cast; field_simp; linarith
  have v : tolerance h+2*((1:ℝ)/2)^(h+15) ≤ (1/2:ℝ)^h/1024 := by
    simp only [tolerance,pow_add]
    norm_num
    linarith [show 0≤(1/2:ℝ)^h by positivity]
  have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [a] : 1-1/128-1/1024 ≤ 1-1/128-((h+15:ℕ):ℝ)*(2*δ)) hT) (Nat.cast_nonneg (α:=ℝ) A.card)
  linarith only [m,v,gy]

end Erdos142EnergyPeriods
