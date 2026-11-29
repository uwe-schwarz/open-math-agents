import Erdos142KMGeometry
import Erdos142KMPeriods

/-! The multiplicative density increment for a three-term-progression-free set. -/

noncomputable section
namespace Erdos142KMStep
open Finset Erdos142Bohr Erdos142BohrGeometry Erdos142BohrStep Erdos142BohrUnits
open Erdos142KMGeometry Erdos142KMPeriods Erdos142SiftIncrement
open scoped Pointwise
variable {P : ℕ} [Fact P.Prime]

/-- A cap either lies at the terminal size scale or gains a fixed fraction of its density.
The rank cost is polynomial in the logarithm of the inverse initial density. -/
theorem increment (hp : 2<P) (A : Finset (ZMod P)) (free : ThreeAPFree (A : Set (ZMod P)))
    (h : ℕ) (hh : 1≤h) (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ)
    (hr : 0<r) (hr1 : r≤1) (hα : (1/2:ℝ)^h ≤ α) (hα1 : α≤1)
    (reg : Regular Γ r (((1/2:ℝ)^h)^2/10000)) (hs : α≤avg A (bohr Γ r) x) :
    let a := (1/2:ℝ)^h
    let s := shrinkBase a Γ.card
    (r*s^16/4)^(Γ.card+1)*(P:ℝ) ≤ 10^5/a^2 ∨
    ∃ (Λ : Finset (ZMod P)) (b : ℝ) (y : ZMod P),
      Λ.card ≤ Γ.card+10^40*(h+1)^8 ∧
      r*(s^16*(1/2:ℝ)^(10^7*(h+1)^2:ℕ) / (((Γ.card:ℝ)+1)*10^45*((h:ℝ)+1)^8)) ≤ b ∧
      b≤1 ∧ Regular Λ b (a^2/10000) ∧ (1+1/10000)*α ≤ avg A (bohr Λ b) y := by
  let a := (1/2:ℝ)^h
  let s := shrinkBase a Γ.card
  let tiny := r*s^16
  let E : ℝ := a^2/10000
  have ap : 0<a := by dsimp [a]; positivity
  have al : a≤1 := hα.trans hα1
  have a2 : a^2≤1 := pow_le_one₀ ap.le al
  have ep : 0<E := by dsimp [E]; positivity
  have el : E≤1 := by dsimp [E]; linarith
  have sp : 0<s := by dsimp [s,shrinkBase]; positivity
  have tp : 0<tiny := by dsimp [tiny]; positivity
  let F := (1/2:ℝ)^(10^7*(h+1)^2:ℕ)
  let V := ((Γ.card:ℝ)+1)*10^45*((h:ℝ)+1)^8
  have vp : 0<V := by dsimp [V]; positivity
  have e : r*(s^16*F/V)=tiny*F/V := by
    change r*(s^16*F/V)=(r*s^16)*F/V
    rw [←mul_div_assoc,←mul_assoc]
  obtain small | early | ⟨D⟩ := prepare hp A free a ap Γ r x α hr hr1 hα hα1 reg hs
  · exact Or.inl small
  · obtain ⟨b,y,lo,hi,rb,gain⟩ := early
    right
    refine ⟨Γ,b,y,Nat.le_add_right ..,?_,hi,rb,?_⟩
    · change r*(s^16*F/V)≤b
      rw [e]
      apply le_trans _ lo
      apply (div_le_iff₀ vp).mpr
      apply mul_le_mul_of_nonneg_left _ tp.le
      have fl : F≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have vl : 1≤V := by
        dsimp [V]
        have d : 1≤(Γ.card:ℝ)+1 := by linarith [show 0≤(Γ.card:ℝ) by positivity]
        have H : 1≤(h:ℝ)+1 := by linarith [show 0≤(h:ℝ) by positivity]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le d (by norm_num))
          (one_le_pow₀ H)
      exact fl.trans vl
    · linarith only [gain,ap.trans_le hα]
  right
  obtain ⟨D⟩ := D
  let j := 3+h*sampleOrder D.β
  obtain ⟨hj,hvol,hsum⟩ := D.dyadic_size hh hα
  have jb : j≤10^5*(h+1)^2 := hj.trans (Nat.mul_le_mul_right _ (by decide))
  have rs : 0<D.rs := tp.trans_le D.radius_lo
  let ΓS := negDoubleFreq Γ
  have dcard : ΓS.card=Γ.card := negDouble_freq_card hp Γ
  have hM : (-D.Y).Nonempty := by simpa using D.Y_ne
  have vol : D.L.card≤2^(j+1)*(-D.Y).card := by simpa only [card_neg] using hvol
  obtain ⟨Λ,b,rnk,lo,hi,rb,period⟩ := periods ΓS D.Z (-D.Y) D.L rs D.radius_hi ep el
    D.regular j D.Z_ne hM vol hsum
  rw [dcard] at rnk lo
  have rp : (0:ℝ)<rank j := by unfold rank; positivity
  have tpos : 0<tolerance j := by unfold tolerance; positivity
  have bpos : 0<b := lt_of_lt_of_le (by positivity) lo
  have βp : 0<D.β := (mul_pos (by norm_num : (0:ℝ)<997/1000) (ap.trans_le hα)).trans_le D.β_lo
  have dp := density_increment D.core (bohr Λ b) D.Y D.Z D.L D.core_ne
    ⟨0,zero_mem _ bpos.le⟩ D.Y_ne D.Z_ne
    (T:=(1-1/128)*((17/16)*(D.β*D.core.card))) (δ:=1/128) (e:=1/128)
    (by positivity) D.high D.hit (by
      intro z hz
      simp only [fraction_average]
      simpa only [zero_add] using period 0 z hz)
  obtain ⟨y,gy⟩ := dp
  have gain := gy.trans (D.lift (bohr Λ b) y)
  have cp : (D.core.card:ℝ)≠0 := by exact_mod_cast D.core_ne.card_pos.ne'
  have ge : (1-(1/128:ℝ)-1/128)*((1-1/128)*(17/16*(D.β*D.core.card)))/D.core.card =
      (1-1/128-1/128)*((1-1/128)*(17/16))*D.β := by field_simp
  rw [ge] at gain
  refine ⟨Λ,b,D.center+y,rnk.trans (Nat.add_le_add_left ((rank_le jb).trans
    (Nat.mul_le_mul_right _ (by decide))) _),?_,hi,rb,?_⟩
  · change r*(s^16*F/V)≤b
    rw [e]
    apply (radius_le (d:=Γ.card) jb tp.le).trans
    apply le_trans _ lo
    change tiny*a^2/10000*tolerance j/(400000*((Γ.card:ℝ)+1)*rank j) ≤
      D.rs*(a^2/10000)*tolerance j/(400000*((Γ.card:ℝ)+1)*rank j)
    rw [mul_div_assoc tiny (a^2) 10000]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.radius_lo ep.le) tpos.le) (by positivity)
  · linarith only [gain,D.β_lo,ap.trans_le hα]

end Erdos142KMStep
