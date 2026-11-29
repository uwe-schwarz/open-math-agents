import Erdos142BohrAverages
import Erdos142BohrGeometry
import Erdos142BohrIncrement
import Erdos142BohrLocal
import Erdos142BohrUnits

/-! # One iteration of the density increment on a regular Bohr set -/

noncomputable section
namespace Erdos142BohrStep

open Finset Erdos142Bohr Erdos142BohrAverages Erdos142BohrGeometry
open scoped Pointwise
variable {P : ℕ} [NeZero P]

def Regular (Γ : Finset (ZMod P)) (r ε : ℝ) : Prop :=
  let e := ε/(32*((Γ.card:ℝ)+1))
  ((bohr Γ ((1+e)*r) \ bohr Γ ((1-e)*r)).card : ℝ) ≤ ε*(bohr Γ r).card

theorem regular_empty (r ε : ℝ) (hε : 0≤ε) : Regular (P:=P) ∅ r ε := by
  simp [Regular,bohr]
  positivity

omit [NeZero P] in
theorem near_avg_le (A B C : Finset (ZMod P)) (x y : ZMod P) :
    avg (near A B x) C y ≤ avg A C (x+y) := by
  classical
  simp only [avg_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z _
  by_cases hz : y-z ∈ near A B x
  · have ha : x+y-z ∈ A := by simpa [add_sub_assoc] using (mem_near.mp hz).2
    simp [ind,hz,ha]
  · simp [ind,hz]; split <;> norm_num

theorem poscard (Γ : Finset (ZMod P)) {r : ℝ} (hr : 0≤r) :
    0 < ((bohr Γ r).card:ℝ) := by
  exact_mod_cast (Finset.card_pos.mpr ⟨0,zero_mem Γ hr⟩)

/-- The upper part of the regular annulus has the same leakage bound. -/
theorem outer {Γ : Finset (ZMod P)} {r ε : ℝ} (hr : 0≤r) (hε : 0≤ε)
    (hreg : Regular Γ r ε) :
    ((bohr Γ ((1+ε/(32*((Γ.card:ℝ)+1)))*r) \ bohr Γ r).card : ℝ) ≤
      ε*(bohr Γ r).card := by
  apply le_trans _ hreg
  apply Nat.cast_le.mpr
  apply card_le_card
  apply sdiff_subset_sdiff Subset.rfl
  apply bohr_mono
  have he : 0≤ε/(32*((Γ.card:ℝ)+1)) := by positivity
  nlinarith [mul_nonneg he hr]

theorem choose_regular (Γ : Finset (ZMod P)) {r s ε : ℝ}
    (hr : 0<r) (hs : 0<s) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ r', s*r ≤ r' ∧ r' ≤ (2*s)*r ∧ Regular Γ r' ε := by
  obtain ⟨r',hl,hh,hreg⟩ := exists_regular Γ (ρ:=(2*s)*r) (by positivity) hε hε1
  exact ⟨r',by linarith,hh,hreg⟩

theorem absorb {Γ : Finset (ZMod P)} {r b ε : ℝ}
    (h : b ≤ (ε/(32*((Γ.card:ℝ)+1)))*r)
    {x y : ZMod P} (hx : x ∈ bohr Γ r) (hy : y ∈ bohr Γ b) :
    x+y ∈ bohr Γ ((1+ε/(32*((Γ.card:ℝ)+1)))*r) :=
  bohr_mono Γ (by linarith) (add_mem hx hy)

private theorem contains_smaller {Γ Γ' : Finset (ZMod P)} (hΓ : Γ⊆Γ')
    {b : ℝ} : bohr Γ' b ⊆ bohr Γ b :=
  fun _ hx => mem_bohr.mpr (fun _ hg => mem_bohr.mp hx _ (hΓ hg))

theorem lower_size (Γ : Finset (ZMod P)) {r r' s : ℝ}
    (hr : 0<r) (hs : 0<s) (h : r*s^16 ≤ r') (h' : r'≤1) :
    (r*s^16/4)^(Γ.card+1)*(P:ℝ) ≤ ((bohr Γ r').card:ℝ) := by
  have hp : 0<r*s^16 := by positivity
  have hh : 0<r' := hp.trans_le h
  apply le_trans _ (card_lower Γ hh h')
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (r*s^16/4)^(Γ.card+1) = (r*s^16/4)^Γ.card*(r*s^16/4) := pow_succ _ _
    _ ≤ (r*s^16/4)^Γ.card*1 := by gcongr; linarith
    _ ≤ (r'/4)^Γ.card := by rw [mul_one]; gcongr


open Erdos142BohrLocal

set_option maxHeartbeats 2500000 in
private theorem step_core (A : Finset (ZMod P)) (hA : ThreeAPFree (A : Set (ZMod P)))
    (hinj : Function.Injective (fun h : ZMod P => -(2*h)))
    (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α a : ℝ)
    (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (haα : a≤α) (hα1 : α≤1) (hreg : Regular Γ r (a^2/10000))
    (hstart : α≤avg A (bohr Γ r) x)
    (transport : ∀ b, Regular Γ b (a^2/10000) →
      ∃ Γ' : Finset (ZMod P), Γ'.card ≤ Γ.card+1 ∧ Regular Γ' b (a^2/10000) ∧
        bohr Γ' b = negDouble (bohr Γ b)) :
    let s := a^2/((10^8:ℝ)*((Γ.card:ℝ)+1))
    (r*s^16/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card ≤ Γ.card+1 ∧ r*s^16≤r' ∧ r'≤1 ∧ Regular Γ' r' (a^2/10000) ∧
      α+α^2/10^5 ≤ avg A (bohr Γ' r') x' := by
  classical
  let d : ℝ := (Γ.card:ℝ)+1
  let ε := a^2/10000
  let g := α^2/10000
  let s := a^2/((10^8:ℝ)*d)
  let e := ε/(32*d)
  let tiny := r*s^16
  change (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2 ∨ _
  by_cases small : (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2
  · exact Or.inl small
  right
  have hd : 1≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) Γ.card]
  have hd' : 0<d := by linarith only [hd]
  have haa : a^2≤a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (haα.trans hα1))]
  have hε : 0<ε := by dsimp [ε]; positivity
  have hα : 0<α := ha.trans_le haα
  have hαsq : α^2≤α := by nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr hα1)]
  have hεg : ε≤g := by
    dsimp [ε,g]
    nlinarith only [sq_le_sq' (by linarith only [ha,haα] : -α≤a) haα]
  have hgpos : 0<g := hε.trans_le hεg
  have hε1 : ε≤1 := by dsimp [ε]; linarith only [haa,haα,hα1]
  have hs : 0<s := by dsimp [s]; positivity
  have hs1 : s≤1/32 := by dsimp [s]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [haa,haα,hα1,hd]
  have he : 4*s≤e := by
    dsimp [e,s,ε]
    field_simp
    nlinarith only [sq_nonneg a]
  have low : tiny ≤ s^4*r := by
    dsimp [tiny]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hr.le
    exact pow_le_pow_of_le_one hs.le (by linarith only [hs1]) (by norm_num)
  obtain ⟨r₀,r₀lo,r₀hi,reg₀⟩ := choose_regular Γ hr hs hε hε1
  have p₀ : 0<r₀ := (mul_pos hs hr).trans_le r₀lo
  obtain ⟨r₁,r₁lo,r₁hi,reg₁⟩ := choose_regular Γ p₀ hs hε hε1
  have p₁ : 0<r₁ := (mul_pos hs p₀).trans_le r₁lo
  obtain ⟨rh,rhlo,rhhi,regh⟩ := choose_regular Γ p₁ hs hε hε1
  have ph : 0<rh := (mul_pos hs p₁).trans_le rhlo
  have short {b z : ℝ} (hz : 0≤z) (hh : b≤(2*s)*z) : b≤z :=
    hh.trans (by nlinarith only [mul_nonneg (show 0≤1-2*s by linarith only [hs1]) hz])
  have l₀ := short hr.le r₀hi
  have l₁ := short p₀.le r₁hi
  have lh := short p₁.le rhhi
  have floor_r : tiny ≤ s*rh := by
    apply low.trans
    calc
      s^4*r = s*(s*(s*(s*r))) := by ring
      _ ≤ s*rh := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left r₀lo hs.le).trans r₁lo) hs.le).trans rhlo) hs.le
  have minH : tiny≤rh := floor_r.trans (short ph.le (by nlinarith only [mul_nonneg hs.le ph.le]))
  have min₁ := minH.trans lh
  have min₀ := min₁.trans l₁
  have leak (b : ℝ) (hb : 0≤b) (reg : Regular Γ b ε) :
      ((bohr Γ ((1+e)*b) \ bohr Γ b).card:ℝ) ≤ ε*(bohr Γ b).card :=
    outer hb hε.le reg
  have leakg (b : ℝ) (hb : 0≤b) (reg : Regular Γ b ε) :
      ((bohr Γ ((1+e)*b) \ bohr Γ b).card:ℝ) ≤ g*(bohr Γ b).card :=
    (leak b hb reg).trans (mul_le_mul_of_nonneg_right hεg (poscard Γ hb).le)
  have nested {u v z : ℝ} (hz : 0≤z) (h : u≤(2*s)*z) (hv : v≤2*u) :
      v≤e*z := by nlinarith only [h,hv,mul_le_mul_of_nonneg_right he hz]
  let old := near A (bohr Γ r) x
  have oldmass : α*(bohr Γ r).card≤(old.card:ℝ) := by
    rw [avg_eq_near x (fun _ => neg_mem.mpr)] at hstart
    exact (le_div_iff₀ (poscard Γ hr.le)).mp hstart
  have hs₀ : ∀ u∈old,∀v∈bohr Γ r₀, u+v∈bohr Γ ((1+e)*r) :=
    fun _ hu _ hv => absorb (nested hr.le r₀hi (by linarith only [p₀] : r₀≤2*r₀)) (mem_near.mp hu).1 hv
  have hs₁ : ∀ u∈old,∀v∈bohr Γ r₁, u+v∈bohr Γ ((1+e)*r) :=
    fun _ hu _ hv => hs₀ _ hu _ (bohr_mono Γ l₁ hv)
  have ne (b : ℝ) (hb : 0≤b) : (bohr Γ b).Nonempty := ⟨0,zero_mem Γ hb⟩
  have close (b : ℝ) (y : ZMod P) (hl : tiny≤b) (hu : b≤r) (reg : Regular Γ b ε)
      (hg : α+g<avg old (bohr Γ b) y) :
      ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
        Γ'.card ≤ Γ.card+1 ∧ tiny≤r' ∧ r'≤1 ∧ Regular Γ' r' ε ∧
        α+α^2/10^5 ≤ avg A (bohr Γ' r') x' := by
    refine ⟨Γ,b,x+y,by omega,hl,hu.trans hr1,reg,?_⟩
    have hi := near_avg_le A (bohr Γ r) (bohr Γ b) x y
    dsimp [old,g] at hg
    linarith only [hg,hi,sq_nonneg α]
  obtain hg | ⟨y,_,h₁,h₂⟩ := two_scales (ne r hr.le) (ne r₀ p₀.le) (ne r₁ p₁.le)
    hs₀ hs₁ oldmass (leakg _ hr.le hreg)
  · obtain ⟨y,_,hg|hg⟩ := hg
    · exact close r₀ y min₀ l₀ reg₀ hg
    · exact close r₁ y min₁ (l₁.trans l₀) reg₁ hg
  let c := x+y
  let A1 := near A (bohr Γ r₀) c
  let D := near A (bohr Γ r₁) c
  let β := (D.card:ℝ)/(bohr Γ r₁).card
  have density (b : ℝ) (hb : 0<b) (hl : α-3*g ≤ avg old (bohr Γ b) y) :
      (α-3*g)*(bohr Γ b).card ≤ ((near A (bohr Γ b) c).card:ℝ) := by
    have h := hl.trans (near_avg_le A (bohr Γ r) (bohr Γ b) x y)
    rw [avg_eq_near _ (fun _ => neg_mem.mpr)] at h
    exact (le_div_iff₀ (poscard _ hb.le)).mp h
  have hmass := density r₀ p₀ h₁
  have hDmass := density r₁ p₁ h₂
  have hβ : β*(bohr Γ r₁).card=D.card := div_mul_cancel₀ _ (ne_of_gt (poscard Γ p₁.le))
  have hβ1 : β≤1 := by
    apply div_le_one_of_le₀ _ (poscard Γ p₁.le).le
    exact_mod_cast card_le_card (near_subset A (bohr Γ r₁) c)
  have hdense : α-3*g≤β := (le_div_iff₀ (poscard Γ p₁.le)).mpr hDmass
  have big : 8≤α*(A1.card:ℝ) := by
    have hsize := lower_size Γ hr hs min₀ (l₀.trans hr1)
    have larg := (div_lt_iff₀ (sq_pos_of_pos ha)).mp (lt_of_not_ge small)
    have heps : a/2≤α-3*g := by dsimp [g]; linarith only [hαsq,haα,hα]
    have hB0 := (poscard Γ p₀.le).le
    change (α-3*g)*(bohr Γ r₀).card ≤ (A1.card:ℝ) at hmass
    have ht : (a/2)*(bohr Γ r₀).card ≤ (A1.card:ℝ) :=
      (mul_le_mul_of_nonneg_right heps hB0).trans hmass
    nlinarith only [larg,mul_le_mul_of_nonneg_right hsize (sq_nonneg a),
      mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_right haα (show 0≤(A1.card:ℝ) by positivity)]
  let H := bohr Γ rh
  let K := negDouble H
  obtain ⟨ΓK,cardK,regK,eqK⟩ := transport rh regh
  by_cases gain : ∃ z, α+3*g < avg A1 K z
  · obtain ⟨z,hz⟩ := gain
    refine ⟨ΓK,rh,c+z,cardK,minH,(lh.trans (l₁.trans l₀)).trans hr1,regK,?_⟩
    rw [eqK]
    have hi := near_avg_le A (bohr Γ r₀) K c z
    change α+3*g < avg (near A (bohr Γ r₀) c) K z at hz
    dsimp [g] at hz
    change _ ≤ avg A K (c+z)
    linarith only [hz,hi,sq_nonneg α]
  push Not at gain
  have hk : K.Nonempty := (ne rh ph.le).image _
  have hkcoord {z} (hz : z∈K) : z ∈ bohr Γ (rh+rh) := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    rw [Erdos142BohrGeometry.neg_mem,two_mul]
    exact add_mem hh hh
  have hAK : ∀u∈A1,∀z∈K, u+z∈bohr Γ ((1+e)*r₀) := by
    intro u hu z hz
    apply absorb _ (mem_near.mp hu).1 (hkcoord hz)
    exact nested p₀.le r₁hi (by linarith only [lh])
  have href : ∀v∈D,∀u∈A1,2 • v-u∈bohr Γ ((1+e)*r₀) := by
    intro v hv u hu
    have hv' := (mem_near.mp hv).1
    have hu' := neg_mem.mpr (mem_near.mp hu).1
    rw [two_nsmul,sub_eq_add_neg,add_comm (v+v)]
    exact absorb (nested p₀.le r₁hi (by linarith only : r₁+r₁≤2*r₁)) hu' (add_mem hv' hv')
  have hcount := counting_baseline (A1:=A1) (A2:=D) (α:=α) (η:=3*g)
    hk hAK
    (le_trans (leakg _ p₀.le reg₀) (by nlinarith only [mul_nonneg hgpos.le (poscard Γ p₀.le).le]))
    hmass (fun z _ => gain z) href (ha.trans_le haα).le hα1 (by positivity)
    (by dsimp [g]; nlinarith only [sq_nonneg α])
  have hBH : ∀ b∈bohr Γ r₁,∀h∈H, b+h∈bohr Γ ((1+e)*r₁) :=
    fun _ hb _ hh => absorb (nested p₁.le rhhi (by linarith only [ph] : rh≤2*rh)) hb hh
  have hfree : ∀u∈A1,∀v∈D,∀w∈A1,u+w=v+v→u=v := by
    intro u hu v hv w hw heq
    have ht := hA (mem_near.mp hu).2 (mem_near.mp hv).2 (mem_near.mp hw).2
      (by linear_combination heq)
    exact add_left_cancel ht
  obtain ⟨ξ,hfreq⟩ := local_frequency hinj (ne rh ph.le) (ne r₁ p₁.le) hα le_rfl hα1
    hβ1 hβ hdense big hBH (leakg _ p₁.le reg₁) hfree hcount
  let Γ' := insert ξ Γ
  obtain ⟨rc,rclo,rchi,regc⟩ := choose_regular Γ' ph hs hε hε1
  have pc : 0<rc := (mul_pos hs ph).trans_le rclo
  have lc := short ph.le rchi
  have sub : bohr Γ' rc ⊆ bohr Γ rh :=
    (contains_smaller (subset_insert _ _)).trans (bohr_mono Γ lc)
  have plus : bohr Γ r₁ + bohr Γ' rc ⊆ bohr Γ ((1+e)*r₁) := by
    intro z hz
    obtain ⟨b,hb,h,hh,rfl⟩ := Finset.mem_add.mp hz
    exact hBH b hb h (sub hh)
  have phase : ∀h∈bohr Γ' rc, ‖ZMod.stdAddChar (-(h*ξ))-1‖≤(1:ℝ)/2 := by
    intro h hh
    rw [show -(h*ξ)=ξ*(-h) by ring]
    have hh' := character_bound (mem_insert_self ξ Γ) (neg_mem.mpr hh)
    have hsmall : rc≤1/16 := by
      have h₁ : rh≤1 := (lh.trans (l₁.trans l₀)).trans hr1
      have hz := mul_le_mul_of_nonneg_left h₁ (by linarith only [hs] : 0≤2*s)
      linarith only [hz,hs1,rchi]
    nlinarith only [hh',mul_le_mul_of_nonneg_right Real.pi_le_four pc.le,
      hsmall]
  have bd : ((bohr Γ ((1+e)*r₁) \ bohr Γ r₁).card:ℝ) ≤
      (α^2/64)*(bohr Γ r₁).card/16 := by
    have h := leakg _ p₁.le reg₁
    dsimp [g] at h
    nlinarith only [h,mul_nonneg (sq_nonneg α) (poscard Γ p₁.le).le]
  obtain ⟨z,hz⟩ := fourier_increment ξ (near_subset A (bohr Γ r₁) c) (ne r₁ p₁.le)
    (show (bohr Γ' rc).Nonempty from ⟨0,zero_mem _ pc.le⟩) hβ
    (by positivity : 0<α^2/64) plus bd phase hfreq.le
  refine ⟨Γ',rc,c+z,card_insert_le _ _,floor_r.trans rclo,
    (lc.trans (lh.trans (l₁.trans l₀))).trans hr1,regc,?_⟩
  have hmain := near_avg_le A (bohr Γ r₁) (bohr Γ' rc) c z
  dsimp [g] at hdense
  change β+_ ≤ avg (near A (bohr Γ r₁) c) (bohr Γ' rc) z at hz
  linarith only [hdense,hz,hmain,sq_nonneg α]

open Erdos142BohrUnits

/-- A regular Bohr neighborhood either has reached the size cutoff or has a
regular refinement of rank at most one more and a quantitative density gain. -/
theorem one_step_quadratic [Fact P.Prime] (hp : 2<P) (A : Finset (ZMod P))
    (hA : ThreeAPFree (A : Set (ZMod P))) (a : ℝ) (ha : 0<a)
    (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ)
    (hr : 0<r) (hr1 : r≤1) (haα : a≤α) (hα1 : α≤1)
    (hreg : Regular Γ r (a^2/10000)) (hstart : α≤avg A (bohr Γ r) x) :
    let s := a^2/((10^8:ℝ)*((Γ.card:ℝ)+1))
    (r*s^16/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card ≤ Γ.card+1 ∧ r*s^16≤r' ∧ r'≤1 ∧ Regular Γ' r' (a^2/10000) ∧
      α+α^2/10^5 ≤ avg A (bohr Γ' r') x' := by
  apply step_core A hA (negDouble_inj hp) Γ r x α a ha hr hr1 haα hα1 hreg hstart
  intro b reg
  refine ⟨negDoubleFreq Γ,by rw [negDouble_freq_card hp]; omega,?_,(negDouble_bohr hp Γ b).symm⟩
  unfold Regular at reg ⊢
  simpa only [negDouble_freq_card hp, negDouble_diff_card hp, negDouble_bohr_card hp] using reg

/-- The increment in terms of a fixed initial density. -/
theorem one_step [Fact P.Prime] (hp : 2<P) (A : Finset (ZMod P))
    (hA : ThreeAPFree (A : Set (ZMod P))) (a : ℝ) (ha : 0<a)
    (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ)
    (hr : 0<r) (hr1 : r≤1) (haα : a≤α) (hα1 : α≤1)
    (hreg : Regular Γ r (a^2/10000)) (hstart : α≤avg A (bohr Γ r) x) :
    let s := a^2/((10^8:ℝ)*((Γ.card:ℝ)+1))
    (r*s^16/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2 ∨
    ∃ (Γ' : Finset (ZMod P)) (r' : ℝ) (x' : ZMod P),
      Γ'.card ≤ Γ.card+1 ∧ r*s^16≤r' ∧ r'≤1 ∧ Regular Γ' r' (a^2/10000) ∧
      α+a^2/10^5 ≤ avg A (bohr Γ' r') x' := by
  obtain cut | ⟨Δ,b,y,hcard,hlo,hhi,hregular,hgain⟩ :=
    one_step_quadratic hp A hA a ha Γ r x α hr hr1 haα hα1 hreg hstart
  · exact Or.inl cut
  refine Or.inr ⟨Δ,b,y,hcard,hlo,hhi,hregular,?_⟩
  nlinarith only [hgain,sq_le_sq' (by linarith only [ha,haα] : -α≤a) haα]

end Erdos142BohrStep
