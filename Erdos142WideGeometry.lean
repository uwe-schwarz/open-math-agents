import Erdos142KMGeometry
import Erdos142EnergyPump

/-! Fixed-width regular Bohr neighborhoods for the initial sifting step.
Balancing against the enlarged neighborhood makes the cross terms exact. -/

noncomputable section
namespace Erdos142WideGeometry
open Finset Erdos142Bohr Erdos142BohrGeometry Erdos142BohrAverages Erdos142BohrStep
open Erdos142BohrUnits Erdos142MomentWeight Erdos142LocalUnbalancing Erdos142SiftIncrement
open Erdos142Sifting Erdos142Unbalancing Erdos142HolderLift
open scoped Pointwise
variable {P : ℕ} [Fact P.Prime]

def epsilon : ℝ := 1/10000
def shrink (d : ℕ) : ℝ := 1/(10^8*((d:ℝ)+1))

private theorem corr_exact (A E : Finset (ZMod P)) (d : ZMod P) (hd : ∀b∈A,b-d∈E) :
    corr (ind A) (ind E) d = A.card := by
  rw [corr_ind,filter_eq_self.mpr hd]

private theorem point_outer {A B E : Finset (ZMod P)} {β : ℝ}
    (sub : A⊆B) (hBE : B⊆E) (hB : B.Nonempty) (hβ : 0<β) (mass : β*B.card=A.card)
    (size : (E.card:ℝ)≤(1+epsilon)*B.card) (z : ZMod P) (hs : ∀b∈B,b-z∈E ∧ b+z∈E) :
    |(1+corr (balanced A E β) (balanced A E β) z/B.card) -
      corr (ind A) (ind A) z/(β^2*(B.card:ℝ))| ≤ (1/4:ℝ)/4 := by
  have bpos : 0<(B.card:ℝ) := by exact_mod_cast hB.card_pos
  have low : (B.card:ℝ)≤corr (ind E) (ind E) z := by
    rw [corr_ind]
    exact_mod_cast card_le_card (show B⊆E.filter (fun y => y-z∈E) from
      fun _ hy => mem_filter.mpr ⟨hBE hy,(hs _ hy).1⟩)
  have up : corr (ind E) (ind E) z ≤ (E.card:ℝ) := by rw [corr_ind]; exact_mod_cast card_filter_le _ _
  rw [corr_bal,corr_exact A E z (fun _ hb => (hs _ (sub hb)).1),
    corr_exact A E (-z) (fun _ hb => by simpa using (hs _ (sub hb)).2),←mass]
  have eq : 1+(corr (ind A) (ind A) z/β^2-β*B.card/β-β*B.card/β+
      corr (ind E) (ind E) z)/B.card - corr (ind A) (ind A) z/(β^2*(B.card:ℝ)) =
      (corr (ind E) (ind E) z-B.card)/B.card := by field_simp; ring
  rw [eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr low) bpos.le), div_le_iff₀ bpos]
  dsimp [epsilon] at size
  linarith

private theorem deficit_outer {A B E D : Finset (ZMod P)} {β : ℝ}
    (hβ : 0<β) (mass : β*B.card=A.card) (size : (E.card:ℝ)≤(1+epsilon)*B.card)
    (big : 8 ≤ β^2*(B.card:ℝ)) (hs : ∀v∈D,∀u∈A,2*v-u∈E)
    (free : ∀u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v) {v : ZMod P} (hv : v∈D) :
    rconv (balanced A E β) (balanced A E β) (2*v) ≤ -(B.card:ℝ)/2 := by
  have small : ((A.filter fun u => 2*v-u∈A).card:ℝ) ≤ 1 := by
    have hsub : (A.filter fun u => 2*v-u∈A) ⊆ {v} := by
      intro u hu
      obtain ⟨ua,uw⟩ := mem_filter.mp hu
      exact mem_singleton.mpr (free u ua v hv (2*v-u) uw (by ring))
    exact_mod_cast (card_le_card hsub).trans (by simp)
  have cap : ((A.filter (fun u => 2*v-u∈A)).card:ℝ)/β^2 ≤ B.card/8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hβ)).mpr
    nlinarith only [small,big]
  have ub : ((E.filter (fun u => 2*v-u∈E)).card:ℝ) ≤ E.card := by exact_mod_cast card_filter_le _ _
  rw [conv_bal,conv_ind,conv_ind,conv_ind,filter_eq_self.mpr (hs v hv),←mass,
    mul_div_cancel_left₀ _ hβ.ne']
  dsimp [epsilon] at size
  linarith

private theorem wide_sift {A B E D W C J : Finset (ZMod P)} {β : ℝ}
    (sub : A⊆B) (hBE : B⊆E) (hB : B.Nonempty) (hD : D.Nonempty)
    (hC : C.Nonempty) (hJ : J.Nonempty) (hβ : 0<β) (hβ1 : β≤1)
    (mass : β*B.card=A.card) (size : (E.card:ℝ)≤(1+epsilon)*B.card)
    (big : 8≤β^2*(B.card:ℝ)) (hs : ∀v∈D,∀u∈A,2*v-u∈E)
    (free : ∀u∈A,∀v∈D,∀w∈A,u+w=v+v→u=v)
    (hinj : Function.Injective (fun v : ZMod P => 2*v))
    (hsupp : ∀ x,0<weight C J x → ∀b∈B,b-x∈E ∧ b+x∈E)
    (hw : ∀v∈D,∀x,0<weight C J x → 2*v-x∈W) (hsize : (W.card:ℝ)≤(4/β)*D.card) :
    let n := Erdos142KMGeometry.sampleOrder β
    ∃ (u : ZMod P) (s : Fin n → ZMod P),
      let X := sift A C s
      let Y := sift A (J.image (fun b => b+u)) s
      (C.card:ℝ)*((17/16)*β)^n/4 ≤ X.card ∧
      (J.card:ℝ)*((17/16)*β)^n/4 ≤ Y.card ∧
      pairs X Y (fun d => if (diffCount A d:ℝ) ≤ (1-1/128)*((17/16)*(β^2*(B.card:ℝ))) then 1 else 0) ≤
        1/128*(X.card:ℝ)*Y.card := by
  have hpA : 0<(A.card:ℝ) := mass ▸ mul_pos hβ (by exact_mod_cast hB.card_pos)
  obtain ⟨hp,hr,_⟩ := order_bounds hβ hβ1
  have found := moment_of_deficit (f:=balanced A E β) hB hD
    (fun _ hv => deficit_outer hβ mass size big hs free hv)
    (fun x hx => point_outer sub hBE hB hβ mass size x (hsupp x hx))
    hinj (spectral C J) (nonneg C J) (total hC hJ) hw (order_even β)
    (hsize.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
  have out := Erdos142SiftShift.localized_sift A C J (card_pos.mp (by exact_mod_cast hpA))
    hC hJ (K:=β^2*(B.card:ℝ)) (T:=17/16)
    (mul_pos (sq_pos_of_pos hβ) (by exact_mod_cast hB.card_pos))
    (by norm_num) (by norm_num : 0<(1/128:ℝ)) (by norm_num) (by norm_num : 0<(1/128:ℝ))
    (by positivity : 0<64*order β) found
  have eq : (17/16)*(β^2*(B.card:ℝ))/A.card=(17/16)*β := by rw [←mass]; field_simp
  simpa only [eq,Erdos142KMGeometry.sampleOrder] using out

private theorem larger_card {Γ : Finset (ZMod P)} {r : ℝ} (hr : 0≤r)
    (reg : Regular Γ r epsilon) :
    ((bohr Γ ((1+epsilon/(32*((Γ.card:ℝ)+1)))*r)).card:ℝ)≤(1+epsilon)*(bohr Γ r).card := by
  let U := bohr Γ ((1+epsilon/(32*((Γ.card:ℝ)+1)))*r)
  let B := bohr Γ r
  have lim := outer hr (by norm_num [epsilon]) reg
  have cnt : (U.card:ℝ) ≤ ((U\B).card:ℝ)+B.card := by exact_mod_cast card_le_card_sdiff_add_card (s:=U) (t:=B)
  change ((U\B).card:ℝ)≤epsilon*B.card at lim
  change (U.card:ℝ)≤(1+epsilon)*B.card
  linarith

private theorem two_wide {A B U H J : Finset (ZMod P)} {α : ℝ}
    (hB : B.Nonempty) (hBU : B⊆U) (hH : H.Nonempty) (hJ : J.Nonempty)
    (hHsup : ∀a∈A,∀h∈H,a+h∈U) (hJsup : ∀a∈A,∀j∈J,a+j∈U)
    (hα : 0≤α) (mass : α*B.card ≤ (A.card:ℝ)) (hU : (U.card:ℝ)≤(1+epsilon)*B.card) :
    (∃ x∈U,α+α/1000<avg A H x ∨ α+α/1000<avg A J x) ∨
      ∃x∈U,α-3*(α/1000)≤avg A H x ∧ α-3*(α/1000)≤avg A J x := by
  classical
  by_cases h : ∃ x∈U,α+α/1000<avg A H x ∨ α+α/1000<avg A J x
  · exact Or.inl h
  right
  push Not at h
  have l : (1998/1000*α)*U.card ≤ 2*A.card := by
    have p := mul_le_mul_of_nonneg_left hU (show 0≤1998/1000*α by positivity)
    norm_num only [epsilon] at p
    nlinarith only [p,mass,mul_nonneg hα (Nat.cast_nonneg (α:=ℝ) B.card)]
  have ex : ∃x∈U,1998/1000*α≤avg A H x+avg A J x := by
    by_contra! no
    have p := sum_lt_sum_of_nonempty (hB.mono hBU) no
    rw [sum_add_distrib,mass_in hH hHsup,mass_in hJ hJsup] at p
    simpa [mul_comm] using (show False by
      simp only [sum_const,nsmul_eq_mul] at p
      linarith)
  obtain ⟨x,hx,lower⟩ := ex
  exact ⟨x,hx,by linarith [(h x hx).2],by linarith [(h x hx).1]⟩


/-- The two sifted sets occupy translates of the same regular neighborhood. -/
structure Data (A Γ : Finset (ZMod P)) (r α : ℝ) where
  core : Finset (ZMod P)
  Y : Finset (ZMod P)
  Z : Finset (ZMod P)
  center : ZMod P
  u : ZMod P
  β : ℝ
  c : ℝ
  rs : ℝ
  core_ne : core.Nonempty
  Y_ne : Y.Nonempty
  Z_ne : Z.Nonempty
  β_lo : (997/1000)*α≤β
  β_hi : β≤(1001/1000)*α
  β_one : β≤1
  c_lo : r*(shrink Γ.card)^3≤c
  c_pos : 0<c
  c_hi : c≤r
  c_reg : Regular (negDoubleFreq Γ) c epsilon
  rs_lo : shrink Γ.card*c≤rs
  rs_hi : rs≤(2*shrink Γ.card)*c
  rs_reg : Regular (negDoubleFreq Γ) rs epsilon
  Y_sub : Y⊆bohr (negDoubleFreq Γ) c
  Z_sub : Z⊆(bohr (negDoubleFreq Γ) c).image (fun z => z+u)
  Y_size : ((bohr (negDoubleFreq Γ) c).card:ℝ)*((17/16)*β)^(Erdos142KMGeometry.sampleOrder β)/4≤Y.card
  Z_size : ((bohr (negDoubleFreq Γ) c).card:ℝ)*((17/16)*β)^(Erdos142KMGeometry.sampleOrder β)/4≤Z.card
  mean : (33/32)*(β*core.card) ≤ pairs Y Z (fun d => (diffCount core d:ℝ))/((Y.card:ℝ)*Z.card)
  lift : ∀ C y, avg core C y ≤ avg A C (center+y)

private theorem mean_of_hit {A Y Z : Finset (ZMod P)} {β : ℝ} (hβ : 0<β)
    (hy : Y.Nonempty) (hz : Z.Nonempty)
    (bad : pairs Y Z (fun d => if (diffCount A d:ℝ)≤(1-1/128)*((17/16)*(β*A.card)) then 1 else 0) ≤
      1/128*(Y.card:ℝ)*Z.card) :
    (33/32)*(β*A.card) ≤ pairs Y Z (fun d => (diffCount A d:ℝ))/((Y.card:ℝ)*Z.card) := by
  let T := (1-1/128)*((17/16)*(β*A.card))
  let L := levelSet A Y Z T
  have hit := fraction_levelSet A Y Z hy hz bad
  have scale : 0≤T := by dsimp [T]; positivity
  have mp := mul_pos (show (0:ℝ)<Y.card by exact_mod_cast hy.card_pos)
    (show (0:ℝ)<Z.card by exact_mod_cast hz.card_pos)
  have l : (1-1/128)*((Y.card:ℝ)*Z.card) ≤ pairs Y Z (ind L) := by
    apply (le_div_iff₀ mp).mp
    simpa only [fraction,zero_add] using hit
  have mark : T*pairs Y Z (ind L) ≤ pairs Y Z (fun d => (diffCount A d:ℝ)) := by
    simp only [pairs,mul_sum]
    apply sum_le_sum
    intro w _
    by_cases e : w.1-w.2∈L
    · simpa [ind,e] using (levelSet_high e).le
    · simp [ind,e]
  apply (le_div_iff₀ mp).mpr
  have lb := (mul_le_mul_of_nonneg_left l scale).trans mark
  dsimp [T] at lb
  nlinarith only [lb,mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg (α:=ℝ) A.card)) mp.le]

set_option maxHeartbeats 2000000 in
/-- Initial geometry with a fixed regularity tolerance and no density cost in
the radii. V is the independently adjustable cutoff for the smallest ambient. -/
theorem prepare (hp : 2<P) (A : Finset (ZMod P)) (free : ThreeAPFree (A : Set (ZMod P)))
    (a : ℝ) (ha : 0<a) (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ)
    (hr : 0<r) (hr1 : r≤1) (haα : a≤α) (hα1 : α≤1)
    (reg : Regular Γ r epsilon) (hstart : α≤avg A (bohr Γ r) x)
    (V : ℝ) (hV : 10^5≤V) :
    (r*(shrink Γ.card)^4/4)^(Γ.card+1)*(P:ℝ) ≤ V/a^2 ∨
    (∃ b y, r*(shrink Γ.card)^4≤b ∧ b≤1 ∧ Regular Γ b epsilon ∧
      (1001/1000)*α≤avg A (bohr Γ b) y) ∨ Nonempty (Data A Γ r α) := by
  classical
  let s := shrink Γ.card
  let ε := epsilon
  let e := ε/(32*((Γ.card:ℝ)+1))
  let tiny := r*s^4
  let g := α/1000
  by_cases sm : (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ V/a^2
  · exact Or.inl sm
  right
  have hα := ha.trans_le haα
  have hε : 0<ε := by norm_num [ε,epsilon]
  have hε1 : ε≤1 := by norm_num [ε,epsilon]
  have hs : 0<s := by dsimp [s,shrink]; positivity
  have hs1 : s≤1/32 := by
    dsimp [s,shrink]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Nat.cast_nonneg (α:=ℝ) Γ.card]
  have he : 32*s≤e := by dsimp [e,ε,epsilon,s,shrink]; field_simp; norm_num
  have choose (b : ℝ) (hb : 0<b) :
      ∃ b', 0<b' ∧ s*b≤b' ∧ b'≤(2*s)*b ∧ b'≤b ∧ Regular Γ b' ε := by
    obtain ⟨b',lo,hi,rg⟩ := choose_regular Γ hb hs hε hε1
    refine ⟨b',(mul_pos hs hb).trans_le lo,lo,hi,?_,rg⟩
    exact hi.trans (by nlinarith only [mul_nonneg (show 0≤1-2*s by linarith only [hs1]) hb.le])
  obtain ⟨r₀,p₀,lo₀,hi₀,le₀,reg₀⟩ := choose r hr
  obtain ⟨r₁,p₁,lo₁,hi₁,le₁,reg₁⟩ := choose r₀ p₀
  obtain ⟨r₂,p₂,lo₂,hi₂,le₂,reg₂⟩ := choose r₁ p₁
  obtain ⟨r₃,p₃,lo₃,hi₃,le₃,reg₃⟩ := choose r₂ p₂
  have min₂ : r*s^3≤r₂ := by
    calc
      _ = s*(s*(s*r)) := by ring
      _ ≤ r₂ := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left lo₀ hs.le).trans lo₁) hs.le).trans lo₂
  have min₁ : tiny≤r₁ := by
    have pw : s^4 ≤ s^3 := pow_le_pow_of_le_one hs.le (by linarith only [hs1]) (by decide)
    exact ((mul_le_mul_of_nonneg_left pw hr.le).trans min₂).trans le₂
  have min₀ := min₁.trans le₁
  have nest {z u v : ℝ} (hz : 0≤z) (h : u≤(2*s)*z) (hv : v≤16*u) : v≤e*z := by
    nlinarith only [h,hv,mul_le_mul_of_nonneg_right he hz]
  have loc (b : ℝ) (hb : 0<b) : (bohr Γ b).Nonempty := ⟨0,zero_mem Γ hb.le⟩
  let old := near A (bohr Γ r) x
  have mass : α*(bohr Γ r).card≤(old.card:ℝ) := by
    rw [avg_eq_near x (fun _ => neg_mem.mpr)] at hstart
    exact (le_div_iff₀ (poscard _ hr.le)).mp hstart
  have hs₀ : ∀u∈old,∀v∈bohr Γ r₀,u+v∈bohr Γ ((1+e)*r) :=
    fun _ hu _ hv => absorb (nest hr.le hi₀ (by linarith only [p₀] : r₀≤16*r₀)) (mem_near.mp hu).1 hv
  have hs₁ : ∀u∈old,∀v∈bohr Γ r₁,u+v∈bohr Γ ((1+e)*r) :=
    fun _ hu _ hv => hs₀ _ hu _ (bohr_mono Γ le₁ hv)
  have gain (b : ℝ) (y : ZMod P) (hl : tiny≤b) (hh : b≤r) (hreg : Regular Γ b ε)
      (hg : α+g<avg old (bohr Γ b) y) :
      ∃ b y, tiny≤b ∧ b≤1 ∧ Regular Γ b ε ∧ (1001/1000)*α≤avg A (bohr Γ b) y := by
    have hi := near_avg_le A (bohr Γ r) (bohr Γ b) x y
    change α+g<avg (near A (bohr Γ r) x) (bohr Γ b) y at hg
    dsimp [g] at hg
    exact ⟨b,x+y,hl,hh.trans hr1,hreg,by linarith only [hg,hi]⟩
  have incl (t : ℝ) (ht : 0≤t) : bohr Γ t ⊆ bohr Γ ((1+e)*t) := by
    apply bohr_mono
    have ep : 0≤e := by dsimp [e]; positivity
    nlinarith only [mul_nonneg ep ht]
  obtain h | ⟨y,_,h₀,h₁⟩ := two_wide (loc r hr) (incl r hr.le) (loc r₀ p₀) (loc r₁ p₁)
    hs₀ hs₁ hα.le mass (larger_card hr.le reg)
  · obtain ⟨y,_,h|h⟩ := h
    · exact Or.inl (gain r₀ y min₀ le₀ reg₀ h)
    · exact Or.inl (gain r₁ y min₁ (le₁.trans le₀) reg₁ h)
  let c := x+y
  let B := bohr Γ r₀
  let B₁ := bohr Γ r₁
  let E := bohr Γ ((1+e)*r₀)
  let core := near A B c
  let D := near A B₁ c
  let β := avg A B c
  by_cases inc : (1001/1000)*α≤β
  · exact Or.inl ⟨r₀,c,min₀,le₀.trans hr1,reg₀,inc⟩
  right
  have hβlo : (997/1000)*α≤β := by
    have h := h₀.trans (near_avg_le A (bohr Γ r) B x y)
    linarith only [h]
  have hβ : 0<β := (mul_pos (by norm_num) hα).trans_le hβlo
  have hβ1 : β≤1 := avg_le_one _ _ _
  have hmass : β*(B.card:ℝ)=core.card := by
    dsimp [β,core,B]
    rw [avg_eq_near _ (fun _ => neg_mem.mpr),div_mul_cancel₀ _ (poscard Γ p₀.le).ne']
  have hDmass : ((997/1000)*α)*B₁.card≤(D.card:ℝ) := by
    have h := h₁.trans (near_avg_le A (bohr Γ r) B₁ x y)
    rw [avg_eq_near _ (fun _ => neg_mem.mpr)] at h
    apply (le_div_iff₀ (poscard Γ p₁.le)).mp
    linarith only [h]
  have hDpos : 0<(D.card:ℝ) := (mul_pos (mul_pos (by norm_num) hα) (poscard Γ p₁.le)).trans_le hDmass
  have corePos : 0<(core.card:ℝ) := hmass ▸ mul_pos hβ (poscard Γ p₀.le)
  have large : 8≤β^2*(B.card:ℝ) := by
    have tinypos : 0<tiny := by dsimp [tiny]; positivity
    have size : (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (B.card:ℝ) := by
      apply le_trans _ (card_lower Γ p₀ (le₀.trans hr1))
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [pow_succ]
      calc
        (tiny/4)^Γ.card*(tiny/4) ≤ (tiny/4)^Γ.card*1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
          linarith only [min₀,le₀,hr1]
        _ ≤ (r₀/4)^Γ.card := by rw [mul_one]; gcongr
    have lim := (div_lt_iff₀ (sq_pos_of_pos ha)).mp (lt_of_not_ge sm)
    have smallβ : a/2≤β := by linarith only [haα,hβlo,hα]
    have e₁ := sq_le_sq' (by linarith only [ha,hβ] : -β≤a/2) smallβ
    change (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (B.card:ℝ) at size
    nlinarith only [lim,hV,mul_le_mul_of_nonneg_right size (sq_nonneg a),
      mul_le_mul_of_nonneg_right e₁ (poscard Γ p₀.le).le]
  have outerSize : (E.card:ℝ)≤(1+epsilon)*B.card := larger_card p₀.le reg₀
  have refl : ∀v∈D,∀u∈core,2*v-u∈E := by
    intro v hv u hu
    have hv' := (mem_near.mp hv).1
    have hu' := neg_mem.mpr (mem_near.mp hu).1
    rw [two_mul,sub_eq_add_neg,add_comm (v+v)]
    exact absorb (nest p₀.le hi₁ (by linarith only [p₁] : r₁+r₁≤16*r₁)) hu' (add_mem hv' hv')
  have noAP : ∀u∈core,∀v∈D,∀w∈core,u+w=v+v→u=v := by
    intro u hu v hv w hw h
    exact add_left_cancel (free (mem_near.mp hu).2 (mem_near.mp hv).2 (mem_near.mp hw).2 (by linear_combination h))
  let Δ := negDoubleFreq Γ
  let C := bohr Δ r₂
  let W := bohr Δ ((1+e)*r₁)
  let b := (r₂+r₂)+(r₂+r₂)
  have bs : b≤4*r₂ := by dsimp [b]; ring_nf; rfl
  have bpos : 0≤b := by dsimp [b]; positivity
  have bh : b≤e*r₁ := nest p₁.le hi₂ (by linarith only [bs,p₂])
  have bB : b+b≤e*r₀ := nest p₀.le hi₁ (by linarith only [bs,le₂,p₁])
  have supp (z) (hz : 0<weight C C z) : ∃w∈bohr Γ b,z=2*w := Erdos142KMGeometry.support_scaled hp Γ hz
  have smallsupp (z) (hz : 0<weight C C z) : z∈bohr Γ (b+b) := by
    obtain ⟨w,hw,rfl⟩ := supp z hz
    rw [two_mul]
    exact add_mem hw hw
  have support₀ : ∀z, 0<weight C C z → ∀u∈B,u-z∈E ∧ u+z∈E := by
    intro z hz u hu
    have m := smallsupp z hz
    exact ⟨by rw [sub_eq_add_neg]; exact absorb bB hu (neg_mem.mpr m),absorb bB hu m⟩
  have support₁ : ∀v∈D,∀z,0<weight C C z → 2*v-z∈W := by
    intro v hv z hz
    obtain ⟨w,hw,rfl⟩ := supp z hz
    apply (Erdos142KMGeometry.scaled_mem hp).mpr
    refine ⟨v-w,?_,by ring⟩
    rw [sub_eq_add_neg]
    exact absorb bh (mem_near.mp hv).1 (neg_mem.mpr hw)
  have volume : (W.card:ℝ)≤(4/β)*D.card := by
    have vol : (W.card:ℝ)≤2*(B₁.card:ℝ) := by
      dsimp [W,Δ,B₁]
      rw [negDouble_bohr_card hp]
      have hc : (bohr Γ ((1+e)*r₁)).card≤2*(bohr Γ r₁).card := Erdos142KMGeometry.outer_card p₁.le hε.le hε1 reg₁
      exact_mod_cast hc
    rw [div_mul_eq_mul_div,le_div_iff₀ hβ]
    have he : 2*β≤4*((997/1000)*α) := by linarith only [lt_of_not_ge inc,hα]
    nlinarith only [mul_le_mul_of_nonneg_right vol hβ.le,hDmass,
      mul_le_mul_of_nonneg_right he (poscard Γ p₁.le).le]
  have cne : C.Nonempty := ⟨0,zero_mem Δ p₂.le⟩
  obtain ⟨u,t,Ysize,Zsize,bad⟩ := wide_sift (near_subset A B c) (incl r₀ p₀.le) (loc r₀ p₀)
    (card_pos.mp (by exact_mod_cast hDpos)) cne cne hβ hβ1 hmass outerSize large refl noAP
    (fun i j h => negDouble_inj hp (congrArg Neg.neg h)) support₀ support₁ volume
  let Y := sift core C t
  let Z := sift core (C.image (fun z => z+u)) t
  let n := Erdos142KMGeometry.sampleOrder β
  have bn : 0<((17/16)*β)^n := pow_pos (mul_pos (by norm_num) hβ) _
  have yp : 0<(Y.card:ℝ) := (div_pos (mul_pos (by exact_mod_cast cne.card_pos) bn) (by norm_num)).trans_le Ysize
  have zp : 0<(Z.card:ℝ) := (div_pos (mul_pos (by exact_mod_cast cne.card_pos) bn) (by norm_num)).trans_le Zsize
  have yn := card_pos.mp (by exact_mod_cast yp : 0<Y.card)
  have zn := card_pos.mp (by exact_mod_cast zp : 0<Z.card)
  rw [show β^2*(B.card:ℝ) = β*core.card by rw [sq,mul_assoc,hmass]] at bad
  exact ⟨{
    core := core, Y := Y, Z := Z, center := c, u := u, β := β, c := r₂, rs := r₃
    core_ne := card_pos.mp (by exact_mod_cast corePos), Y_ne := yn, Z_ne := zn
    β_lo := hβlo, β_hi := (lt_of_not_ge inc).le, β_one := hβ1
    c_lo := min₂, c_pos := p₂, c_hi := le₂.trans (le₁.trans le₀), c_reg := Erdos142KMGeometry.reg_scaled hp reg₂
    rs_lo := lo₃, rs_hi := hi₃, rs_reg := Erdos142KMGeometry.reg_scaled hp reg₃
    Y_sub := sift_subset .., Z_sub := sift_subset .., Y_size := Ysize, Z_size := Zsize
    mean := mean_of_hit hβ yn zn bad, lift := fun C y => near_avg_le A B C c y }⟩

/-- Dyadic density exponent for starting the equal-box energy iteration. -/
def initialExponent (h : ℕ) : ℕ := 602*(h+1)^2

theorem Data.pump {A Γ : Finset (ZMod P)} {r α : ℝ} (D : Data A Γ r α)
    {h : ℕ} (hh : 1≤h) (ha : (1/2:ℝ)^h≤α) :
    Nonempty (Erdos142EnergyPump.Outcome D.core
      (Erdos142EnergyPump.translates (bohr (negDoubleFreq Γ) D.c))
      h (initialExponent h) ((33/32)*(D.β*D.core.card))) := by
  let n := Erdos142KMGeometry.sampleOrder D.β
  let B := bohr (negDoubleFreq Γ) D.c
  have hα : 0<α := (pow_pos (by norm_num : 0<(1/2:ℝ)) _).trans_le ha
  have hβ := D.β_lo
  have np : n≤600*(h+1) := Erdos142KMGeometry.sampleOrder_le hh ha hβ D.β_one
  have exp : h*n+2 ≤ initialExponent h := by
    dsimp [initialExponent]
    nlinarith only [Nat.mul_le_mul_left h np]
  have aβ : (1/2:ℝ)^h ≤ (17/16)*D.β := by linarith only [ha,hβ,hα]
  have σ : (1/2:ℝ)^h ≤ (33/32)*D.β := by linarith only [ha,hβ,hα]
  have lower {U : Finset (ZMod P)} (lu : (B.card:ℝ)*((17/16)*D.β)^n/4≤U.card) :
      (1/2:ℝ)^(initialExponent h)*B.card≤U.card := by
    have q := pow_le_pow_left₀ (by positivity : 0≤(1/2:ℝ)^h) aβ n
    have step := pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) exp
    rw [pow_add,pow_mul] at step
    have fat := mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (α:=ℝ) B.card)
    nlinarith only [fat,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) B.card),lu]
  apply Erdos142EnergyPump.fixed D.core B D.Y D.Z 0 D.u D.core_ne D.Y_ne D.Z_ne h
    (initialExponent h) _ _ D.mean _ D.Z_sub (lower D.Y_size) (lower D.Z_size)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right σ (Nat.cast_nonneg (α:=ℝ) D.core.card)
  · simpa [B] using D.Y_sub

end Erdos142WideGeometry
