import Erdos142MomentWeight
import Erdos142BohrStep
import Erdos142SiftIncrement

/-! # Regular neighborhood selection and localized sifting for a cap -/

noncomputable section
namespace Erdos142KMGeometry

open Finset Erdos142Bohr Erdos142BohrGeometry Erdos142BohrAverages Erdos142BohrStep
open Erdos142BohrUnits Erdos142MomentWeight Erdos142LocalUnbalancing Erdos142SiftIncrement
open Erdos142Sifting
open scoped Pointwise

variable {P : ℕ} [Fact P.Prime]

def sampleOrder (β : ℝ) : ℕ := max (64*order β) (extraShifts (1/128) (1/128))

def shrinkBase (a : ℝ) (d : ℕ) : ℝ := a^2/(10^8*((d:ℝ)+1))

/-- Data passed from the finite midpoint and sifting argument to almost-periodicity. -/
structure Data (A Γ : Finset (ZMod P)) (r a α : ℝ) where
  core : Finset (ZMod P)
  Y : Finset (ZMod P)
  Z : Finset (ZMod P)
  L : Finset (ZMod P)
  center : ZMod P
  β : ℝ
  rs : ℝ
  core_ne : core.Nonempty
  Y_ne : Y.Nonempty
  Z_ne : Z.Nonempty
  β_lo : (997/1000)*α ≤ β
  β_hi : β ≤ (1001/1000)*α
  β_one : β ≤ 1
  radius_lo : r*(shrinkBase a Γ.card)^16 ≤ rs
  radius_hi : rs ≤ 1
  regular : Regular (negDoubleFreq Γ) rs (a^2/10000)
  lift : ∀ C y, avg core C y ≤ avg A C (center+y)
  high : ∀ d ∈ L, (1-1/128)*((17/16)*(β*core.card)) ≤ (diffCount core d:ℝ)
  hit : 1-1/128 ≤ fraction Y Z L 0
  level_size : α^(sampleOrder β)*(L.card:ℝ) ≤ 8*Y.card
  sum_size : α^(sampleOrder β)*((Z+bohr (negDoubleFreq Γ) rs).card:ℝ) ≤ 8*Z.card

theorem outer_card {Γ : Finset (ZMod P)} {r ε : ℝ} (hr : 0≤r)
    (he : 0≤ε) (he1 : ε≤1) (hreg : Regular Γ r ε) :
    (bohr Γ ((1+ε/(32*((Γ.card:ℝ)+1)))*r)).card ≤ 2*(bohr Γ r).card := by
  let U := bohr Γ ((1+ε/(32*((Γ.card:ℝ)+1)))*r)
  let B := bohr Γ r
  have lim := outer hr he hreg
  have cnt := card_le_card_sdiff_add_card (s:=U) (t:=B)
  have e : (U.card:ℝ)≤((U\B).card:ℝ)+B.card := by exact_mod_cast cnt
  change ((U\B).card:ℝ)≤ε*B.card at lim
  have res : (U.card:ℝ) ≤ 2*B.card := by
    nlinarith only [lim,e,mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α:=ℝ) B.card)]
  change U.card≤2*B.card
  exact_mod_cast res

theorem reg_scaled (hp : 2<P) {Γ : Finset (ZMod P)} {r ε : ℝ} (hreg : Regular Γ r ε) :
    Regular (negDoubleFreq Γ) r ε := by
  unfold Regular at hreg ⊢
  simpa only [negDouble_freq_card hp, negDouble_diff_card hp, negDouble_bohr_card hp] using hreg

theorem scaled_mem (hp : 2<P) {Γ : Finset (ZMod P)} {r : ℝ} {x : ZMod P} :
    x∈bohr (negDoubleFreq Γ) r ↔ ∃y∈bohr Γ r, x=2*y := by
  rw [←negDouble_bohr hp]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨-y,neg_mem.mpr hy,by ring⟩
  · rintro ⟨y,hy,rfl⟩
    exact mem_image.mpr ⟨-y,neg_mem.mpr hy,by ring⟩

theorem support_scaled (hp : 2<P) (Γ : Finset (ZMod P)) {c j : ℝ} {x : ZMod P}
    (h : 0< weight (bohr (negDoubleFreq Γ) c) (bohr (negDoubleFreq Γ) j) x) :
    ∃ z∈bohr Γ ((c+c)+(j+j)),x=2*z :=
  (scaled_mem hp).mp (support_bohr (negDoubleFreq Γ) h)

theorem level_bound {A Y Z : Finset (ZMod P)} (Γ : Finset (ZMod P))
    {c j ε T : ℝ} {u : ZMod P} (hc : 0≤c) (hε : 0≤ε) (hε1 : ε≤1)
    (reg : Regular Γ c ε) (small : j≤(ε/(32*((Γ.card:ℝ)+1)))*c)
    (hY : Y⊆bohr Γ c) (hZ : Z⊆(bohr Γ j).image (fun z => z+u)) :
    (levelSet A Y Z T).card ≤ 2*(bohr Γ c).card := by
  apply le_trans _ (outer_card hc hε hε1 reg)
  apply card_le_card_of_injOn (fun x => x+u)
  · intro d hd
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_sub.mp ((levelSet_subset ..) hd)
    obtain ⟨j',hj',rfl⟩ := mem_image.mp (hZ hz)
    have e : y-(j'+u)+u=y-j' := by abel
    change y-(j'+u)+u ∈ _
    rw [e]
    exact bohr_mono Γ (by linarith only [small]) (sub_mem (hY hy) hj')
  · exact (add_left_injective u).injOn

theorem sum_bound {Z : Finset (ZMod P)} (Γ : Finset (ZMod P))
    {j s ε : ℝ} {u : ZMod P} (hj : 0≤j) (hε : 0≤ε) (hε1 : ε≤1)
    (reg : Regular Γ j ε) (small : s≤(ε/(32*((Γ.card:ℝ)+1)))*j)
    (hZ : Z⊆(bohr Γ j).image (fun z => z+u)) :
    (Z+bohr Γ s).card ≤ 2*(bohr Γ j).card := by
  apply le_trans _ (outer_card hj hε hε1 reg)
  apply card_le_card_of_injOn (fun x => x-u)
  · intro d hd
    obtain ⟨z,hz,s',hs',rfl⟩ := Finset.mem_add.mp hd
    obtain ⟨j',hj',rfl⟩ := mem_image.mp (hZ hz)
    change j'+u+s'-u ∈ _
    rw [show j'+u+s'-u=j'+s' by abel]
    exact bohr_mono Γ (by linarith only [small]) (add_mem hj' hs')
  · exact sub_left_injective.injOn


set_option maxHeartbeats 2000000 in
/-- Either the ambient neighborhood is tiny, a regular translate gains a
constant proportion of the density, or the two sifted masks meet the size
bounds for almost-periodicity. -/
theorem prepare (hp : 2<P) (A : Finset (ZMod P)) (free : ThreeAPFree (A : Set (ZMod P)))
    (a : ℝ) (ha : 0<a) (Γ : Finset (ZMod P)) (r : ℝ) (x : ZMod P) (α : ℝ)
    (hr : 0<r) (hr1 : r≤1) (haα : a≤α) (hα1 : α≤1)
    (reg : Regular Γ r (a^2/10000)) (hstart : α≤avg A (bohr Γ r) x) :
    (r*(shrinkBase a Γ.card)^16/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2 ∨
    (∃ b y, r*(shrinkBase a Γ.card)^16≤b ∧ b≤1 ∧ Regular Γ b (a^2/10000) ∧
      (1001/1000)*α≤avg A (bohr Γ b) y) ∨ Nonempty (Data A Γ r a α) := by
  classical
  let s := shrinkBase a Γ.card
  let ε := a^2/10000
  let e := ε/(32*((Γ.card:ℝ)+1))
  let tiny := r*s^16
  let g := α/1000
  by_cases sm : (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (10^5:ℝ)/a^2
  · exact Or.inl sm
  right
  have hα := ha.trans_le haα
  have hsq : a^2≤a := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (haα.trans hα1))]
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε≤1 := by dsimp [ε]; linarith only [hsq,haα,hα1]
  have hs : 0<s := by dsimp [s,shrinkBase]; positivity
  have hs1 : s≤1/32 := by
    dsimp [s,shrinkBase]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsq,haα,hα1,Nat.cast_nonneg (α:=ℝ) Γ.card]
  have he : 32*s≤e := by
    dsimp [e,ε,s,shrinkBase]; field_simp; nlinarith only [sq_nonneg a]
  have eg : ε≤g := by dsimp [ε,g]; linarith only [hsq,haα,hα]
  have choose (b : ℝ) (hb : 0<b) :
      ∃ b', 0<b' ∧ s*b≤b' ∧ b'≤(2*s)*b ∧ b'≤b ∧ Regular Γ b' ε := by
    obtain ⟨b',lo,hi,rg⟩ := choose_regular Γ hb hs hε hε1
    refine ⟨b',(mul_pos hs hb).trans_le lo,lo,hi,?_,rg⟩
    exact hi.trans (by nlinarith only [mul_nonneg (show 0≤1-2*s by linarith only [hs1]) hb.le])
  obtain ⟨r₀,p₀,lo₀,hi₀,le₀,reg₀⟩ := choose r hr
  obtain ⟨r₁,p₁,lo₁,hi₁,le₁,reg₁⟩ := choose r₀ p₀
  obtain ⟨r₂,p₂,lo₂,hi₂,le₂,reg₂⟩ := choose r₁ p₁
  obtain ⟨r₃,p₃,lo₃,hi₃,le₃,reg₃⟩ := choose r₂ p₂
  obtain ⟨r₄,p₄,lo₄,hi₄,le₄,reg₄⟩ := choose r₃ p₃
  have min₄ : tiny≤r₄ := by
    calc
      tiny ≤ s^5*r := by
        dsimp [tiny]; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hs.le (by linarith only [hs1]) (by norm_num)) hr.le
      _ = s*(s*(s*(s*(s*r)))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left lo₀ hs.le).trans lo₁)
          hs.le).trans lo₂) hs.le).trans lo₃) hs.le).trans lo₄
  have min₁ := min₄.trans (le₄.trans (le₃.trans le₂))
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
  obtain h | ⟨y,_,h₀,h₁⟩ := two_scales (loc r hr) (loc r₀ p₀) (loc r₁ p₁) hs₀ hs₁ mass
    ((outer hr.le hε.le reg).trans (mul_le_mul_of_nonneg_right eg (poscard Γ hr.le).le))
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
    dsimp [g] at h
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
    dsimp [g] at h
    linarith only [h]
  have hDpos : 0<(D.card:ℝ) := (mul_pos (mul_pos (by norm_num) hα) (poscard Γ p₁.le)).trans_le hDmass
  have corePos : 0<(core.card:ℝ) := hmass ▸ mul_pos hβ (poscard Γ p₀.le)
  have large : 8≤β^2*(B.card:ℝ) := by
    have size := lower_size Γ hr hs min₀ (le₀.trans hr1)
    have lim := (div_lt_iff₀ (sq_pos_of_pos ha)).mp (lt_of_not_ge sm)
    have smallβ : a/2≤β := by linarith only [haα,hβlo,hα]
    have e₁ := sq_le_sq' (by linarith only [ha,hβ] : -β≤a/2) smallβ
    change (tiny/4)^(Γ.card+1)*(P:ℝ) ≤ (B.card:ℝ) at size
    nlinarith only [lim,mul_le_mul_of_nonneg_right size (sq_nonneg a),
      mul_le_mul_of_nonneg_right e₁ (poscard Γ p₀.le).le]
  have leak : ((E\B).card:ℝ) ≤ (β/32)*B.card := by
    have h : ε≤β/32 := by dsimp [ε]; linarith only [hsq,haα,hβlo,hα]
    exact (outer p₀.le hε.le reg₀).trans (mul_le_mul_of_nonneg_right h (poscard Γ p₀.le).le)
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
  let J := bohr Δ r₃
  let W := bohr Δ ((1+e)*r₁)
  let b := (r₂+r₂)+(r₃+r₃)
  have bs : b≤4*r₂ := by dsimp [b]; linarith only [le₃]
  have bpos : 0≤b := by dsimp [b]; positivity
  have bh : b≤e*r₁ := nest p₁.le hi₂ (by linarith only [bs,p₂])
  have bB : b+b≤e*r₀ := nest p₀.le hi₁ (by linarith only [bs,le₂,p₁])
  have supp (z) (hz : 0<weight C J z) : ∃w∈bohr Γ b,z=2*w := support_scaled hp Γ hz
  have smallsupp (z) (hz : 0<weight C J z) : z∈bohr Γ (b+b) := by
    obtain ⟨w,hw,rfl⟩ := supp z hz
    rw [two_mul]
    exact add_mem hw hw
  have support₀ : ∀z, 0<weight C J z → ∀u∈B,u-z∈E ∧ u+z∈E := by
    intro z hz u hu
    have m := smallsupp z hz
    exact ⟨by rw [sub_eq_add_neg]; exact absorb bB hu (neg_mem.mpr m),absorb bB hu m⟩
  have support₁ : ∀v∈D,∀z,0<weight C J z → 2*v-z∈W := by
    intro v hv z hz
    obtain ⟨w,hw,rfl⟩ := supp z hz
    apply (scaled_mem hp).mpr
    refine ⟨v-w,?_,by ring⟩
    rw [sub_eq_add_neg]
    exact absorb bh (mem_near.mp hv).1 (neg_mem.mpr hw)
  have volume : (W.card:ℝ)≤(4/β)*D.card := by
    have vol : (W.card:ℝ)≤2*(B₁.card:ℝ) := by
      dsimp [W,Δ,B₁]
      rw [negDouble_bohr_card hp]
      have hc : (bohr Γ ((1+e)*r₁)).card≤2*(bohr Γ r₁).card := outer_card p₁.le hε.le hε1 reg₁
      exact_mod_cast hc
    rw [div_mul_eq_mul_div,le_div_iff₀ hβ]
    have he : 2*β≤4*((997/1000)*α) := by linarith only [lt_of_not_ge inc,hα]
    nlinarith only [mul_le_mul_of_nonneg_right vol hβ.le,hDmass,
      mul_le_mul_of_nonneg_right he (poscard Γ p₁.le).le]
  have cne : C.Nonempty := ⟨0,zero_mem Δ p₂.le⟩
  have jne : J.Nonempty := ⟨0,zero_mem Δ p₃.le⟩
  obtain ⟨u,t,Ysize,Zsize,bad⟩ := cap_sift (near_subset A B c) (loc r₀ p₀)
    (card_pos.mp (by exact_mod_cast hDpos)) cne jne hβ hβ1 hmass leak large refl noAP
    (fun i j h => negDouble_inj hp (congrArg Neg.neg h))
    support₀ support₁ volume (by norm_num : (0:ℝ)<1/128) (by norm_num : (1/128:ℝ)<1)
    (by norm_num : (0:ℝ)<1/128)
  let Y := sift core C t
  let Z := sift core (J.image (fun z => z+u)) t
  let T := (1-1/128)*((17/16)*(β*core.card))
  let L := levelSet core Y Z T
  let n := sampleOrder β
  have bn : 0<((17/16)*β)^n := pow_pos (mul_pos (by norm_num) hβ) _
  have yp : 0<(Y.card:ℝ) := (div_pos (mul_pos (by exact_mod_cast cne.card_pos) bn) (by norm_num)).trans_le Ysize
  have zp : 0<(Z.card:ℝ) := (div_pos (mul_pos (by exact_mod_cast jne.card_pos) bn) (by norm_num)).trans_le Zsize
  have yn := card_pos.mp (by exact_mod_cast yp : 0<Y.card)
  have zn := card_pos.mp (by exact_mod_cast zp : 0<Z.card)
  have tr : β^2*(B.card:ℝ) = β*core.card := by rw [sq,mul_assoc,hmass]
  rw [tr] at bad
  have ed : ε/(32*((Δ.card:ℝ)+1))=e := by dsimp [e,Δ]; rw [negDouble_freq_card hp]
  have Lsize : L.card≤2*C.card := by
    exact level_bound Δ p₂.le hε.le hε1 (reg_scaled hp reg₂)
      (by rw [ed]; exact nest p₂.le hi₃ (by linarith only [p₃] : r₃≤16*r₃))
      (sift_subset ..) (sift_subset ..)
  have SZ : (Z+bohr Δ r₄).card≤2*J.card := by
    exact sum_bound Δ p₃.le hε.le hε1 (reg_scaled hp reg₃)
      (by rw [ed]; exact nest p₃.le hi₄ (by linarith only [p₄] : r₄≤16*r₄))
      (sift_subset ..)
  have powComp : α^n ≤ ((17/16)*β)^n := pow_le_pow_left₀ hα.le (by linarith only [hβlo,hα]) _
  have combine {M U V : ℕ} (hM : M≤2*U) (hV : (U:ℝ)*((17/16)*β)^n/4≤V) :
      α^n*M ≤ 8*V := by
    have ht : (M:ℝ)≤2*U := by exact_mod_cast hM
    have hbnd := mul_le_mul powComp ht (Nat.cast_nonneg _) bn.le
    linarith only [hbnd,hV]
  exact ⟨{
    core := core
    center := c
    β := β
    rs := r₄
    Y := Y
    Z := Z
    L := L
    β_lo := hβlo
    β_hi := (lt_of_not_ge inc).le
    β_one := hβ1
    radius_lo := min₄
    radius_hi := (le₄.trans (le₃.trans (le₂.trans (le₁.trans le₀)))).trans hr1
    regular := reg_scaled hp reg₄
    core_ne := card_pos.mp (by exact_mod_cast corePos)
    Y_ne := yn
    Z_ne := zn
    lift := fun C y => near_avg_le A B C c y
    high := fun _ hd => (levelSet_high hd).le
    hit := fraction_levelSet core Y Z yn zn bad
    level_size := combine Lsize Ysize
    sum_size := combine SZ Zsize }⟩


theorem sampleOrder_le {α β : ℝ} {h : ℕ} (hh : 1≤h) (ha : (1/2:ℝ)^h ≤ α)
    (hb : (997/1000)*α ≤ β) (hb1 : β≤1) : sampleOrder β ≤ 600*(h+1) := by
  have ha' : 0<α := (pow_pos (by norm_num : 0<(1/2:ℝ)) _).trans_le ha
  have hb' : 0<β := (mul_pos (by norm_num) ha').trans_le hb
  have hpow : (1/2:ℝ)^(h+1)≤β := by
    rw [pow_succ]; linarith only [ha,hb,ha']
  have divB : 4/β ≤ (2:ℝ)^(h+3) := by
    apply (div_le_iff₀ hb').mpr
    have hpow' : (1:ℝ)≤β*2^(h+1) := by
      rw [div_pow,one_pow] at hpow
      exact (div_le_iff₀ (by positivity)).mp hpow
    rw [show h+3=(h+1)+2 by omega,pow_add]
    nlinarith only [hpow']
  have hlog := Real.log_le_log (by positivity : 0<4/β) divB
  rw [Real.log_pow] at hlog
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have horder := (order_bounds hb' hb1).2.2
  have hcoef : Real.log (4/β)/Real.log 2≤h+3 := by
    apply (div_le_iff₀ hl2).mpr
    simpa using hlog
  have horder' : order β ≤ h+5 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [horder,hcoef]
  have extra : extraShifts (1/128) (1/128)≤1152 := by
    unfold extraShifts
    apply Nat.ceil_le.mpr
    norm_num
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at *
    linarith only [hl]
  unfold sampleOrder
  apply max_le
  · omega
  · omega

/-- Dyadic norm estimates in the form consumed by the common-period argument. -/
theorem Data.dyadic_size {A Γ : Finset (ZMod P)} {r a α : ℝ} (D : Data A Γ r a α)
    {h : ℕ} (hh : 1≤h) (ha : (1/2:ℝ)^h≤α) :
    let j := 3+h*sampleOrder D.β
    j≤603*(h+1)^2 ∧ D.L.card≤2^(j+1)*D.Y.card ∧
      (D.Z+bohr (negDoubleFreq Γ) D.rs).card≤2^(j+1)*D.Z.card := by
  let n := sampleOrder D.β
  have np : n≤600*(h+1) := sampleOrder_le hh ha D.β_lo D.β_one
  have jbound : 3+h*n ≤ 603*(h+1)^2 := by
    nlinarith only [Nat.mul_le_mul_left h np]
  have hpow : (1:ℝ) ≤ 2^(h*n)*α^n := by
    have h₂ : 1≤(2:ℝ)^h*α := by
      rw [div_pow,one_pow] at ha
      simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp ha
    rw [pow_mul,←mul_pow]
    exact one_le_pow₀ h₂
  have conv {M U : ℕ} (hU : α^n*M ≤ 8*U) :
      M≤2^(3+h*n+1)*U := by
    have hb := mul_le_mul_of_nonneg_left hU (by positivity : 0≤(2:ℝ)^(h*n))
    have hM := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α:=ℝ) M)
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    rw [show 3+h*n+1=h*n+4 by omega,pow_add]
    norm_num
    nlinarith only [hb,hM,mul_nonneg (show 0≤(2:ℝ)^(h*n) by positivity) (Nat.cast_nonneg (α:=ℝ) U)]
  exact ⟨jbound,conv D.level_size,conv D.sum_size⟩

end Erdos142KMGeometry
