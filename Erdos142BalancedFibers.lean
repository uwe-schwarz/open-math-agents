import Erdos142FractionalFibers

/-! Vary the individual fiber widths keeping their sum fixed. The resulting
dual bound measures both signed drift and deviation of the unsigned
endpoint-and-midpoint marginal from uniform measure on A. -/
noncomputable section
namespace Erdos142BalancedFibers
open Finset Erdos142General Erdos142RadixDeformation
open Erdos142Deformation (defect orientation separate)
open scoped Classical

def average {A : Finset ℕ} (g : A→ℝ) := (∑x,g x)/A.card

private def incidence {A : Finset ℕ} {q : ℕ} (g : A→ℝ) (t : RadixTriples q A) :=
  (g t.val.val.1+g t.val.val.2.2)/2+g t.val.val.2.1

/-- Twice the discrepancy of the marginal giving half its mass to the
middle and a quarter to each endpoint. -/
def marginal {A : Finset ℕ} {q : ℕ} (w : RadixTriples q A→ℝ) (g : A→ℝ) :=
  ∑t,w t*(incidence g t-2*average g)

private theorem avg_box {A : Finset ℕ} (ne : A.Nonempty) {u : A→ℝ} (ub : u∈Set.Icc 0 1) :
    0≤average u ∧ average u≤1 := by
  have pos : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have lo (x : A) : 0≤u x := ub.1 x
  have hi (x : A) : u x≤1 := ub.2 x
  exact ⟨div_nonneg (sum_nonneg (fun x _=>lo x)) pos.le,(div_le_one pos).mpr
    (by simpa using sum_le_sum (s:=(univ : Finset A)) (fun x _=>hi x))⟩

private def score {A : Finset ℕ} {q : ℕ} (scale H α β : ℝ) (h u : A→ℝ) (v : RadixTriples q A) :=
  scale*|defect v.val|/q + H*orientation v.val*(h v.val.val.1+h v.val.val.2.2-2*h v.val.val.2.1)+
    β*(incidence u v-2*average u)-2*α

private theorem impossible {A : Finset ℕ} {k N q T : ℕ} (hk : 3≤k) (hq : 0<q)
    (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty)
    {scale H α β : ℝ} (sn : 0≤scale) (hn : 0≤H) (bn : 0≤β) (low : β≤α)
    (high : α+β≤(k-1:ℕ)) (space : scale*N/q+H+1+α+β≤(T:ℝ)/q)
    (scarce : (r k T:ℝ)<α*A.card) {h u : A→ℝ} (hb : h∈Set.Icc 0 1) (ub : u∈Set.Icc 0 1) :
    ¬∀t : RadixTriples q A,0≤score scale H α β h u t := by
  intro good
  let extend (g : A→ℝ) (x : ℕ) := if hx : x∈A then g ⟨x,hx⟩ else 0
  have val (g : A→ℝ) (x) (hx : x∈A) : extend g x=g ⟨x,hx⟩ := dite_eq_left hx
  let C (x : ℕ) := scale*x/q+H*extend h x+1+(α+β)/2
  let b (x : ℕ) := α+β*(average u-extend u x)
  have av := avg_box ne ub
  have ext_u (x) (hx : x∈A) : 0≤extend u x ∧ extend u x≤1 := by
    rw [val _ _ hx]; exact ⟨ub.1 _,ub.2 _⟩
  have wr (x) (hx : x∈A) : 0≤b x ∧ b x≤α+β := by
    have du := ext_u x hx
    have l : -1≤average u-extend u x := by linarith only [av.1,du.2]
    have r : average u-extend u x≤1 := by linarith only [av.2,du.1]
    dsimp only [b]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left l bn,mul_le_mul_of_nonneg_left r bn,low]
  have box (x) (hx : x∈A) : 1+b x/2≤C x ∧ C x+b x/2≤(T:ℝ)/q := by
    have aux : 0≤extend h x ∧ extend h x≤1 := by rw [val _ _ hx]; exact ⟨hb.1 _,hb.2 _⟩
    have xx : (x:ℝ)≤N := by exact_mod_cast (mem_range.mp (fit hx)).le
    have lo : 0≤scale*x/q := by positivity
    have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xx sn) (Nat.cast_nonneg q : (0:ℝ)≤q)
    dsimp only [C]
    constructor <;> nlinarith only [(wr x hx).2,lo,hi,mul_nonneg hn aux.1,
      mul_le_mul_of_nonneg_left aux.2 hn,space]
  have pack := Erdos142FractionalFibers.variable_widths hk hq cap C b
    (fun x hx=>⟨(wr x hx).1,(wr x hx).2.trans high⟩) box (fun x hx y hy z hz c=>by
      have g (nz : x+z≠2*y) :=
        good ⟨⟨(⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩),nz⟩,c⟩
      dsimp only [b,C]
      simp only [val _ _ hx,val _ _ hy,val _ _ hz]
      constructor
      · intro lt
        have bound := g lt.ne
        have lr : (x:ℝ)+z<2*y := by exact_mod_cast lt
        simp only [score,defect,orientation,incidence,ite_eq_left lt,abs_of_neg (sub_neg.mpr lr),
          div_eq_mul_inv] at bound ⊢
        linarith only [bound]
      · intro gt
        have bound := g gt.ne'
        have lr : 2*(y:ℝ)<x+z := by exact_mod_cast gt
        simp only [score,defect,orientation,incidence,ite_eq_right gt.not_gt,abs_of_pos (sub_pos.mpr lr),
          div_eq_mul_inv] at bound ⊢
        linarith only [bound])
  have eqsum : (∑x∈A,extend u x)=∑x:A,u x := by
    rw [←sum_attach]
    apply sum_congr rfl
    intro x _
    exact val u x x.property
  have mass : (∑x∈A,b x)=α*A.card := by
    simp only [b,sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,eqsum,average]
    have pos : (A.card:ℝ)≠0 := by exact_mod_cast ne.card_pos.ne'
    field_simp [pos]
    ring
  rw [mass] at pack
  exact scarce.not_ge pack

private theorem avg_linear {A : Finset ℕ} (a b : ℝ) (f g : A→ℝ) :
    average (a•f+b•g)=a*average f+b*average g := by
  simp only [average,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
  ring

private def flip {A : Finset ℕ} (g : A→ℝ) (x : A) := 1-g x

private theorem flip_box {A : Finset ℕ} {g : A→ℝ} (gb : g∈Set.Icc 0 1) : flip g∈Set.Icc 0 1 :=
  ⟨fun x=>sub_nonneg.mpr (gb.2 x),fun x=>sub_le_self _ (gb.1 x)⟩

private theorem flip_drift {A : Finset ℕ} {q : ℕ} (w : RadixTriples q A→ℝ) (g : A→ℝ) :
    drift w (flip g) = -drift w g := by
  rw [drift,drift,←sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  dsimp only [flip]
  ring

private theorem flip_marginal {A : Finset ℕ} {q : ℕ} (ne : A.Nonempty) (w : RadixTriples q A→ℝ) (g : A→ℝ) :
    marginal w (flip g) = -marginal w g := by
  have av : average (flip g)=1-average g := by
    simp only [average,flip,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
    field_simp [show (A.card:ℝ)≠0 by exact_mod_cast ne.card_pos.ne']
  rw [marginal,marginal,←sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  rw [av]
  dsimp only [incidence,flip]
  ring

/-- Any upper bound on the true cap size below α|A| supplies a simultaneous
bound on three quantities of one law, including the deviation of the
unsigned site marginal from the uniform distribution. -/
theorem witness {A : Finset ℕ} {k N q T : ℕ} (hk : 3≤k) (hq : 0<q)
    (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty)
    {scale H α β : ℝ} (sn : 0≤scale) (hn : 0≤H) (bn : 0≤β) (low : β≤α)
    (high : α+β≤(k-1:ℕ)) (space : scale*N/q+H+1+α+β≤(T:ℝ)/q)
    (scarce : (r k T:ℝ)<α*A.card) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g u : A→ℝ, g∈Set.Icc 0 1 → u∈Set.Icc 0 1 →
        scale*meanGap w+H*|drift w g|+β*|marginal w u|<2*α := by
  classical
  let box := Set.Icc (0:A→ℝ) 1
  let domain := box ×ˢ box
  let f (p : (A→ℝ)×(A→ℝ)) := fun v : RadixTriples q A=>score scale H α β p.1 p.2 v
  have bn' : box.Nonempty := ⟨0,le_rfl,fun _=>zero_le_one⟩
  have dn : domain.Nonempty := bn'.prod bn'
  have comp : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  have domcv : Convex ℝ domain := (convex_Icc ..).prod (convex_Icc ..)
  have cont : Continuous f := by
    apply continuous_pi
    intro t
    dsimp only [f,score,average,incidence]
    fun_prop
  have cv : Convex ℝ (f '' domain) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ap bp tot
    refine ⟨a•x+b•y,domcv hx hy ap bp tot,?_⟩
    funext t
    simp only [f,score,incidence,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      avg_linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(scale*|defect t.val|/q-2*α)*tot
  have miss (v : RadixTriples q A→ℝ) (hv : v∈f '' domain) : ∃t,v t<0 := by
    obtain ⟨⟨h,u⟩,mem,rfl⟩ := hv
    by_contra! yes
    exact impossible hk hq fit cap ne sn hn bn low high space scarce mem.1 mem.2 yes
  obtain ⟨w,wp,ws,neg⟩ := separate _ (dn.image f) (comp.image cont) cv miss
  refine ⟨w,wp,ws,?_⟩
  have test (g u : A→ℝ) (gb : g∈box) (ub : u∈box) :
      scale*meanGap w+H*drift w g+β*marginal w u<2*α := by
    have z := neg _ ⟨(g,u),⟨gb,ub⟩,rfl⟩
    change (∑t,w t*score scale H α β g u t)<0 at z
    have eq : (∑t,w t*score scale H α β g u t)=scale*meanGap w+H*drift w g+β*marginal w u-
        (2*α)*(∑t,w t) := by
      simp only [meanGap,drift,marginal,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      dsimp only [score]
      ring
    rw [eq,ws,mul_one] at z
    linarith
  intro g u gb ub
  rcases le_or_gt 0 (drift w g) with pos|neg
  · rw [abs_of_nonneg pos]
    rcases le_or_gt 0 (marginal w u) with pos|neg
    · simpa only [abs_of_nonneg pos] using test g u gb ub
    · simpa only [abs_of_neg neg,flip_marginal ne] using test g (flip u) gb (flip_box ub)
  · rw [abs_of_neg neg]
    rcases le_or_gt 0 (marginal w u) with pos|neg
    · simpa only [abs_of_nonneg pos,flip_drift] using test (flip g) u (flip_box gb) ub
    · simpa only [abs_of_neg neg,flip_drift,flip_marginal ne] using
        test (flip g) (flip u) (flip_box gb) (flip_box ub)

/-- On a near-maximal cap the weight deficit at a single radix bounds how
far the complete unsigned marginal can be from uniform. -/
theorem critical {A : Finset ℕ} {k N q H m j : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (small : 4*m≤2^j) (room : q*(H+3)≤N/3^j) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty)
    (large : 4*(m+1)*r k N≤4*(m+1)*A.card+r k N) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g u : A→ℝ, g∈Set.Icc 0 1 → u∈Set.Icc 0 1 →
        meanGap w+H*|drift w g|+(1-1/(m:ℝ))*|marginal w u|<2+2/(m:ℝ) := by
  have mr : (0:ℝ)<m := by exact_mod_cast hm
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have rp : 0<(r k N:ℝ) := by exact_mod_cast ne.card_pos.trans_le (le_r fit cap)
  have inv : 0≤1/(m:ℝ) := by positivity
  have upper : 1/(m:ℝ)≤1 := (div_le_one mr).mpr (by exact_mod_cast hm)
  let T := N+q*(H+3)
  have fits : 1*(N:ℝ)/q+H+1+(1+1/(m:ℝ))+(1-1/(m:ℝ))≤(T:ℝ)/q := by
    dsimp only [T]; push_cast; field_simp [qr.ne',mr.ne']; ring_nf; rfl
  have pad := (Nat.mul_le_mul_right (r k (q*(H+3))) small).trans
    ((Nat.mul_le_mul_left (2^j) (r_mono k room)).trans (Erdos142Summatory.small_scale hk j))
  have padR : 4*(m:ℝ)*r k (q*(H+3))≤r k N := by exact_mod_cast pad
  have near : 4*((m:ℝ)+1)*r k N≤4*(m+1)*A.card+r k N := by exact_mod_cast large
  have top : (r k T:ℝ)≤r k N+r k (q*(H+3)) := by exact_mod_cast r_add_le k N (q*(H+3)) (by omega)
  have scarce : (r k T:ℝ)<(1+1/(m:ℝ))*A.card := by
    field_simp [mr.ne']
    nlinarith only [mul_le_mul_of_nonneg_left top mr.le,padR,near,rp]
  have high : (1+1/(m:ℝ))+(1-1/(m:ℝ))≤(k-1:ℕ) := by
    have lim : (2:ℝ)≤(k-1:ℕ) := by exact_mod_cast (show 2≤k-1 by omega)
    linarith
  obtain ⟨w,wp,ws,test⟩ := witness hk hq fit cap ne zero_le_one (Nat.cast_nonneg H)
    (sub_nonneg.mpr upper) (by linarith : 1-1/(m:ℝ)≤1+1/m) high fits scarce
  have value : 2*(1+1/(m:ℝ))=2+2/m := by ring
  exact ⟨w,wp,ws,fun g u gb ub=>by simpa only [one_mul,value] using test g u gb ub⟩

/-- Mass carried by defects of magnitude exactly twice the radix. -/
def doubleMass {q : ℕ} {A : Finset ℕ} (w : RadixTriples q A→ℝ) :=
  ∑t, if |defect t.val|=2*q then w t else 0

private theorem integer_gap {q : ℕ} (hq : 0<q) {A : Finset ℕ} (t : RadixTriples q A) :
    |defect t.val|=q ∨ |defect t.val|=2*q ∨ 3≤|defect t.val|/q := by
  obtain ⟨j,e⟩ := t.property.symm.dvd
  push_cast at e
  have dr : defect t.val=(q:ℝ)*j := by unfold defect; exact_mod_cast e
  have nz : j≠0 := by
    intro zero
    rw [zero,mul_zero] at e
    have := t.val.property
    omega
  rw [dr,abs_mul,abs_of_pos (by exact_mod_cast hq : (0:ℝ)<q)]
  have alt : |j|=1 ∨ |j|=2 ∨ 3≤|j| := by rw [abs_eq_max_neg]; omega
  rcases alt with one|two|big
  · have val : |(j:ℝ)|=1 := by exact_mod_cast one
    exact Or.inl (by rw [val,mul_one])
  · have val : |(j:ℝ)|=2 := by exact_mod_cast two
    exact Or.inr (Or.inl (by rw [val,mul_comm]))
  · right; right
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne' : (q:ℝ)≠0)]
    exact_mod_cast big

theorem radial_bound {q : ℕ} (hq : 0<q) {A : Finset ℕ} {w : RadixTriples q A→ℝ}
    (wp : ∀t,0≤w t) (ws : ∑t,w t=1) : 3≤meanGap w+2*exactMass w+doubleMass w := by
  classical
  unfold meanGap exactMass doubleMass
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  calc
    _ = 3*∑t,w t := by rw [ws,mul_one]
    _ = ∑t,3*w t := mul_sum ..
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      have qr : (0:ℝ)<q := by exact_mod_cast hq
      rcases integer_gap hq t with e|e|big
      · simp only [e,ite_true,div_self qr.ne',mul_one]
        split_ifs <;> linarith only [wp t]
      · have other : |defect t.val|≠q := by linarith only [e,qr]
        rw [ite_eq_right other,ite_eq_left e,e,mul_div_cancel_right₀ _ qr.ne']
        ring_nf
        exact le_rfl
      · have other : |defect t.val|≠q := by
          intro e; rw [e,div_self qr.ne'] at big; linarith
        have diff : |defect t.val|≠2*q := by
          intro e; rw [e,mul_div_cancel_right₀ _ qr.ne'] at big; linarith
        rw [ite_eq_right other,ite_eq_right diff]
        linarith only [mul_le_mul_of_nonneg_left big (wp t)]

/-- A law with little mass at magnitude q must concentrate on magnitude
2q, with small signed drift and almost uniform unsigned site marginal. -/
theorem two_radices {A : Finset ℕ} {k N q H m j : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 0<m)
    (small : 4*m≤2^j) (room : q*(H+3)≤N/3^j) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty)
    (large : 4*(m+1)*r k N≤4*(m+1)*A.card+r k N) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g u : A→ℝ, g∈Set.Icc 0 1 → u∈Set.Icc 0 1 →
        1-doubleMass w+H*|drift w g|+(1-1/(m:ℝ))*|marginal w u| <
          2*exactMass w+2/(m:ℝ) := by
  obtain ⟨w,wp,ws,test⟩ := critical hk hq hm small room fit cap ne large
  exact ⟨w,wp,ws,fun g u gb ub=>by linarith only [radial_bound hq wp ws,test g u gb ub]⟩

private def indicator {A : Finset ℕ} (S : Finset A) (x : A) : ℝ := if x∈S then 1 else 0

private theorem indicator_box {A : Finset ℕ} (S : Finset A) : indicator S∈Set.Icc 0 1 := by
  constructor <;> intro x <;> simp only [indicator] <;> split_ifs <;> norm_num

private theorem indicator_mean {A : Finset ℕ} (S : Finset A) :
    average (indicator S)=(S.card:ℝ)/A.card  := by
  have included : S⊆A.attach := fun x _=>mem_attach A x
  simp [average,indicator,inter_eq_right.mpr included]

private theorem covered_mean {A : Finset ℕ} {q : ℕ} (S : Finset A) (w : RadixTriples q A→ℝ)
    (ws : ∑t,w t=1) :
    marginal w (indicator S)=(∑t,w t*incidence (indicator S) t)-2*((S.card:ℝ)/A.card) := by
  simp only [marginal,mul_sub,sum_sub_distrib,←sum_mul,indicator_mean,ws,one_mul]

/-- If magnitude q is absent, the sites belonging to no magnitude-2q triple
form less than a 2/m fraction of a near-maximal set. -/
theorem uncovered {A : Finset ℕ} {k N q H m j : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 2≤m)
    (small : 4*m≤2^j) (room : q*(H+3)≤N/3^j) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) (large : 4*(m+1)*r k N≤4*(m+1)*A.card+r k N)
    (unit : ∀t : RadixTriples q A, |defect t.val|≠q) (S : Finset A)
    (miss : ∀t : RadixTriples q A, |defect t.val|=2*q →
      t.val.val.1∉S ∧ t.val.val.2.1∉S ∧ t.val.val.2.2∉S) :
    (m:ℝ)*S.card<2*A.card := by
  classical
  obtain ⟨w,wp,ws,test⟩ := two_radices hk hq (by omega) small room fit cap ne large
  have mr : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have ar : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have maxInv : 1/(m:ℝ)≤1/2 := (div_le_iff₀ mr).mpr (by
    have h : (2:ℝ)≤m := by exact_mod_cast hm
    linarith)
  have units : exactMass w=0 := by simp [exactMass,unit]
  have notDouble : (∑t : RadixTriples q A,w t*incidence (indicator S) t) ≤
      2*(1-doubleMass w) := by
      nth_rw 1 [←ws]
      simp only [doubleMass,←sum_sub_distrib,mul_sum]
      apply sum_le_sum
      intro t _
      by_cases eq : |defect t.val|=2*q
      · obtain ⟨noneX,noneY,noneZ⟩ := miss t eq
        simp [incidence,indicator,eq,noneX,noneY,noneZ]
      · rw [ite_eq_right eq,sub_zero]
        have lim : incidence (indicator S) t≤2 := by
          dsimp only [incidence,indicator]; split_ifs <;> norm_num
        linarith only [mul_le_mul_of_nonneg_left lim (wp t)]
  have z := test 0 (indicator S) (show (0:A→ℝ)∈Set.Icc 0 1 from ⟨le_rfl,fun _=>zero_le_one⟩)
    (indicator_box S)
  rw [units,mul_zero,zero_add] at z
  have coeff := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤1-1/(m:ℝ) by linarith) (abs_nonneg (marginal w (indicator S)))
  have driftNonneg : 0≤(H:ℝ)*|drift w 0| := by positivity
  have unif := neg_le_abs (marginal w (indicator S))
  nth_rw 1 [covered_mean S w ws] at unif
  have frac : (S.card:ℝ)/A.card<2/(m:ℝ) := by linarith only [notDouble,z,coeff,driftNonneg,unif]
  have mult := (div_lt_div_iff₀ ar mr).mp frac
  linarith only [mult]

/-- In a positively signed triple, mass leaves the middle and is divided
between its endpoints. A negative sign reverses these two roles. -/
def outgoing {q : ℕ} {A : Finset ℕ} (f : A→ℝ) (t : RadixTriples q A) :=
  if t.val.val.1.val+t.val.val.2.2.val<2*t.val.val.2.1.val
  then (f t.val.val.1+f t.val.val.2.2)/2 else f t.val.val.2.1

def incoming {q : ℕ} {A : Finset ℕ} (g : A→ℝ) (t : RadixTriples q A) :=
  if t.val.val.1.val+t.val.val.2.2.val<2*t.val.val.2.1.val
  then g t.val.val.2.1 else (g t.val.val.1+g t.val.val.2.2)/2

/-- A cut tested on all directed magnitude-2q triples can lose less than
4/m of the sites when the near-maximal source has no magnitude-q triple.
Indicators of a set and its outgoing neighborhood yield a Hall inequality. -/
theorem transport {A : Finset ℕ} {k N q H m j : ℕ} (hk : 3≤k) (hq : 0<q) (hm : 2≤m) (hp : 1≤H)
    (small : 4*m≤2^j) (room : q*(H+3)≤N/3^j) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) (large : 4*(m+1)*r k N≤4*(m+1)*A.card+r k N)
    (unit : ∀t : RadixTriples q A, |defect t.val|≠q) (f g : A→ℝ)
    (fb : f∈Set.Icc 0 1) (gb : g∈Set.Icc 0 1)
    (cut : ∀t : RadixTriples q A, |defect t.val|=2*q → outgoing f t ≤ incoming g t) :
    average f-average g<4/(m:ℝ) := by
  obtain ⟨w,wp,ws,test⟩ := two_radices hk hq (by omega) small room fit cap ne large
  let u (x : A) := (f x+g x)/2
  let v (x : A) := (f x+1-g x)/2
  have vals (x:A) : 0≤f x ∧ f x≤1 ∧ 0≤g x ∧ g x≤1 := ⟨fb.1 x,fb.2 x,gb.1 x,gb.2 x⟩
  have ub : u∈Set.Icc 0 1 := by
    constructor <;> intro x <;> obtain ⟨f0,f1,g0,g1⟩ := vals x
    · change 0≤(f x+g x)/2; linarith
    · change (f x+g x)/2≤1; linarith
  have vb : v∈Set.Icc 0 1 := by
    constructor <;> intro x <;> obtain ⟨f0,f1,g0,g1⟩ := vals x
    · change 0≤(f x+1-g x)/2; linarith
    · change (f x+1-g x)/2≤1; linarith
  have avg : 2*average v=average f+1-average g := by
    simp only [average,v,←sum_div,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      Fintype.card_coe,nsmul_eq_mul,mul_one]
    field_simp [show (A.card:ℝ)≠0 by exact_mod_cast ne.card_pos.ne']
    <;> ring
  have iden : (∑t,w t*(outgoing f t-incoming g t)) =
      marginal w v+average f-average g-drift w u/2 := by
    have factor : (∑t,w t*(outgoing f t-incoming g t)) =
        marginal w v-(drift w u)/2 + (2*average v-1)*(∑t,w t) := by
      simp only [marginal,drift,div_eq_mul_inv,sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro t _
      dsimp only [outgoing,incoming,incidence,u,v,orientation]
      split_ifs <;> ring
    rw [factor,ws,avg]
    ring
  have bound : (∑t,w t*(outgoing f t-incoming g t))≤1-doubleMass w := by
    nth_rw 1 [←ws]
    simp only [doubleMass,←sum_sub_distrib]
    apply sum_le_sum
    intro t _
    by_cases eq : |defect t.val|=2*q
    · rw [ite_eq_left eq,sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (wp t) (sub_nonpos.mpr (cut t eq))
    · rw [ite_eq_right eq,sub_zero]
      have diff : outgoing f t-incoming g t≤1 := by
        obtain ⟨a0,a1,b0,b1⟩ := vals t.val.val.1
        obtain ⟨c0,c1,d0,d1⟩ := vals t.val.val.2.1
        obtain ⟨e0,e1,h0,h1⟩ := vals t.val.val.2.2
        dsimp only [outgoing,incoming]
        split_ifs <;> linarith
      simpa using mul_le_mul_of_nonneg_left diff (wp t)
  have mass : doubleMass w≤1 := by
    rw [←ws]
    apply sum_le_sum
    intro t _
    split_ifs <;> first | exact le_rfl | exact wp t
  have units : exactMass w=0 := by simp [exactMass,unit]
  have z := test u v ub vb
  rw [units,mul_zero,zero_add] at z
  rw [iden] at bound
  have mr : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have inv : 1/(m:ℝ)≤1/2 := (div_le_iff₀ mr).mpr (by
    have lim : (2:ℝ)≤m := by exact_mod_cast hm
    linarith)
  have hc := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤H by
    have lim : (1:ℝ)≤H := by exact_mod_cast hp
    linarith) (abs_nonneg (drift w u))
  have mc := mul_le_mul_of_nonneg_right (show (1:ℝ)/2≤1-1/(m:ℝ) by linarith) (abs_nonneg (marginal w v))
  simp only [div_eq_mul_inv] at z hc mc bound ⊢
  linarith only [mass,bound,z,hc,mc,neg_le_abs (marginal w v),le_abs_self (drift w u),abs_nonneg (drift w u)]

end Erdos142BalancedFibers
