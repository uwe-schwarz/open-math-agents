import Erdos142OrbitApproximation
import Erdos142NegacyclicApproximation
import Erdos142ColoredOrbitCover
import Erdos142ColoredPacking

/-! Symmetric phase cells for invariant progression-free sets at dyadic orders. -/
noncomputable section
namespace Erdos142DyadicOrbit
open Finset Erdos142ColoredOrbitCover Erdos142General Erdos142General.Folds
open scoped ComplexConjugate Classical

abbrev Label := Bool × Fin 64
private abbrev Q : ℕ := 2^70

private def height (i : Fin 64) : ℤ := 2^65+2^i.val
private def code (a : Label) : ℤ := if a.1 then -height a.2 else height a.2
private def phase (a : Label) := ZMod.stdAddChar (code a : ZMod Q)

private lemma height_le (i : Fin 64) : 2^65 ≤ height i ∧ height i ≤ 2^65+2^64 := by
  have hi := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) i.isLt.le
  unfold height
  constructor
  · have : (0:ℤ)≤2^i.val := by positivity
    omega
  · omega

private lemma code_abs (i : Label) : (code i).natAbs ≤ 2^65+2^64 := by
  have h := height_le i.2
  unfold code
  split <;> omega

private lemma mid_unsigned (i j l : Fin 64)
    (h : height i+height l=height j+height j) : i=j ∧ l=j := by
  have e : (2:ℤ)^i.val+2^l.val=2^j.val+2^j.val := by dsimp [height] at h; omega
  have eq := congrArg (Int.castRingHom (ZMod (2^64-1))) e
  simp only [map_add,map_pow,map_ofNat] at eq
  obtain ⟨u,v⟩ := OrbitCaps.mersenne_separates (d:=64) (by decide) _ i.isLt _ j.isLt _ l.isLt eq
  exact ⟨Fin.ext u,Fin.ext v⟩

private lemma rigid (i j l : Label) (eq : phase i*phase l=phase j*phase j) : i=j ∧ l=j := by
  unfold phase at eq
  rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul] at eq
  have eq' := ZMod.injective_stdAddChar eq
  have zero : ((code i+code l-code j-code j : ℤ) : ZMod Q)=0 := by push_cast; linear_combination eq'
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have size : (code i+code l-code j-code j).natAbs<(Q:ℤ).natAbs := by
    have hi := code_abs i
    have hj := code_abs j
    have hl := code_abs l
    norm_num [Q] at hi hj hl ⊢
    omega
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd size
  obtain ⟨b,i⟩ := i
  obtain ⟨d,j⟩ := j
  obtain ⟨c,l⟩ := l
  have hi := height_le i
  have hj := height_le j
  have hl := height_le l
  cases b <;> cases d <;> cases c <;> simp [code] at e ⊢ <;> try omega
  all_goals exact mid_unsigned i j l (by omega)

/-- A fixed unit-circle palette has both midpoint separation and sign conjugacy. -/
private theorem floor_gap {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι→ℝ) (pos : ∀ i,0<v i) :
    ∃δ:ℝ,0<δ ∧ ∀i,8*δ<v i := by
  obtain ⟨i,_,le⟩ := univ.exists_min_image v univ_nonempty
  exact ⟨v i/9,div_pos (pos i) (by norm_num),fun j => by linarith [pos i,le j (mem_univ _)]⟩

theorem signed_palette : ∃ ψ : Bool × Fin 64→ℂ, ∃ δ:ℝ, 0<δ ∧
    (∀ i, ‖ψ i‖=1) ∧ (∀ c, ψ (true,c)=conj (ψ (false,c))) ∧
    ∀ i j l, ¬(i=j ∧ l=j) → 8*δ<‖ψ i*ψ l-ψ j*ψ j‖ := by
  let gap (t : Label × Label × Label) := if t.1=t.2.1 ∧ t.2.2=t.2.1 then (1:ℝ)
    else ‖phase t.1*phase t.2.2-phase t.2.1*phase t.2.1‖
  have pos (t) : 0<gap t := by
    dsimp only [gap]
    split_ifs with e
    · norm_num
    · exact norm_pos_iff.mpr (fun hz => e (rigid _ _ _ (sub_eq_zero.mp hz)))
  obtain ⟨δ,hδ,minim⟩ := floor_gap gap pos
  refine ⟨phase,δ,hδ,fun _=>AddChar.norm_apply ..,?_,?_⟩
  · intro c
    simp only [phase,code,ite_true,ite_false,Int.cast_neg,AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj,Bool.false_eq_true]
  · intro i j l fail
    have b := minim (i,j,l)
    simpa only [gap,fail,ite_false] using b

def proj {m : ℕ} : ZMod (2*m)→+*ZMod m := ZMod.castHom (dvd_mul_left ..) _
def sign {m : ℕ} (x : ZMod (2*m)) := decide (m≤x.val)

private theorem project {m : ℕ} [NeZero m] [NeZero (2*m)] (x : ZMod (2*m)) :
    (proj x).val=x.val%m := by
  calc
    _ = (proj (x.val : ZMod (2*m))).val := by rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [map_natCast,ZMod.val_natCast]

theorem split_val {m : ℕ} [NeZero m] [NeZero (2*m)] (x : ZMod (2*m)) :
    x.val=(proj x).val + (if sign x then m else 0) := by
  rw [project]
  have h := ZMod.val_lt x
  by_cases e : m≤x.val
  · simp only [sign,decide_eq_true e,ite_true]
    rw [Nat.mod_eq_sub_mod e,Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [sign,e,Nat.mod_eq_of_lt (by omega : x.val< m)]

def label {m : ℕ} (c : Cover m) (x : ZMod (2*m)) : Label := (sign x,c.color (proj x))

/-- Lifting a colored pair cover doubles its labels by the sign of the lift.
Points with matching projection are distinguished by their opposite signs. -/
theorem rotate_pair {m : ℕ} [NeZero m] [NeZero (2*m)] {ι : Type*}
    (sites : Finset (ZMod m)) (occupied : sites.Nonempty) (color : ZMod m→ι)
    (cover : ∀ a b : ZMod m, a≠b → ∃u, a+u∈sites ∧ b+u∈sites ∧ color (a+u)≠color (b+u))
    (a b : ZMod (2*m)) (diff : a≠b) :
    ∃w:ZMod (2*m), proj (a+w)∈sites ∧ proj (b+w)∈sites ∧
      (sign (a+w),color (proj (a+w))) ≠ (sign (b+w),color (proj (b+w))) := by
  by_cases eq : proj a=proj b
  · obtain ⟨z,hz⟩ := occupied
    obtain ⟨w,hw⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) (z-proj a)
    change proj w=z-proj a at hw
    have aa : proj (a+w)=z := by rw [map_add,hw]; abel
    have bb : proj (b+w)=z := by rwa [map_add,←eq,←map_add]
    refine ⟨w,aa ▸ hz,bb ▸ hz,?_⟩
    intro same
    have se : sign (a+w)=sign (b+w) := congrArg Prod.fst same
    apply diff
    apply add_right_cancel (b:=w)
    apply ZMod.val_injective
    rw [split_val (a+w),split_val (b+w),aa,bb,se]
  · obtain ⟨u,ha,hb,d⟩ := cover _ _ eq
    obtain ⟨w,hw⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) u
    change proj w=u at hw
    refine ⟨w,by simpa only [map_add,hw] using ha,by simpa only [map_add,hw] using hb,?_⟩
    intro same
    exact d (by simpa only [map_add,hw] using congrArg Prod.snd same)

private theorem cover_any {m : ℕ} [NeZero m] (hm : 2≤ m) (c : Cover m) (a b l : ZMod m) :
    ∃ t, a+t∈c.sites ∧ b+t∈c.sites ∧ l+t∈c.sites := by
  by_cases eq : a=b
  · by_cases eq' : a=l
    · let _ : Fact (1 < m) := ⟨by omega⟩
      have one : (1:ZMod m)≠0 := one_ne_zero
      have ne : a≠a+1 := fun h => one (by linear_combination -h)
      obtain ⟨t,hit,_⟩ := c.covers a (a+1) l ne
      exact ⟨t,hit,eq ▸ hit,eq' ▸ hit⟩
    · obtain ⟨t,ha,hl,hb,_⟩ := c.covers a l b eq'
      exact ⟨t,ha,hb,hl⟩
  · obtain ⟨t,ha,hb,hl,_⟩ := c.covers a b l eq
    exact ⟨t,ha,hb,hl⟩

private theorem rotate {m : ℕ} [NeZero m] [NeZero (2*m)] (hm : 2≤ m) (c : Cover m)
    (a b l : ZMod (2*m)) (diff : a≠b) : ∃ t : ZMod (2*m),
      proj (a+t)∈c.sites ∧ proj (b+t)∈c.sites ∧ proj (l+t)∈c.sites ∧
        label c (a+t) ≠ label c (b+t) := by
  have lift (t : ZMod m) : ∃ w : ZMod (2*m), proj w=t :=
    ZMod.castHom_surjective _ t
  by_cases eq : proj a=proj b
  · obtain ⟨u,hitA,hitB,hitL⟩ := cover_any hm c (proj a) (proj b) (proj l)
    obtain ⟨t,ht⟩ := lift u
    refine ⟨t,by simpa only [map_add,ht] using hitA,by simpa only [map_add,ht] using hitB,
      by simpa only [map_add,ht] using hitL,?_⟩
    intro same
    have se := congrArg Prod.fst same
    change sign (a+t)=sign (b+t) at se
    have pe : proj (a+t)=proj (b+t) := by simp [eq]
    apply diff
    apply add_right_cancel (b:=t)
    apply ZMod.val_injective
    rw [split_val (a+t),split_val (b+t),se,pe]
  · obtain ⟨u,ha,hb,hl,ne⟩ := c.covers (proj a) (proj b) (proj l) eq
    obtain ⟨t,ht⟩ := lift u
    refine ⟨t,by simpa only [map_add,ht] using ha,by simpa only [map_add,ht] using hb,
      by simpa only [map_add,ht] using hl,?_⟩
    intro same
    exact ne (by simpa only [label,map_add,ht] using congrArg Prod.snd same)

theorem translate_filter {p : ℕ} [NeZero p] (S D : Finset (ZMod p)) :
    ∃ t : ZMod p, ∃ B⊆S, S.card*D.card≤p*B.card ∧ ∀ b∈B,t+b∈D := by
  let F (t : ZMod p) := S.filter (fun y=>t+y∈D)
  have count (t : ZMod p) : (F t).card=∑ y∈S,if t+y∈D then 1 else 0 := by
    exact card_filter ..
  have sum (y : ZMod p) : (∑ t : ZMod p, if t+y∈D then 1 else 0 : ℕ)=D.card := by
    rw [←Equiv.sum_comp (Equiv.addRight y).symm (fun t : ZMod p=> if t+y∈D then 1 else 0)]
    simp
  obtain ⟨t,_,best⟩ := univ.exists_max_image (fun t=> (F t).card) univ_nonempty
  refine ⟨t,F t,filter_subset ..,?_,fun b hb=>(mem_filter.mp hb).2⟩
  calc
    _ = ∑ y∈S,∑ t : ZMod p,if t+y∈D then 1 else 0 := by simp [sum]
    _ = ∑ t,(F t).card := by simp_rw [count]; rw [sum_comm]
    _ ≤ ∑ _u : ZMod p,(F t).card := sum_le_sum best
    _ = _ := by simp [ZMod.card]

def orbit {m p : ℕ} (g : ZMod p) (x : ZMod (2*m)) := g^x.val

theorem orbit_add {m p : ℕ} [NeZero (2*m)] {g : ZMod p}
    (hg : IsPrimitiveRoot g (2*m)) (a b : ZMod (2*m)) :
    orbit g (a+b) = orbit g a*orbit g b := by
  rw [orbit,orbit,orbit,ZMod.val_add,←pow_add]
  simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (a.val+b.val)

theorem signed_phase {m p : ℕ} [NeZero m] [NeZero (2*m)] [NeZero p] {g : ZMod p}
    (neg : g^m = -1) (a : ZMod (2*m)) (x : ZMod p) :
    ZMod.stdAddChar (orbit g a*x) = if sign a then conj (ZMod.stdAddChar (g^(proj a).val*x))
       else ZMod.stdAddChar (g^(proj a).val*x) := by
  rw [orbit,split_val a]
  cases h : sign a <;> simp [pow_add,neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

private theorem prod_error {a b u v : ℂ} (hb : ‖b‖=1) (hu : ‖u‖=1) :
    ‖a*b-u*v‖≤‖a-u‖+‖b-v‖ := by
  rw [show a*b-u*v=(a-u)*b+u*(b-v) by ring]
  exact (norm_add_le ..).trans_eq (by rw [norm_mul,norm_mul,hb,hu,mul_one,one_mul])

private theorem absorb {p d M s b n : ℕ} (hp : 0<p) {v : ℝ}
    (scale : 1≤(M:ℝ)*v) (many : v^d*p≤(n:ℝ)) (avg : s*n≤p*b) :
    s≤M^d*b := by
  have fac : 1≤((M:ℝ)*v)^d := one_le_pow₀ scale
  rw [mul_pow] at fac
  have room : (p:ℝ)≤M^d*(n:ℝ) := calc
    _ ≤ ((M:ℝ)^d*v^d)*p := le_mul_of_one_le_left (by positivity) fac
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left many (by positivity)
  have bound : (s:ℝ)*p ≤ (M:ℝ)^d*b*p := calc
    _ ≤ s*((M:ℝ)^d*n) := mul_le_mul_of_nonneg_left room (by positivity)
    _ = (M:ℝ)^d*(s*n) := by ring
    _ ≤ (M:ℝ)^d*(p*b) := mul_le_mul_of_nonneg_left (by exact_mod_cast avg) (by positivity)
    _ = _ := by ring
  exact_mod_cast (mul_le_mul_iff_left₀ (show (0:ℝ)<p by exact_mod_cast hp)).mp bound

private theorem phase_cell {m p M : ℕ} [NeZero m] [NeZero (2*m)] [NeZero p]
    (g : ZMod p) (neg : g^m = -1)
    (c : Cover m) (ψ : Label→ℂ) (unit : ∀i,‖ψ i‖=1) (swap : ∀i,ψ (true,i)=conj (ψ (false,i)))
    {δ r : ℝ} (rp : 0<r) (r1 : r≤1) (rδ : 2*Real.pi*r≤δ)
    (sc : 1≤(M:ℝ)*(r/4))
    (approx : ∀ θ : Fin m→ℂ, (∀i,‖θ i‖=1) → ∃x:ZMod p,∀i:Fin m,‖ZMod.stdAddChar (g^i.val*x)-θ i‖≤δ)
    (S : Finset (ZMod p)) :
    ∃ t : ZMod p, ∃ B⊆S, S.card≤M^c.sites.card*B.card ∧
      ∀ a : ZMod (2*m), proj a∈c.sites → ∀ b∈B,
      ‖ZMod.stdAddChar (orbit g a*(t+b))-ψ (label c a)‖≤2*δ := by
  let θ (i : Fin m) := ψ (false,c.color (i.val:ZMod m))
  obtain ⟨x,hx⟩ := approx θ (fun i=>unit _)
  have center (u : c.sites) : ‖ZMod.stdAddChar (g^u.val.val*x)-ψ (false,c.color u.val)‖≤δ := by
    simpa only [θ,ZMod.natCast_zmod_val] using hx ⟨u.val.val,ZMod.val_lt _⟩
  obtain ⟨D,dc,dh⟩ := Erdos142OrbitApproximation.many_nearby _ _ rp r1 x center
  rw [Fintype.card_coe] at dc
  obtain ⟨t,B,sub,avg,cell⟩ := translate_filter S D
  refine ⟨t,B,sub,absorb (NeZero.pos p) sc dc avg,?_⟩
  intro a occ b hb
  have bound := (dh (t+b) (cell _ hb) ⟨proj a,occ⟩).trans (by linarith : δ+2*Real.pi*r≤2*δ)
  rw [signed_phase neg]
  unfold label
  cases eq : sign a
  · simpa only [Bool.false_eq_true,ite_false] using bound
  · simp only [eq_self,ite_true,swap,←map_sub,Complex.norm_conj]
    exact bound

private theorem finite_pack {m p k M : ℕ} [NeZero p] (hm : 2 ≤ m) (hk : 3≤k)
    (g : ZMod p) (hg : IsPrimitiveRoot g (2*m)) (neg : g^m = -1)
    (c : Cover m) (ψ : Label→ℂ) (unit : ∀i,‖ψ i‖=1)
    (swap : ∀i,ψ (true,i)=conj (ψ (false,i)))
    {δ r₀ : ℝ} (rp : 0<r₀) (r1 : r₀≤1) (rδ : 2*Real.pi*r₀≤δ)
    (sep : ∀ i j l, ¬(i=j ∧ l=j) → 8*δ<‖ψ i*ψ l-ψ j*ψ j‖)
    (sc : 1≤(M:ℝ)*(r₀/4))
    (approx : ∀ θ : Fin m→ℂ, (∀i,‖θ i‖=1) → ∃x:ZMod p,∀i:Fin m,‖ZMod.stdAddChar (g^i.val*x)-θ i‖≤δ) :
    ∃ A : Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      (2*m)*r k (p/2)≤M^c.sites.card*A.card := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨S,free,card⟩ := OrbitCaps.interval_fiber (k:=k) (by omega) (NeZero.pos p)
  obtain ⟨t,B,sub,sz,cell⟩ := phase_cell g neg c ψ unit swap rp r1 rδ sc approx S
  let T := univ.image (orbit (m:=m) g)
  have inj : Function.Injective (orbit (m:=m) g) := fun a b e =>
    ZMod.val_injective _ (hg.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) e)
  have tc : T.card=2*m := by simp [T,card_image_of_injective _ inj,ZMod.card]
  have un : IsUnit g := hg.isUnit (NeZero.ne (2*m))
  have units (a:T) : IsUnit a.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    exact hi ▸ un.pow i.val
  let ph (a : ZMod (2*m)) (v : ZMod p) := ZMod.stdAddChar (orbit g a*(t+v))
  have isolate (a b l : ZMod (2*m)) (ne : a≠b) (x y z : ZMod p)
      (hx : x∈B) (hy : y∈B) (hz : z∈B)
      (rel : orbit g a*(t+x)+orbit g l*(t+z)=orbit g b*(t+y)+orbit g b*(t+y)) : False := by
    obtain ⟨w,ha,hb,hl,diff⟩ := rotate hm c a b l ne
    have eq : ph (a+w) x*ph (l+w) z=ph (b+w) y*ph (b+w) y := by
      dsimp [ph]
      rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
      apply congrArg ZMod.stdAddChar
      simp only [orbit_add hg]
      linear_combination (orbit g w)*rel
    have bound (u v : ZMod (2*m)) (hu : proj u∈c.sites) (hv : proj v∈c.sites)
        (i j : ZMod p) (hi : i∈B) (hj : j∈B) :
        ‖ph u i*ph v j-ψ (label c u)*ψ (label c v)‖ ≤ 4*δ := by
      have bnd := prod_error (a:=ph u i) (v:=ψ (label c v)) (show ‖ph v j‖=1 from AddChar.norm_apply ..)
        (unit (label c u))
      have e₁ : ‖ph u i-ψ (label c u)‖ ≤ 2*δ := cell u hu i hi
      have e₂ : ‖ph v j-ψ (label c v)‖ ≤ 2*δ := cell v hv j hj
      linarith
    let A₁ := ψ (label c (a+w))*ψ (label c (l+w))
    let B₁ := ψ (label c (b+w))*ψ (label c (b+w))
    let C₁ := ph (b+w) y*ph (b+w) y
    have e₁ := bound _ _ ha hl _ _ hx hz
    rw [eq,norm_sub_rev] at e₁
    have e₂ := bound _ _ hb hb _ _ hy hy
    have gap := sep (label c (a+w)) (label c (b+w)) (label c (l+w)) (fun h => diff h.1)
    have tri := norm_sub_le_norm_sub_add_norm_sub A₁ C₁ B₁
    dsimp [A₁,B₁,C₁] at tri
    linarith
  have same (i j l:T) (x : ZMod p) (hx : x∈B) (y : ZMod p) (hy : y∈B)
      (z : ZMod p) (hz : z∈B)
      (rel : i.val*(t+x)+l.val*(t+z)=j.val*(t+y)+j.val*(t+y)) : i=j ∧ l=j := by
    obtain ⟨a,_,ea⟩ := mem_image.mp i.property
    obtain ⟨b,_,eb⟩ := mem_image.mp j.property
    obtain ⟨l',_,el⟩ := mem_image.mp l.property
    rw [←ea,←eb,←el] at rel
    have eq₁ : a=b := by_contra fun h=>isolate a b l' h _ _ _ hx hy hz rel
    have eq₂ : l'=b := by_contra fun h=>isolate l' b a h _ _ _ hz hy hx (by rwa [add_comm] at rel)
    exact ⟨Subtype.ext (ea ▸ eb ▸ congrArg (orbit g) eq₁),Subtype.ext (el ▸ eb ▸ congrArg (orbit g) eq₂)⟩
  obtain ⟨A,freeA,num,st,_⟩ := Erdos142PrimeOrbits.unite_units_image hk T B t units
    (fun a d words => free a d (fun j hj=>sub (words j hj))) same
  have stable (v : ZMod p) (hv : v∈T) : g*v∈T := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    have one : orbit (m:=m) g 1=g := by
      rw [orbit,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega),pow_one]
    exact mem_image.mpr ⟨1+a,mem_univ _,by rw [orbit_add hg,one]⟩
  refine ⟨A,freeA,st g un stable,?_⟩
  rw [num,tc,←card]
  calc _ ≤ (2*m)*(M^c.sites.card*B.card) := Nat.mul_le_mul_left _ sz
       _ = _ := by ring

private theorem cell_budget {δ : ℝ} (δp : 0<δ) :
    ∃r₀ : ℝ, ∃M : ℕ, 0<r₀ ∧ r₀≤1 ∧ 2*Real.pi*r₀≤δ ∧ 1≤(M:ℝ)*(r₀/4) ∧ 0<M := by
  let r₀ := min 1 (δ/(2*Real.pi))
  have rp : 0<r₀ := lt_min (by norm_num) (by positivity)
  have r1 : r₀≤1 := min_le_left .. 
  have rδ : 2*Real.pi*r₀≤δ := by
    have := (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp (min_le_right 1 (δ/(2*Real.pi)))
    linarith only [this]
  obtain ⟨M,hM⟩ := exists_nat_gt (4/r₀)
  have sc : 1≤(M:ℝ)*(r₀/4) := by
    have b := (div_lt_iff₀ rp).mp hM
    linarith
  have mp : 0<M := by exact_mod_cast (lt_trans (show 0<4/r₀ by positivity) hM)
  exact ⟨r₀,M,rp,r1,rδ,sc,mp⟩

/-- Fixed constants suffice for all sufficiently large power-of-two half-orders.
The exponent in the cardinality loss has cube at most C times m squared. -/
theorem dyadic_packing : ∃ M C H J : ℕ, 0<M ∧ 0<J ∧ ∀ m≥H, (∃s:ℕ,m=2^s) →
    ∀ (p : ℕ) [Fact p.Prime] (g : ZMod p), IsPrimitiveRoot g (2*m) →
    (m*(J*m))^m<p → ∀ k≥3, ∃ d : ℕ, d^3≤C*m^2 ∧
    ∃ A : Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧ (2*m)*r k (p/2)≤M^d*A.card := by
  obtain ⟨ψ,δ,δp,unit,swap,sep⟩ := signed_palette
  obtain ⟨C,H,covers⟩ := Erdos142ColoredOrbitCover.exists_cover
  obtain ⟨r₀,M,rp,r1,rδ,sc,mp⟩ := cell_budget δp
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/δ^2)
  have jδ := (div_lt_iff₀ (by positivity : 0<δ^2)).mp hJ
  have jp : 0<J := by exact_mod_cast (lt_trans (show 0<2/δ^2 by positivity) hJ)
  refine ⟨M,C,max H 2,J,mp,jp,?_⟩
  intro m hm pw p inst g hg large k hk
  have hm2 : 2 ≤ m := (le_max_right H 2).trans hm
  obtain ⟨c,count⟩ := covers m ((le_max_left H 2).trans hm)
  have deg : (2*m).totient=m := by
    obtain ⟨s,rfl⟩ := pw
    rw [←pow_succ',Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have width : 2*(m:ℝ)≤((J*m:ℕ):ℝ)*δ^2 := by
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right jδ.le (show (0:ℝ) ≤ m by positivity)]
  have neg : g^m = -1 := (hg.pow (by omega) (Nat.mul_comm 2 m)).eq_neg_one_of_two_right
  refine ⟨c.sites.card,count,finite_pack hm2 hk g hg neg c ψ unit swap rp r1 rδ sep sc ?_⟩
  intro θ hθ
  apply Erdos142OrbitApproximation.simultaneous _ (Nat.mul_pos jp (by omega : 0 < m)) _ θ hθ δp width
  apply Erdos142OrbitIndependence.bounded_independent (by omega : 0<2*m) hg deg.ge
  rwa [deg]


/-- All sufficiently large radices, including a single fixed radix, admit
the stated cardinality transfer for every sufficiently large half-order m.
The modulus is composite or prime according to b and m. -/
theorem negacyclic_packing : ∃ M C H B : ℕ, 0<M ∧ 2≤B ∧ ∀ m≥H, ∀ b≥B, ∀ k≥3,
    ∃ d : ℕ, d^3≤C*m^2 ∧ ∃ A : Finset (ZMod (b^m+1)),
    Free k A ∧ A.image ((b:ZMod (b^m+1))*·)=A ∧ (2*m)*r k ((b^m+1)/2)≤M^d*A.card := by
  obtain ⟨ψ,δ,δp,unit,swap,sep⟩ := signed_palette
  obtain ⟨C,H,covers⟩ := Erdos142ColoredOrbitCover.exists_cover
  obtain ⟨r₀,M,rp,r1,rδ,sc,mp⟩ := cell_budget δp
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.pi/δ+1)
  refine ⟨M,C,max H 2,max B 2,mp,le_max_right ..,?_⟩
  intro m hm b hb k hk
  have hm2 := (le_max_right H 2).trans hm
  have hb2 := (le_max_right B 2).trans hb
  obtain ⟨c,count⟩ := covers m ((le_max_left H 2).trans hm)
  have upper : Real.pi/((b:ℝ)-1) ≤ δ := by
    have bb : (B:ℝ)≤b := by exact_mod_cast (le_max_left B 2).trans hb
    have cond : Real.pi/δ ≤ (b:ℝ)-1 := by linarith
    have lb : (1:ℝ)<b := by exact_mod_cast (by omega : 1<b)
    exact (div_le_iff₀ (sub_pos.mpr lb)).mpr (by simpa [mul_comm] using (div_le_iff₀ δp).mp cond)
  refine ⟨c.sites.card,count,finite_pack hm2 hk _ (Erdos142NegacyclicApproximation.radix_primitive
    hb2 (by omega)) Erdos142NegacyclicApproximation.radix_half_turn c ψ unit swap
    rp r1 rδ sep sc ?_⟩
  intro θ hθ
  obtain ⟨x,hit⟩ := Erdos142NegacyclicApproximation.approximate hb2 (by omega : 0 < m) θ hθ
  exact ⟨x,fun i=>(hit i).trans upper⟩

end Erdos142DyadicOrbit
