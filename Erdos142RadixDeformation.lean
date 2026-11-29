import Erdos142PhaseDeformation
import Erdos142SumsetModel

/-! Perturb a two-copy embedding while preserving each source residue modulo q.
Only midpoint defects divisible by the chosen radix constrain the deformation. -/
noncomputable section
namespace Erdos142RadixDeformation
open Finset Erdos142General Erdos142Deformation
open scoped Classical

/-- A two-site encoding packs both copies if every encoded midpoint projects
to a true midpoint. The sites need not be consecutive. -/
theorem two_sites {A : Finset ℕ} {k T : ℕ} (hk : 3≤k) (cap : APFree k A)
    (F : ℕ→Fin 2→ℕ) (fit : ∀x∈A,∀b,F x b<T)
    (bits : ∀x∈A,Function.Injective (F x))
    (mid : ∀x∈A,∀y∈A,∀z∈A,∀b c d,F x b+F z d=2*F y c → x+z=2*y) :
    2*A.card≤r k T := by
  classical
  let Y := (A ×ˢ (univ : Finset (Fin 2))).image (fun p=>F p.1 p.2)
  have inj : Set.InjOn (fun p : ℕ×Fin 2=>F p.1 p.2) (↑(A ×ˢ (univ : Finset (Fin 2)))) := by
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy e
    have xa := (mem_product.mp hx).1
    have ya := (mem_product.mp hy).1
    change F x b=F y c at e
    have ident := mid x xa y ya y ya b c c (by rw [e]; omega)
    obtain rfl : x=y := by omega
    exact Prod.ext rfl (bits _ xa e)
  have card : Y.card=2*A.card := by simp [Y,card_image_of_injOn inj,Nat.mul_comm]
  have fits : Y⊆range T := by
    intro u hu
    obtain ⟨⟨x,b⟩,h,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (fit x (mem_product.mp h).1 b)
  have free : APFree k Y := by
    intro a d line
    by_contra nz
    have pick (i : ℕ) : ∃x : ℕ×Fin 2,i<k → x.1∈A ∧ F x.1 x.2=a+i*d := by
      by_cases hi : i<k
      · obtain ⟨p,hp,e⟩ := mem_image.mp (line i hi)
        exact ⟨p,fun _=>⟨(mem_product.mp hp).1,e⟩⟩
      · exact ⟨(0,0),fun h=>False.elim (hi h)⟩
    choose p hp using pick
    let x (j : ℕ) := (p j).1
    let b (j : ℕ) := (p j).2
    have hits (j) (hj : j<k) : x j∈A := (hp j hj).1
    have placed (j) (hj : j<k) : F (x j) (b j)=a+j*d := (hp j hj).2
    have seq (j) (hj : j+2<k) : x j+x (j+2)=2*x (j+1) := by
      apply mid _ (hits j (by omega)) _ (hits (j+1) (by omega)) _ (hits (j+2) hj)
          (b j) (b (j+1)) (b (j+2))
      rw [placed _ (by omega),placed _ hj,placed _ (by omega)]
      ring
    have first := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap x hits seq
    have second := seq 0 (by omega)
    change x 0+x 2=2*x 1 at second
    have const (j : Fin 3) : x j=x 0 := by
      rcases j with ⟨j,hj⟩
      change x j=x 0
      interval_cases j <;> omega
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 3=>b i) (by simp)
    have li := placed i (by have := i.isLt; omega)
    have lj := placed j (by have := j.isLt; omega)
    change b i=b j at e
    rw [const i,e] at li
    rw [const j] at lj
    exact ne (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero nz)
      (Nat.add_left_cancel (li.symm.trans lj))))
  exact card ▸ le_r fits free

/-- The signed margin only has to hold for triples with matching residues.
The range grows by q(H+2) when the correction is bounded by H. -/
theorem embed {A : Finset ℕ} {k N H m q : ℕ} (hq : 0<q) (hm : 2≤m) (hk : 3≤k)
    (fit : A⊆range N) (cap : APFree k A) (h : ℕ→ℝ) (box : ∀x∈A,0≤h x ∧ h x≤H)
    (sep : ∀x∈A,∀y∈A,∀z∈A,Nat.ModEq q (x+z) (2*y) →
      (x+z<2*y → 4-2/(m:ℝ)≤2*(2*(y:ℝ)-x-z)/q+2*h y-h x-h z) ∧
      (2*y<x+z → 4-2/(m:ℝ)≤2*((x:ℝ)+z-2*y)/q+h x+h z-2*h y)) :
    (2-2/(m:ℝ))*A.card≤r k (2*N+q*(H+2)) := by
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  let v (x : ℕ) : ℝ := (x%q:ℕ)/(q:ℝ)+h x
  have vb (x) (hx : x∈A) : 0≤v x ∧ v x≤(H+1:ℕ) := by
    have bound : ((x%q:ℕ):ℝ)<q := by exact_mod_cast Nat.mod_lt x hq
    have lo := (box x hx).1
    have hi := (box x hx).2
    dsimp only [v]
    push_cast
    exact ⟨by positivity, by linarith only [(div_lt_one qr).mpr bound,hi]⟩
  obtain ⟨B,sub,t,θ,size,info⟩ := Erdos142PhaseDeformation.phase hm v vb
  let center (x : ℕ) := x+q*(x/q+t x)
  let F (x : ℕ) (b : Fin 2) := center x+q*b.val
  have fits (x) (hx : x∈B) (b : Fin 2) : F x b<2*N+q*(H+2) := by
    have lt := mem_range.mp (fit (sub hx))
    have lim := (info x hx).1
    have cost := Nat.mul_le_mul_left q (show t x+b.val≤H+2 by have := b.isLt; omega)
    have head := Nat.mul_div_le x q
    dsimp only [F,center]
    rw [Nat.mul_add] at cost ⊢
    omega
  have bits (x : ℕ) (_ : x∈B) : Function.Injective (F x) := by
    intro b c e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e))
  have base (x : ℕ) :
      (center x:ℝ)/q=2*(x:ℝ)/q+t x-(x%q:ℕ)/(q:ℝ) := by
    have split : (q:ℝ)*(x/q:ℕ)+(x%q:ℕ)=x := by exact_mod_cast Nat.div_add_mod x q
    dsimp only [center]
    push_cast
    field_simp [qr.ne']
    linarith only [split]
  have loc (x) (hx : x∈B) :
      (center x:ℝ)/q≤2*(x:ℝ)/q+h x+θ ∧
      2*(x:ℝ)/q+h x+θ<(center x:ℝ)/q+1-1/(m:ℝ) := by
    rw [base]
    obtain ⟨low,high⟩ := (info x hx).2
    dsimp only [v] at low high
    constructor <;> linarith
  have modF (x) (b) : Nat.ModEq q (F x b) x := by
    change (x+q*(x/q+t x)+q*b.val)%q=x%q
    simp
  have realF (x) (b) : (F x b:ℝ)/q=(center x:ℝ)/q+b.val := by
    dsimp only [F]
    push_cast
    field_simp [qr.ne']
  have mid (x) (hx : x∈B) (y) (hy : y∈B) (z) (hz : z∈B) (b c d)
      (eq : F x b+F z d=2*F y c) : x+z=2*y := by
    have residue := (modF x b).add (modF z d)
    rw [eq] at residue
    have congr := residue.symm.trans ((modF y c).mul_left 2)
    have er : ((F x b:ℝ)+(F z d:ℝ))/q=2*((F y c:ℝ)/q) := by
      have er' : (F x b:ℝ)+F z d=2*F y c := by exact_mod_cast eq
      rw [er']; ring
    rw [add_div,realF,realF,realF] at er
    have xb := loc x hx
    have yb := loc y hy
    have zb := loc z hz
    have bw (u : Fin 2) : (u.val:ℝ)≤1 := by exact_mod_cast (show u.val≤1 by have := u.isLt; omega)
    have bn (u : Fin 2) : (0:ℝ)≤u.val := Nat.cast_nonneg _
    have low := (sep x (sub hx) y (sub hy) z (sub hz) congr).1
    have high := (sep x (sub hx) y (sub hy) z (sub hz) congr).2
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have margin := low lt
      simp only [div_eq_mul_inv] at margin xb yb zb er
      linarith only [margin,xb.1,zb.1,yb.2,er,bw b,bw d,bn c]
    · have margin := high gt
      simp only [div_eq_mul_inv] at margin xb yb zb er
      linarith only [margin,xb.2,zb.2,yb.1,er,bw c,bn b,bn d]
  have free : APFree k B := fun a d terms=>cap a d (fun j hj=>sub (terms j hj))
  have bound : 2*(B.card:ℝ)≤r k (2*N+q*(H+2)) := by
    exact_mod_cast two_sites hk free F fits bits mid
  simp only [div_eq_mul_inv] at size ⊢
  linarith only [size,bound]

/-- Nonzero source defects divisible by q. -/
abbrev RadixTriples (q : ℕ) (A : Finset ℕ) :=
  {t : Triples A // Nat.ModEq q (t.val.1.val+t.val.2.2.val) (2*t.val.2.1.val)}

def charge {A : Finset ℕ} {q : ℕ} (K τ : ℝ) (h u : A→ℝ) (v : RadixTriples q A) : ℝ :=
  let t := v.val
  2*|defect t|/q-τ+orientation t*(h t.val.1+h t.val.2.2-2*h t.val.2.1)+
    K*(u t.val.1+u t.val.2.1+u t.val.2.2)

private theorem infeasible {A : Finset ℕ} {k N H m q : ℕ} (hq : 0<q) (hm : 2≤m) (hk : 3≤k)
    (fit : A⊆range N) (cap : APFree k A) {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (bad : (r k (2*N+q*(H+2)):ℝ)+6*K/σ<(2-2/(m:ℝ))*A.card)
    (h u : A→ℝ) (hb : h∈Set.Icc 0 (fun _ => (H:ℝ))) (prob : u∈stdSimplex ℝ A) :
    ¬∀v : RadixTriples q A, 0≤charge K (4-2/(m:ℝ)+σ) h u v := by
  classical
  intro good
  obtain ⟨B,sub,cost,small⟩ := budget_trim kn sp u prob
  let lift (x : ℕ) := if hx : x∈A then h ⟨x,hx⟩ else 0
  have val (x) (hx : x∈B) : lift x=h ⟨x,sub hx⟩ := dite_eq_left (sub hx)
  have box (x) (hx : x∈B) : 0≤lift x ∧ lift x≤H := by
    rw [val x hx]
    exact ⟨hb.1 _,hb.2 _⟩
  have free : APFree k B := fun a d terms=>cap a d (fun j hj=>sub (terms j hj))
  have bound := embed hq hm hk (sub.trans fit) free lift box (fun x hx y hy z hz congr=>by
    have pos := small x hx; have mid := small y hy; have last := small z hz
    have margin (ne : x+z≠2*y) :=
      good ⟨⟨(⟨x,sub hx⟩,⟨y,sub hy⟩,⟨z,sub hz⟩),ne⟩,congr⟩
    rw [val x hx,val y hy,val z hz]
    constructor
    · intro lt
      have bound := margin lt.ne
      have lr : (x:ℝ)+z<2*y := by exact_mod_cast lt
      simp only [charge,orientation,defect,ite_eq_left lt,abs_of_neg (sub_neg.mpr lr),
        div_eq_mul_inv] at bound
      simp only [div_eq_mul_inv]
      linarith only [bound,pos,mid,last]
    · intro gt
      have bound := margin gt.ne'
      have lr : 2*(y:ℝ)<x+z := by exact_mod_cast gt
      simp only [charge,orientation,defect,ite_eq_right gt.not_gt,abs_of_pos (sub_pos.mpr lr),
        div_eq_mul_inv] at bound
      simp only [div_eq_mul_inv]
      linarith only [bound,pos,mid,last])
  have mr : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  have cf : 0≤2-2/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have cm : 2-2/(m:ℝ)≤2 := sub_le_self _ (by positivity)
  have size := mul_le_mul_of_nonneg_left cost cf
  have err := mul_le_mul_of_nonneg_right cm (by positivity : 0≤3*K/σ)
  simp only [div_eq_mul_inv] at bad bound size err
  nlinarith only [bad,bound,size,err]

/-- Expected normalized defect, measured in units of the chosen radix. -/
def meanGap {q : ℕ} {A : Finset ℕ} (w : RadixTriples q A→ℝ) :=
  ∑t,w t*(|defect t.val|/q)

def drift {q : ℕ} {A : Finset ℕ} (w : RadixTriples q A→ℝ) (g : A→ℝ) :=
  ∑v,w v*(orientation v.val*(g v.val.val.1+g v.val.val.2.2-2*g v.val.val.2.1))

def load {q : ℕ} {A : Finset ℕ} (w : RadixTriples q A→ℝ) (a : A) :=
  let u : A→ℝ := Pi.single a 1
  ∑v,w v*(u v.val.val.1+u v.val.val.2.1+u v.val.val.2.2)

/-- Affine payoff with an arbitrary fixed offset at each source triple. -/
def affineCharge {A : Finset ℕ} {q : ℕ} (base : RadixTriples q A→ℝ) (K τ : ℝ)
    (h u : A→ℝ) (v : RadixTriples q A) :=
  let t := v.val
  base v-τ+orientation t*(h t.val.1+h t.val.2.2-2*h t.val.2.1)+
    K*(u t.val.1+u t.val.2.1+u t.val.2.2)

/-- Separation with independent height and vertex budgets. -/
theorem dual {A : Finset ℕ} {H q : ℕ} (ne : A.Nonempty) (base : RadixTriples q A→ℝ)
    (K τ : ℝ) (missed : ∀h u : A→ℝ, h∈Set.Icc 0 (fun _=>(H:ℝ)) →
      u∈stdSimplex ℝ A → ¬∀v,0≤affineCharge base K τ h u v) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        (∑t,w t*base t) + H*|drift w g| + K*load w a < τ := by
  classical
  let box := Set.Icc (0:A→ℝ) (fun _ => (H:ℝ))
  let domain := box ×ˢ stdSimplex ℝ A
  let f (p : (A→ℝ)×(A→ℝ)) := fun t : RadixTriples q A => affineCharge base K τ p.1 p.2 t
  have dn : domain.Nonempty := by
    obtain ⟨a,ha⟩ := ne
    exact ⟨(0,Pi.single ⟨a,ha⟩ 1),⟨le_rfl,fun _ => Nat.cast_nonneg _⟩,single_mem_stdSimplex _ _⟩
  have dc : IsCompact domain := isCompact_Icc.prod (isCompact_stdSimplex ℝ A)
  have cv : Convex ℝ domain := (convex_Icc ..).prod (convex_stdSimplex ℝ A)
  have cont : Continuous f := by
    apply continuous_pi
    intro t
    dsimp only [f,affineCharge]
    fun_prop
  have fc : Convex ℝ (f '' domain) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨a•x+b•y,cv hx hy ha hb hab,?_⟩
    funext t
    simp only [f,affineCharge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(base t-τ)*hab
  have miss (v : RadixTriples q A→ℝ) (hv : v∈f '' domain) : ∃t,v t<0 := by
    obtain ⟨⟨h,u⟩,hu,rfl⟩ := hv
    by_contra! good
    exact missed h u hu.1 hu.2 good
  obtain ⟨w,wp,ws,wn⟩ := separate _ (dn.image f) (dc.image cont) fc miss
  have neg (h : A→ℝ) (hb : h∈Set.Icc 0 (fun _=>(H:ℝ))) (u : A→ℝ)
      (ub : u∈stdSimplex ℝ A) := wn _ ⟨(h,u),⟨hb,ub⟩,rfl⟩
  refine ⟨w,wp,ws,?_⟩
  have test (g : A→ℝ) (gg : ∀x, g x∈Set.Icc 0 1) (a : A) :
      (∑t,w t*base t)+H*drift w g+K*load w a<τ := by
    let h := fun x => (H:ℝ)*g x
    have hb : h∈Set.Icc 0 (fun _ => (H:ℝ)) :=
      ⟨fun x => mul_nonneg (Nat.cast_nonneg _) (gg x).1,
       fun x => by simpa [h] using mul_le_mul_of_nonneg_left (gg x).2 (Nat.cast_nonneg H : (0:ℝ)≤H)⟩
    have b := neg _ hb _ (single_mem_stdSimplex ℝ a)
    have rewr : (∑t,w t*affineCharge base K τ h (Pi.single a 1) t) =
        (∑t,w t*base t)+H*drift w g+K*load w a-(τ)*(∑t,w t) := by
      simp only [drift,load,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      simp only [h,affineCharge]
      ring
    change (∑ t, w t*affineCharge base K τ h (Pi.single a 1) t)<0 at b
    rw [rewr,ws,mul_one] at b
    linarith
  intro g gg a
  by_cases pos : 0≤drift w g
  · rw [abs_of_nonneg pos]
    exact test g gg a
  · let h := fun x => 1-g x
    have hb (x : A) : h x∈Set.Icc 0 1 := by
      obtain ⟨lo,hi⟩ := gg x
      exact ⟨sub_nonneg.mpr hi,sub_le_self _ lo⟩
    have flip : drift w h= -drift w g := by
      rw [drift,drift,←sum_neg_distrib]
      apply sum_congr rfl
      intro t _
      dsimp only [h]
      ring
    simpa only [abs_of_neg (lt_of_not_ge pos),flip] using test h hb a


/-- A single law on nonzero defects divisible by q simultaneously controls
the signed drift on every test function and the load at every site. -/
theorem witness {A : Finset ℕ} {k N H m q : ℕ} (hq : 0<q) (hm : 2≤m) (hk : 3≤k)
    (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty) {K σ : ℝ} (kn : 0≤K) (sp : 0<σ)
    (bad : (r k (2*N+q*(H+2)):ℝ)+6*K/σ<(2-2/(m:ℝ))*A.card) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + H*|drift w g| + K*load w a < 4-2/(m:ℝ)+σ := by
  obtain ⟨w,wp,ws,tests⟩ := dual ne (fun t : RadixTriples q A=>2*|defect t.val|/q)
    K (4-2/(m:ℝ)+σ) (infeasible hq hm hk fit cap kn sp bad)
  refine ⟨w,wp,ws,?_⟩
  intro g gg a
  have eq : (∑t,w t*(2*|defect t.val|/q))=2*meanGap w := by
    rw [meanGap,mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  simpa only [eq] using tests g gg a

/-- Mass on the smallest nonzero multiple of the radix. -/
def exactMass {q : ℕ} {A : Finset ℕ} (w : RadixTriples q A→ℝ) :=
  ∑t, if |defect t.val|=q then w t else 0

private theorem gap {q : ℕ} (hq : 0<q) {A : Finset ℕ} (t : RadixTriples q A) :
    |defect t.val|=q ∨ 2≤|defect t.val|/q := by
  obtain ⟨j,e⟩ := t.property.symm.dvd
  push_cast at e
  have dr : defect t.val=(q:ℝ)*j := by
    unfold defect
    exact_mod_cast e
  have nz : j≠0 := by
    intro zero
    rw [zero,mul_zero] at e
    have := t.val.property
    omega
  have av := abs_mul (q:ℝ) (j:ℝ)
  rw [dr,av,abs_of_pos (by exact_mod_cast hq : (0:ℝ)<q)]
  by_cases unit : |j|=1
  · have ur : |(j:ℝ)|=1 := by exact_mod_cast unit
    exact Or.inl (by rw [ur,mul_one])
  · have big : (2:ℤ)≤|j| := by
      rw [abs_eq_max_neg] at unit ⊢
      omega
    have br : (2:ℝ)≤|(j:ℝ)| := by exact_mod_cast big
    right
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne' : (q:ℝ)≠0)]
    exact br

theorem exact_mass_bound {q : ℕ} (hq : 0<q) {A : Finset ℕ} {w : RadixTriples q A→ℝ}
    (wp : ∀t,0≤w t) (ws : ∑t,w t=1) : 2≤meanGap w+exactMass w := by
  classical
  unfold meanGap exactMass
  rw [←sum_add_distrib]
  calc
    _ = 2 * ∑t,w t := by rw [ws,mul_one]
    _ = ∑t,2*w t := mul_sum ..
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      split_ifs with eq
      · rw [eq,div_self (by exact_mod_cast hq.ne' : (q:ℝ)≠0),mul_one]
        linarith
      · have z := (gap hq t).resolve_left eq
        linarith only [mul_le_mul_of_nonneg_left z (wp t)]

/-- A fixed doubling loss forces a probability assigning at least ε/10
mass to defects of magnitude q, uniformly over near-maximizers. Its signed drift
and vertex load obey the same simultaneous test. -/
theorem near_max {A : Finset ℕ} {k N j q H : ℕ} (hq : 0<q) (room : q*(H+2)≤N/3^j) (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1)
    (small : 2≤ε*(2:ℝ)^j) (large : (1-ε/4)*(r k N:ℝ)≤A.card)
    (loss : (r k (2*N):ℝ)≤2*(1-ε)*r k N) :
    ∃w : RadixTriples q A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧ ε/10<exactMass w ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + H*|drift w g| +
          (ε^2*r k N/120)*load w a < 4-ε/5 := by
  let m := ⌈4/ε⌉₊
  have mr0 : 4/ε≤(m:ℝ) := Nat.le_ceil _
  have mr1 : (m:ℝ)<4/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have mr : 4≤(m:ℝ)*ε := (div_le_iff₀ ep).mp mr0
  have mp : 2≤m := by
    by_contra! sm
    have ml : (m:ℝ)≤1 := by exact_mod_cast (by omega : m≤1)
    nlinarith only [mr,mul_le_mul_of_nonneg_right ml ep.le,e1]
  have mpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have mbound : (m:ℝ)*ε≤5 := by
    have z := mul_lt_mul_of_pos_right mr1 ep
    rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul] at z
    linarith
  let K := (1/(m:ℝ))*ε*r k N/24
  have kn : 0≤K := by dsimp only [K]; positivity
  have sinv : 0<(1/(m:ℝ)) := by positivity
  have rp : 0<(r k N:ℝ) := by exact_mod_cast ne.card_pos.trans_le (le_r fit cap)
  have pack : (2:ℝ)^j*r k (q*(H+2))≤r k N := by
    exact_mod_cast (Nat.mul_le_mul_left (2^j) (r_mono k room)).trans (Erdos142Summatory.small_scale hk j)
  have top : (r k (2*N+q*(H+2)):ℝ)≤r k (2*N)+r k (q*(H+2)) := by exact_mod_cast r_add_le k (2*N) (q*(H+2)) (by omega)
  have fee : 6*K/(1/(m:ℝ)) = ε*(r k N)/4 := by dsimp only [K]; field_simp; ring
  have asize : (A.card:ℝ)≤r k N := by exact_mod_cast le_r fit cap
  have frac : 2/(m:ℝ)≤ε/2 := (div_le_iff₀ mpos).mpr (by linarith only [mr])
  have feeA := mul_le_mul frac asize (by positivity) (by positivity : 0≤ε/2)
  have bad : (r k (2*N+q*(H+2)):ℝ)+6*K/(1/(m:ℝ))<(2-2/(m:ℝ))*A.card := by
    rw [fee]
    nlinarith only [top,loss,large,mul_pos ep rp,feeA,
      mul_le_mul_of_nonneg_left pack ep.le,
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (r k (q*(H+2))) : (0:ℝ)≤r k (q*(H+2)))]
  obtain ⟨w,wp,ws,test⟩ := witness hq mp hk fit cap ne kn sinv bad
  have cutoff : ε/5≤1/(m:ℝ) := (le_div_iff₀ mpos).mpr (by linarith only [mbound])
  have charge : ε^2*r k N/120≤K := by
    dsimp only [K]
    nlinarith only [mul_le_mul_of_nonneg_right cutoff (mul_nonneg ep.le rp.le)]
  have loadpos (a : A) : 0≤load w a := by
    apply sum_nonneg
    intro t _
    apply mul_nonneg (wp t)
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have bound (g : A→ℝ) (gg : ∀x,g x∈Set.Icc 0 1) (a : A) := test g gg a
  refine ⟨w,wp,ws,?_,?_⟩
  · obtain ⟨a,ha⟩ := ne
    have z := bound 0 (fun _ => ⟨le_rfl,zero_le_one⟩) ⟨a,ha⟩
    simp only [div_eq_mul_inv] at cutoff z
    nlinarith only [exact_mass_bound hq wp ws,cutoff,z,mul_nonneg kn (loadpos ⟨a,ha⟩),
      mul_nonneg (Nat.cast_nonneg H : (0:ℝ)≤H) (abs_nonneg (drift w 0))]
  · intro g gg a
    have z := bound g gg a
    have c := mul_le_mul_of_nonneg_right charge (loadpos a)
    simp only [div_eq_mul_inv] at cutoff z
    nlinarith only [cutoff,z,c]

end Erdos142RadixDeformation
