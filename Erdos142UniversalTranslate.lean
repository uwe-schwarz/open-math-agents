import Erdos142TranslateWords
import Erdos142WeightedExtraction
import Erdos142HistogramGrowth

/-! Supersaturation on bounded lists of translates at every weak base
dilation. Multiplicity in the original source replaces a disjointness
assumption on its translates. -/
namespace Erdos142UniversalTranslate
open Finset Erdos142General Erdos142TranslateWords Erdos142DirectionSupport Erdos142SparseGreedy
open Erdos142General.Periodic
open scoped Classical

def integerSites (A : Finset ℕ) : Finset ℤ := A.image Nat.cast
def mult (A : Finset ℕ) (m t z : ℕ) := (choices (integerSites A) (t:ℤ) m z).card

theorem mass {m t N : ℕ} (A : Finset ℕ) (fit : ∀x∈A,∀i < m,x+i*t<N) :
    (∑z∈range N,mult A m t z)=m*A.card := by
  classical
  have coord (i : Fin m) :
      (range N).filter (fun z : ℕ=>(z:ℤ)-(i.val:ℤ)*t∈integerSites A)=
        A.image (fun x=>x+i.val*t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_image.mp (mem_filter.mp hz).2
      refine mem_image.mpr ⟨x,hx,?_⟩
      exact_mod_cast (show (x:ℤ)+i.val*(t:ℤ)=z by linarith)
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      refine mem_filter.mpr ⟨mem_range.mpr (fit x hx i.val i.isLt),mem_image.mpr ⟨x,hx,?_⟩⟩
      push_cast; ring
  unfold mult choices
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑_i : Fin m,A.card := sum_congr rfl (fun i _=>by
      have eqn := congrArg Finset.card (coord i)
      rw [card_image_of_injective _ (add_left_injective _)] at eqn
      simpa only [card_filter] using eqn)
    _ = _ := by simp

/-- A fiber of representations is itself a cap inside the first m
color indices. Any increasing progression of indices would reflect to
an ordinary increasing progression in the source. -/
theorem multiplicity {k m t : ℕ} (hk : 0<k) (ht : 0<t) (A : Finset ℕ) (cap : APFree k A) (z : ℕ) :
    mult A m t z≤r k m := by
  classical
  let I := choices (integerSites A) (t:ℤ) m z
  let S := I.image Fin.val
  have size : S.card=I.card := card_image_of_injective _ Fin.val_injective
  change I.card≤_
  rw [←size]
  apply le_r
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr i.isLt
  · intro a d terms
    by_contra! pos
    have hit (j : ℕ) (hj : j<k) : ∃x∈A,(x:ℤ)=(z:ℤ)-((a+j*d:ℕ):ℤ)*t := by
      obtain ⟨i,hi,eqn⟩ := mem_image.mp (terms j hj)
      obtain ⟨x,hx,hcast⟩ := mem_image.mp (mem_filter.mp hi).2
      exact ⟨x,hx,eqn ▸ hcast⟩
    obtain ⟨x,hx,eqn⟩ := hit (k-1) (by omega)
    have res := cap x (d*t) (by
      intro j hj
      obtain ⟨u,hu,e⟩ := hit (k-1-j) (by omega)
      have jle : j≤k-1 := by omega
      have eq : x+j*(d*t)=u := by
        push_cast at eqn e
        rw [Nat.cast_sub jle] at e
        exact_mod_cast (show (x:ℤ)+j*(d*t:ℤ)=u by linarith only [eqn,e])
      exact eq ▸ hu)
    exact (Nat.mul_pos (by omega : 0<d) ht).ne' res

private def pair (e : ℕ×ℕ) : ℤ×ℤ := (e.1,(e.1+e.2:ℕ))

private theorem pair_inj : Function.Injective pair := by
  intro p q h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [pair,Nat.cast_inj] at x y
  exact Prod.ext x (by omega)

theorem weighted_words (s m t N : ℕ) (A : Finset ℕ) :
    (∑e∈progressions (s+2) N (range N),∏v∈terms (s+2) e.1 e.2,mult A m t v)≤
      ∑w : Word s m,(lines (s+2) (stack (integerSites A) (t:ℤ) (colors w))).card := by
  classical
  let H := progressions (s+2) N (range N)
  let F (p : ℤ×ℤ) := ∏j : Fin (s+2),(choices (integerSites A) (t:ℤ) m (site p j.val)).card
  have term (e : ℕ×ℕ) (he : e∈H) : (∏v∈terms (s+2) e.1 e.2,mult A m t v)=F (pair e) := by
    have pos := (mem_filter.mp he).2.1
    have inject : Function.Injective (fun j : ℕ=>e.1+j*e.2) := by
      intro i j eqn
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eqn)
    unfold terms F
    rw [prod_image (fun _ _ _ _ h=>inject h),←Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro j _
    have eqn : site (pair e) j.val=((e.1+j.val*e.2:ℕ):ℤ) := by
      dsimp only [site,pair]; push_cast; ring
    rw [eqn]
    rfl
  apply le_trans _ (weighted_count s m (integerSites A) (t:ℤ) (H.image pair))
  rw [sum_image (fun _ _ _ _ h=>pair_inj h)]
  exact (sum_congr rfl term).le

/-- The finite inequality behind the absence of exceptional base shifts.
Here b=r_k(m) may be replaced by any uniform upper bound on multiplicity. -/
theorem estimate {s m t N b D T : ℕ} (bp : 0<b) (dp : 0<D) (A : Finset ℕ)
    (fit : ∀x∈A,∀i < m,x+i*t<N) (bound : ∀z,mult A m t z≤b)
    (few : ∀w : Word s m,(lines (s+2) (stack (integerSites A) (t:ℤ) (colors w))).card≤T)
    (cost : 2*m^(s+2)*T≤D*(m*A.card)*b^(s+1)) :
    7*(m*A.card)*r (s+2) D≤256*D*r (s+2) N*b := by
  classical
  let k := s+2
  let p (v : ℕ) := (mult A m t v:ℝ)/b
  let H := progressions k N (range N)
  have bpos : (0:ℝ)<b := by exact_mod_cast bp
  have massEq : (∑v∈range N,p v)=(m*A.card:ℕ)/ (b:ℝ) := by
    simp only [p,←sum_div,←Nat.cast_sum,mass A fit]
  have cap := (weighted_words s m t N A).trans (sum_le_sum (s:=univ) (fun w _=>few w))
  have nbound : (∑e∈H,∏v∈terms k e.1 e.2,mult A m t v) ≤ m^k*T := by
    simpa [Word,Fintype.card_fun,k,H] using cap
  have cc (e : ℕ×ℕ) (he : e∈H) : (terms k e.1 e.2).card=k := by
    have pos := (mem_filter.mp he).2.1
    unfold terms
    rw [card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel h)),card_range]
  have normed : (∑e∈H,∏v∈terms k e.1 e.2,p v)=
      ((∑e∈H,∏v∈terms k e.1 e.2,mult A m t v:ℕ):ℝ)/(b:ℝ)^k := by
    rw [Nat.cast_sum,sum_div]
    apply sum_congr rfl
    intro e he
    simp only [p,prod_div_distrib,prod_const,cc e he,Nat.cast_prod]
  have price : 2*(∑e∈H,∏v∈terms k e.1 e.2,p v)≤(D:ℝ)*(∑v∈range N,p v) := by
    rw [normed,massEq]
    have nat : 2*(∑e∈H,∏v∈terms k e.1 e.2,mult A m t v)≤D*(m*A.card)*b^(s+1) :=
      (Nat.mul_le_mul_left 2 nbound).trans (by simpa [k,mul_assoc] using cost)
    have realCost : 2*((∑e∈H,∏v∈terms k e.1 e.2,mult A m t v:ℕ):ℝ)≤
        (D:ℝ)*(m*A.card)*(b:ℝ)^(s+1) := by exact_mod_cast nat
    rw [mul_div_assoc',mul_div_assoc',div_le_div_iff₀ (pow_pos bpos _) bpos]
    change _≤_* (b:ℝ)^(s+1+1)
    rw [pow_succ]
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right realCost bpos.le]
  have main := Erdos142WeightedExtraction.weighted (k:=k) (N:=N) (by dsimp [k];omega) dp p
    (fun v=>⟨div_nonneg (Nat.cast_nonneg _) bpos.le,(div_le_one bpos).mpr (by exact_mod_cast bound v)⟩) price
  rw [massEq] at main
  have out : 7*((m*A.card:ℕ):ℝ)*r k D≤256*(D:ℝ)*r k N*b := by
    calc
      _ = 7*(((m*A.card:ℕ):ℝ)/b)*r k D*b := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right main bpos.le
  exact_mod_cast out

/-- The rich color word is fixed before the source erasure is chosen.
No assumption on correlations of the translates is needed. -/
theorem robust {s m t N D C h : ℕ} (mp : 0 < m) (ht : 0<t) (dp : 0<D)
    (A : Finset ℕ) (cap : APFree (s+2) A) (fit : ∀x∈A,∀i < m,x+i*t<N)
    (eraseBudget : 4*m^(s+2)*h≤A.card)
    (cost : 4*m^(s+2)*((2*C+s+2)*A.card)≤D*(m*A.card)*(r (s+2) m)^(s+1))
    (large : 512*D*r (s+2) N*r (s+2) m < 7*(m*A.card)*r (s+2) D) :
    ∃w : Word s m, ∀F : Finset ℕ,F.card≤h →
      C*A.card<(positive (s+2) (stack (integerSites (A\F)) (t:ℤ) (colors w))).card := by
  classical
  by_contra! all
  choose F small few using all
  let cut := univ.biUnion F
  let A' := A\cut
  let k := s+2
  let b := r k m
  have kn : 0<k := by dsimp [k]; omega
  have bp : 0<b := r_pos (by dsimp [k];omega) mp
  have sub : A'⊆A := sdiff_subset
  have sz : cut.card ≤ m^(s+2)*h := by
    apply card_biUnion_le.trans
    simpa [Fintype.card_fun,Word] using sum_le_sum (s:=(univ:Finset (Word s m))) (fun w _=>small w)
  have lo : A.card≤2*A'.card := by
    have er := card_le_card_sdiff_add_card (s:=A) (t:=cut)
    change A.card≤A'.card+cut.card at er
    nlinarith only [sz,er,eraseBudget]
  have cap' : APFree k A' := fun a d hits=>cap a d (fun j hj=>sub (hits j hj))
  have cnt (w : Word s m) : (lines k (stack (integerSites A') (t:ℤ) (colors w))).card≤
      (2*C+s+2)*A.card := by
    have sub' : A'⊆A\F w := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun bad=>(mem_sdiff.mp hx).2
        (mem_biUnion.mpr ⟨w,mem_univ _,bad⟩)⟩
    let S := stack (integerSites A') (t:ℤ) (colors w)
    have inc := stack_mono (show integerSites A'⊆integerSites (A\F w) from image_subset_image sub')
      (t:ℤ) (colors w)
    have pr := (card_le_card (positive_mono inc k)).trans (few w)
    have size : S.card≤(s+1)*A.card := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑_z∈colors w,A.card := sum_le_sum (fun _ _=>
          card_image_le.trans ((card_image_le (s:=A') (f:=(Nat.cast : ℕ→ℤ))).trans (card_le_card sub)))
        _ ≤ _ := by simpa using Nat.mul_le_mul_right A.card (colors_card w)
    have sg := signed_count s S
    change (positive (s+2) S).card≤C*A.card at pr
    change (lines (s+2) S).card≤_
    nlinarith only [sg,pr,size]
  have price : 2*m^k*((2*C+s+2)*A.card)≤D*(m*A'.card)*b^(s+1) := by
    have h₁ := Nat.mul_le_mul_right (D*m*b^(s+1)) lo
    change 4*m^k*((2*C+s+2)*A.card)≤D*(m*A.card)*b^(s+1) at cost
    nlinarith only [cost,h₁]
  have main := estimate bp dp A' (fun x hx i hi=>fit x (sub hx) i hi)
    (multiplicity kn ht A' cap') cnt price
  have h₁ := Nat.mul_le_mul_right (7*m*r k D) lo
  change 512*D*r k N*b<7*(m*A.card)*r k D at large
  change 7*(m*A'.card)*r k D≤256*D*r k N*b at main
  nlinarith only [main,h₁,large]

private theorem square_lower {s : ℕ} (hs : 0<s) (d : ℕ) :
    2^(d^2)≤2^(8*d)*r (s+2) (2^(d^2)) := by
  apply (Erdos142HistogramModel.digit_square d).trans
  apply Nat.mul_le_mul_left
  obtain ⟨S,fit,cap,sz⟩ := r_spec (by decide : 0<3) (2^(d^2))
  rw [←sz]
  exact le_r fit (fun a b hit =>cap a b (fun j hj=>hit j (by omega)))

private theorem choose_ratio {k : ℕ} (hk : 3≤k) (Q : ℕ) (qp : 0<Q) :
    ∃m, 0 < m ∧ Q*r k m < m ∧ m ≤ (Q+1)*r k m := by
  classical
  have qreal : (0:ℝ)<Q := by exact_mod_cast qp
  have ex : ∃m : ℕ, Q*r k m < m := by
    let M := ack (4*k+1) (k+⌈1/(1/(Q:ℝ))⌉₊)
    have less := density_lt_of_ack (N:=M) hk (one_div_pos.mpr qreal) le_rfl
    have h : (Q:ℝ)*r k M<M := by
      calc
        _ < Q*((1/(Q:ℝ))*M) := mul_lt_mul_of_pos_left less qreal
        _ = _ := by field_simp
    exact ⟨M,by exact_mod_cast h⟩
  let m := Nat.find ex
  have crossed : Q*r k m < m := Nat.find_spec ex
  have pos : 0 < m := by omega
  have prev := Nat.find_min ex (show m-1 < m by omega)
  have mono := r_mono k (show m-1 ≤ m by omega)
  have low := Nat.mul_le_mul_left Q mono
  have rp := r_pos (by omega : 2≤k) pos
  refine ⟨m,pos,crossed,?_⟩
  rw [Nat.add_one_mul]
  omega

/-- Every fixed-k near-maximum cap has a robust, arbitrarily high
linear progression count on a bounded menu of at most k−1 of its
translates. The integer m depends only on k, the near-maximum factor u,
and the requested count C. It works for every interval and every base
step t with m*t≤n. -/
theorem every_base (s u C : ℕ) (hs : 0<s) (hu : 0<u) :
    ∃m : ℕ, 0 < m ∧ ∀(n t : ℕ) (A : Finset ℕ), 0<t → m*t≤n →
      A⊆range n → APFree (s+2) A → r (s+2) n≤u*A.card →
      ∃w : Word s m, ∀F : Finset ℕ,4*m^(s+2)*F.card≤A.card →
        C*A.card<(positive (s+2) (stack (integerSites (A\F)) (t:ℤ) (colors w))).card := by
  classical
  let k := s+2
  let d := 4*(2*C+s+2)+1024*u+10*k+2
  let D := 2^(d^2)
  let Q := 1024*u*2^(8*d)
  have qp : 0<Q := by dsimp [Q]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have k3 : 3≤k := by dsimp [k];omega
  obtain ⟨m,mp,crossed,under⟩ := choose_ratio k3 Q qp
  have qh : Q+1≤2^(9*d) := by
    have scale : 1024*u+1≤2^d := (show 1024*u+1≤d by dsimp [d];omega).trans (Nat.lt_two_pow_self (n:=d)).le
    have one : 1≤2^(8*d) := Nat.succ_le_of_lt (pow_pos (by decide : 0<2) _)
    calc
      _ ≤ (1024*u+1)*2^(8*d) := by dsimp [Q]; nlinarith only [one]
      _ ≤ 2^d*2^(8*d) := Nat.mul_le_mul_right _ scale
      _ = 2^(d+8*d) := (pow_add _ _ _).symm
      _ = _ := congrArg (fun e : ℕ=>(2:ℕ)^e) (by omega)
  have budget : 4*(2*C+s+2)*(Q+1)^(s+1)≤D := by
    have scale : 4*(2*C+s+2)≤2^d := (show 4*(2*C+s+2)≤d by dsimp [d];omega).trans
      (Nat.lt_two_pow_self (n:=d)).le
    calc
      _ ≤ 2^d*(2^(9*d))^(s+1) := Nat.mul_le_mul scale (Nat.pow_le_pow_left qh _)
      _ = 2^(d*(1+9*(s+1))) := by rw [←pow_mul,←pow_add]; congr 1; ring
      _ ≤ D := by
        apply Nat.pow_le_pow_right (by decide)
        rw [pow_two]
        apply Nat.mul_le_mul_left
        dsimp only [d,k]; omega
  have lower : D≤2^(8*d)*r k D := square_lower hs d
  refine ⟨m,mp,?_⟩
  intro n t A tp bound fit cap frac
  change r k n≤u*A.card at frac
  have np : 0<n := (Nat.mul_pos mp tp).trans_le bound
  have rp := r_pos (by omega : 2≤k) np
  have ap : 0<A.card := by
    by_contra! zero
    have az : A.card=0 := by omega
    rw [az,mul_zero] at frac
    omega
  let b := r k m
  have pp : 0 < 4*m^k := by positivity
  let h := A.card/(4*m^k)
  have era : 4*m^k*h≤A.card := Nat.mul_div_le _ _
  have B (x) (hx : x∈A) (i : ℕ) (hi : i < m) : x+i*t<2*n := by
    have := Nat.mul_le_mul_right t hi.le
    have := mem_range.mp (fit hx)
    omega
  have co : 4*m^k*((2*C+s+2)*A.card)≤D*(m*A.card)*b^(s+1) := by
    have ab : m^(s+1)≤(Q+1)^(s+1)*b^(s+1) := by
      simpa [mul_pow,b] using Nat.pow_le_pow_left under (s+1)
    calc
      _ = m*A.card*(4*(2*C+s+2)*m^(s+1)) := by dsimp [k]; rw [pow_succ]; ring
      _ ≤ m*A.card*(4*(2*C+s+2)*((Q+1)^(s+1)*b^(s+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ab)
      _ ≤ _ := by
        rw [←mul_assoc (4*(2*C+s+2))]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          Nat.mul_le_mul_left (m*A.card) (Nat.mul_le_mul_right (b^(s+1)) budget)
  have upper : r k (2*n)≤2*(u*A.card) := by
    rw [two_mul n]
    exact (r_add_le k n n (by omega)).trans (by omega)
  have lg : 512*D*r k (2*n)*b<7*(m*A.card)*r k D := by
    have coin := Nat.mul_le_mul lower upper
    have strict := Nat.mul_lt_mul_of_pos_right crossed (Nat.mul_pos ap (r_pos (by omega : 2≤k) dp))
    change Q*b*(A.card*r k D) < m*(A.card*r k D) at strict
    dsimp only [Q] at strict
    calc
      _ ≤ (1024*u*2^(8*d))*b*(A.card*r k D) := by
        nlinarith only [Nat.mul_le_mul_right (512*b) coin]
      _ < m*(A.card*r k D) := strict
      _ ≤ 7*(m*A.card)*r k D := by nlinarith only [Nat.zero_le (m*(A.card*r k D))]
  obtain ⟨w,rich⟩ := robust mp tp dp A cap B era co lg
  refine ⟨w,fun F fsmall=>rich F ?_⟩
  exact (Nat.le_div_iff_mul_le pp).mpr (by simpa [k,mul_comm] using fsmall)

/-- Positive signed-site lines in an integer image are ordinary
positive-step progressions in the original interval. -/
theorem ordinary {k N : ℕ} (B : Finset ℕ) (fit : B⊆range N) :
    (positive k (integerSites B)).card≤(progressions k N B).card := by
  classical
  let U := positive k (integerSites B)
  let code (p : ℤ×ℤ) := (p.1.toNat,(p.2-p.1).toNat)
  have info {p : ℤ×ℤ} (hp : p∈U) : 0≤p.1 ∧ 0≤p.2-p.1 := by
    obtain ⟨h,up⟩ := mem_filter.mp hp
    obtain ⟨x,_,e⟩ := mem_image.mp (mem_product.mp (mem_filter.mp h).1).1
    exact ⟨e ▸ Int.natCast_nonneg _,by omega⟩
  have inj : Set.InjOn code (↑U : Set (ℤ×ℤ)) := by
    intro p hp q hq eqn
    have hb := info hp
    have hc := info hq
    have x := congrArg Prod.fst eqn
    have y := congrArg Prod.snd eqn
    dsimp [code] at x y
    exact Prod.ext (by omega) (by omega)
  rw [←show (U.image code).card=U.card from card_image_of_injOn inj]
  apply card_le_card
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,up⟩ := mem_filter.mp hp
  obtain ⟨pair,rows⟩ := mem_filter.mp hl
  obtain ⟨x,hx,xp⟩ := mem_image.mp (mem_product.mp pair).1
  obtain ⟨y,hy,yp⟩ := mem_image.mp (mem_product.mp pair).2
  have xn := mem_range.mp (fit hx)
  have yn := mem_range.mp (fit hy)
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp [code];omega),mem_range.mpr (by dsimp [code];omega)⟩,
    by dsimp [code];omega,?_⟩
  intro j hj
  obtain ⟨z,hz,eqn⟩ := mem_image.mp (rows j hj)
  change (z:ℤ)=p.1+j*(p.2-p.1) at eqn
  have same : (code p).1+j*(code p).2=z := by
    dsimp only [code]
    exact_mod_cast (show (p.1.toNat:ℤ)+(j:ℤ)*(p.2-p.1).toNat=z by
      rw [Int.toNat_of_nonneg (info hp).1,Int.toNat_of_nonneg (info hp).2,eqn])
  exact same ▸ hz

def twins (A : Finset ℕ) (g : ℕ) := A∪A.image (fun x=>x+g)

private theorem two (m : ℕ) (w : Word 1 m) :
    colors w={0,residue w ⟨2,by decide⟩} := by
  classical
  have h0 : residue w (first 1)=0 := by simp [residue,first]
  have h1 : residue w (second 1)=0 := by simp [residue,second]
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    fin_cases j
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inl h1)
    · simp
  · intro hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_image.mpr ⟨first 1,mem_univ _,h0⟩
    · exact mem_image.mpr ⟨⟨2,by decide⟩,mem_univ _,(mem_singleton.mp hz).symm⟩

private theorem signed_twins (X : Finset ℕ) (z : ℤ) (t : ℕ) :
    ∃v : ℤ, ∀x∈stack (integerSites X) (t:ℤ) {0,z},
      x+v∈integerSites (twins X (z.natAbs*t)) := by
  classical
  refine ⟨max 0 (-z)*(t:ℤ),?_⟩
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  have in0 : a∈twins X (z.natAbs*t) := mem_union_left _ ha
  have in1 : a+z.natAbs*t∈twins X (z.natAbs*t) := mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)
  have alt : i=0 ∨ i=z := by simpa using hi
  rcases le_total z 0 with neg|pos
  · rw [max_eq_right (by omega)]
    rcases alt with rfl|rfl
    · exact mem_image.mpr ⟨_,in1,by push_cast; rw [abs_of_nonpos neg]; ring⟩
    · exact mem_image.mpr ⟨_,in0,by ring⟩
  · rw [max_eq_left (by omega)]
    rcases alt with rfl|rfl
    · exact mem_image.mpr ⟨_,in0,by ring⟩
    · exact mem_image.mpr ⟨_,in1,by push_cast; rw [abs_of_nonneg pos]; ring⟩

private theorem moved {S T : Finset ℤ} (k : ℕ) (v : ℤ) (shift : ∀x∈S,x+v∈T) :
    (positive k S).card≤(positive k T).card := by
  classical
  let f (p : ℤ×ℤ) := (p.1+v,p.2+v)
  have inj : Function.Injective f := by
    intro p q h
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel x) (add_right_cancel y)
  rw [←card_image_of_injective (positive k S) inj]
  apply card_le_card
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hp,up⟩ := mem_filter.mp hp
  obtain ⟨pair,rows⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨shift _ (mem_product.mp pair).1,
    shift _ (mem_product.mp pair).2⟩,?_⟩,(by dsimp [f]; omega)⟩
  intro j hj
  convert shift _ (rows j hj) using 1
  dsimp [site,f]; ring

/-- Three-term form using the usual natural interval progression count
and just two translates of the surviving source. -/
theorem every_base_three (u C : ℕ) (hu : 0<u) :
    ∃m : ℕ, 0 < m ∧ ∀(n t : ℕ) (A : Finset ℕ), 0<t → m*t≤n →
      A⊆range n → APFree 3 A → r 3 n≤u*A.card →
      ∃h : ℕ, 0<h ∧ h≤2*(m-1) ∧ ∀F : Finset ℕ,4*m^3*F.card≤A.card →
        C*A.card<(progressions 3 (n+h*t) (twins (A\F) (h*t))).card := by
  classical
  obtain ⟨m,mp,main⟩ := every_base 1 u C (by decide) hu
  refine ⟨m,mp,?_⟩
  intro n t A tp step fit cap near
  obtain ⟨w,rich⟩ := main n t A tp step fit cap near
  let z := residue w ⟨2,by decide⟩
  have lo : -(2*((m:ℤ)-1))≤z ∧ z≤2*((m:ℤ)-1) := by
    have a := (w (first 1)).isLt
    have b := (w (second 1)).isLt
    have c := (w ⟨2,by decide⟩).isLt
    dsimp [z,residue]
    omega
  have bound : z.natAbs≤2*(m-1) := by omega
  have actual (F : Finset ℕ) (small : 4*m^3*F.card≤A.card) :
      C*A.card<(progressions 3 (n+z.natAbs*t) (twins (A\F) (z.natAbs*t))).card := by
    obtain ⟨v,shift⟩ := signed_twins (A\F) z t
    have h := rich F small
    rw [two] at h
    apply h.trans_le ((moved 3 v shift).trans _)
    apply ordinary
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have := mem_range.mp (fit (mem_sdiff.mp hx).1)
      exact mem_range.mpr (by omega)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have := mem_range.mp (fit (mem_sdiff.mp ha).1)
      exact mem_range.mpr (by omega)
  refine ⟨z.natAbs,?_,bound,actual⟩
  by_contra! h
  have zero : z.natAbs=0 := by omega
  have bad := actual ∅ (by simp)
  simp [zero,twins] at bad
  have no : progressions 3 n A=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hd := (mem_filter.mp he).2.1
    have eq := cap e.1 e.2 (fun j hj=>(mem_filter.mp he).2.2 _ (mem_range.mpr hj))
    omega
  rw [no] at bad
  simp at bad

/-- A positive fraction of the shifts are robustly rich on every
initial arithmetic progression of admissible shift sizes. The fraction
and the source erasure allowance depend only on u and C. -/
theorem many_base_three (u C : ℕ) (hu : 0<u) :
    ∃m : ℕ, 0 < m ∧ ∀(n t L : ℕ) (A : Finset ℕ), 0<t → 2*m*L*t≤n →
      A⊆range n → APFree 3 A → r 3 n≤u*A.card →
      ∃G⊆Icc 1 (2*m*L), L≤2*m*G.card ∧ ∀q∈G,∀F : Finset ℕ,4*m^3*F.card≤A.card →
        C*A.card<(progressions 3 (n+q*t) (twins (A\F) (q*t))).card := by
  classical
  obtain ⟨m,mp,main⟩ := every_base_three u C hu
  refine ⟨m,mp,?_⟩
  intro n t L A tp room fit cap near
  have per (i : Fin L) := main n ((i.val+1)*t) A (Nat.mul_pos (by omega) tp) (by
    calc
      _ = (i.val+1)*(m*t) := by ring
      _ ≤ L*(m*t) := Nat.mul_le_mul_right _ i.isLt
      _ ≤ 2*m*L*t := by nlinarith only [Nat.zero_le (m*L*t)]
      _ ≤ n := room) fit cap near
  choose h hpos hcap rich using per
  let f (i : Fin L) := (i.val+1)*h i
  let G := univ.image f
  have inrange (i) : f i∈Icc 1 (2*m*L) := by
    refine mem_Icc.mpr ⟨Nat.mul_pos (by omega) (hpos i),?_⟩
    have bound : h i≤2*m := (hcap i).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    exact (Nat.mul_le_mul i.isLt bound).trans_eq (mul_comm ..)
  let g (i : Fin L) := (f i,h i)
  have inject : Function.Injective g := by
    intro i j eqn
    have one := congrArg Prod.fst eqn
    have two := congrArg Prod.snd eqn
    change h i=h j at two
    change (i.val+1)*h i=(j.val+1)*h j at one
    rw [two] at one
    have eq := Nat.eq_of_mul_eq_mul_right (hpos j) one
    exact Fin.ext (by omega)
  have incl : univ.image g⊆G ×ˢ Icc 1 (2*m) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,
      mem_Icc.mpr ⟨hpos i,(hcap i).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))⟩⟩
  have size := card_le_card incl
  rw [card_image_of_injective _ inject,card_product,card_univ,Fintype.card_fin,Nat.card_Icc] at size
  refine ⟨G,?_,by simpa [mul_comm] using size,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact inrange i
  · intro q hq F small
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    simpa only [f,mul_assoc,mul_left_comm,mul_comm] using rich i F small

end Erdos142UniversalTranslate
