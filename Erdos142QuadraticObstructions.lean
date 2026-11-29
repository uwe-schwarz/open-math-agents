import Erdos142PolynomialAtoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Cyclic digit caps on quadratic graphs in low dimension. -/

noncomputable section
namespace Erdos142QuadraticObstructions
open Finset MvPolynomial Erdos142General Erdos142DigitLines Erdos142PolynomialFlats

/-- Equality of endpoints is forced by an arithmetic midpoint modulo N. -/
def CyclicCap {α : Type*} (N : ℕ) (f : α → ℕ) : Prop :=
  ∀ x y z, (N:ℤ) ∣ (f x:ℤ)+f z-2*f y → x=y ∧ z=y

private theorem split {p q a b : ℤ} (h : p*q ∣ a+p*b) : ∃ c, a=p*c ∧ q∣c+b := by
  obtain ⟨w,hw⟩ := h
  refine ⟨q*w-b,?_,w,by ring⟩
  linear_combination hw

/-- Concatenating independent cap blocks preserves cyclic progression-freeness. -/
theorem pair {α β : Type*} {p q : ℕ} {f : α → ℕ} {g : β → ℕ} (hp : 0<p)
    (hf : CyclicCap p f) (hg : CyclicCap q g) :
    CyclicCap (p*q) (fun x : α × β => f x.1+p*g x.2) := by
  intro x y z h
  let a := (f x.1:ℤ)+f z.1-2*f y.1
  let b := (g x.2:ℤ)+g z.2-2*g y.2
  have hd : (p:ℤ)*q ∣ a+p*b := by
    push_cast at h
    convert h using 1
    dsimp [a,b]
    ring
  obtain ⟨c,hc,hb⟩ := split hd
  obtain ⟨ex,ez⟩ := hf x.1 y.1 z.1 ⟨c,hc⟩
  have ca : c=0 := by
    have h0 : a=0 := by dsimp [a]; rw [ex,ez]; ring
    exact (mul_eq_zero.mp (hc.symm.trans h0)).resolve_left (by exact_mod_cast hp.ne')
  obtain ⟨dx,dz⟩ := hg x.2 y.2 z.2 (by simpa only [ca,zero_add] using hb)
  exact ⟨Prod.ext ex dx,Prod.ext ez dz⟩

def word {α : Type*} (p : ℕ) (f : α → ℕ) {r : ℕ} (x : Fin r → α) : ℕ :=
  ∑ i, f (x i) * p^i.val

private theorem word_succ {α : Type*} (p : ℕ) (f : α → ℕ) {r : ℕ} (x : Fin (r+1) → α) :
    word p f x=f (x 0)+p*word p f (fun i => x i.succ) := by
  unfold word
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem words {α : Type*} {p : ℕ} {f : α → ℕ} (hp : 0<p) (hf : CyclicCap p f) (r : ℕ) :
    CyclicCap (p^r) (word p f (r:=r)) := by
  induction r with
  | zero => exact fun x y z _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ r ih =>
    intro x y z h
    let view (a : Fin (r+1) → α) := (a 0, fun i : Fin r => a i.succ)
    have inj : Function.Injective view := by
      intro a b eq
      funext i
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst eq
      | succ j => exact congrFun (congrArg Prod.snd eq) j
    have cap := pair hp hf ih (view x) (view y) (view z)
    obtain ⟨a,b⟩ := cap (by simpa only [view,←word_succ,pow_succ'] using h)
    exact ⟨inj a,inj b⟩

private def delta {q : ℕ} (x y z : ZMod q) : ℤ := (x.val:ℤ)+z.val-2*y.val

private theorem cast_delta {q : ℕ} [NeZero q] (x y z : ZMod q) :
    (delta x y z : ZMod q) = x+z-2*y := by simp [delta]

private theorem odd_two {q : ℕ} [Fact q.Prime] (odd : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  have h := (Fact.out : q.Prime).two_le
  have np : ¬ q ∣ 2 := fun hq => (by omega : 2<q).not_ge (Nat.le_of_dvd (by decide) hq)
  simpa only [←ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using np

variable {q : ℕ} [Fact q.Prime]

def parabola (x : ZMod q) : ℕ := x.val+q*(x^2).val

/-- When q is five modulo eight, the entire parabola digit graph is a cyclic cap. -/
theorem parabola_cap (mod8 : q%8=5) : CyclicCap (q^2) (@parabola q _) := by
  intro x y z h
  have hp := (Fact.out : q.Prime).pos
  have oq : q≠2 := by omega
  have hd : (q:ℤ)*q ∣ delta x y z+q*delta (x^2) (y^2) (z^2) := by
    simp only [parabola, Nat.cast_add, Nat.cast_mul, pow_two] at h
    convert h using 1
    simp only [delta,pow_two]
    ring
  obtain ⟨c,hlo,hhi⟩ := split hd
  have l : x+z-2*y=0 := by
    rw [←cast_delta]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c,hlo⟩
  have u : (c:ZMod q)+(x^2+z^2-2*y^2)=0 := by
    rw [←cast_delta, ←Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hhi
  have zexpr : z=2*y-x := by linear_combination l
  rw [zexpr] at u
  have curv : 2*(x-y)^2 = -(c:ZMod q) := by linear_combination u
  have zlow : -(2*(q:ℤ)) < delta x y z ∧ delta x y z < 2*q := by
    have hx := x.val_lt; have hy := y.val_lt; have hz := z.val_lt
    dsimp [delta]; omega
  have bnd : -1≤c ∧ c≤1 := by
    constructor
    · by_contra! neg
      have e := mul_le_mul_of_nonneg_left (by omega : c≤ -2) (Int.natCast_nonneg q)
      nlinarith only [e,hlo,zlow.1]
    · by_contra! pos
      have e := mul_le_mul_of_nonneg_left (by omega : 2≤c) (Int.natCast_nonneg q)
      nlinarith only [e,hlo,zlow.2]
  have cz : c=0 := by
    by_contra ne
    rcases (by omega : c= -1 ∨ c=1) with ce | ce
    · have hs : IsSquare (2:ZMod q) := by
        refine ⟨2*(x-y),?_⟩
        rw [ce] at curv
        push_cast at curv
        linear_combination -2*curv
      have := (ZMod.exists_sq_eq_two_iff oq).mp hs
      omega
    · have hs : IsSquare (-2:ZMod q) := by
        refine ⟨2*(x-y),?_⟩
        rw [ce] at curv
        push_cast at curv
        linear_combination -2*curv
      have := (ZMod.exists_sq_eq_neg_two_iff oq).mp hs
      omega
  have vanish : (x-y)^2=0 := by
    rw [cz,Int.cast_zero,neg_zero] at curv
    exact (mul_eq_zero.mp curv).resolve_left (odd_two oq)
  have eq : x=y := sub_eq_zero.mp (eq_zero_of_pow_eq_zero vanish)
  exact ⟨eq,by rw [zexpr,eq]; ring⟩

private abbrev Half (q : ℕ) := Fin ((q+1)/2)

private def embed (j : Half q) : ZMod q := (j.val : ZMod q)

private theorem embed_val (j : Half q) : (embed j).val=j.val := by
  have hp := (Fact.out : q.Prime).pos
  exact ZMod.val_natCast_of_lt (by have := j.isLt; omega)

private theorem embed_injective : Function.Injective (@embed q _) := by
  intro j k h
  apply Fin.ext
  simpa only [embed_val] using congrArg ZMod.val h

private theorem carry_zero (x y z : Half q) {c : ℤ} (h : delta (embed x) (embed y) (embed z)=q*c) : c=0 := by
  have small : -(q:ℤ) < delta (embed x) (embed y) (embed z) ∧ delta (embed x) (embed y) (embed z) < q := by
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    simp only [delta,embed_val]
    omega
  by_contra ne
  rcases (by omega : c≤ -1 ∨ 1≤c) with neg | pos
  · have e := mul_le_mul_of_nonneg_left neg (Int.natCast_nonneg q)
    nlinarith only [e,h,small.1]
  · have e := mul_le_mul_of_nonneg_left pos (Int.natCast_nonneg q)
    nlinarith only [e,h,small.2]

private def form (ν x y : ZMod q) := x^2-ν*y^2

private def restrictedBlock (ν : ZMod q) (x : Half q × Half q) : ℕ :=
  x.1.val+q*(x.2.val+q*(form ν (embed x.1) (embed x.2)).val)

/-- Restrict both input digits of an anisotropic paraboloid to their lower halves. -/
private theorem surface_cap (ν : ZMod q) (non : ¬ IsSquare ν) (odd : q≠2) : CyclicCap (q^3) (restrictedBlock ν) := by
  intro x y z h
  let X := embed x.1; let Y := embed y.1; let Z := embed z.1
  let U := embed x.2; let V := embed y.2; let W := embed z.2
  let a := form ν X U; let b := form ν Y V; let c := form ν Z W
  have hd : (q:ℤ)*(q*q) ∣ delta X Y Z + q*(delta U V W + q*delta a b c) := by
    simp only [restrictedBlock,Nat.cast_pow,Nat.cast_add,Nat.cast_mul] at h
    convert h using 1 <;> (try simp only [a,b,c,X,Y,Z,U,V,W,delta,embed_val]) <;> ring
  obtain ⟨lo,hl,mid⟩ := split hd
  have zl : lo=0 := carry_zero x.1 y.1 z.1 hl
  rw [zl,zero_add] at mid
  obtain ⟨hi,hh,last⟩ := split mid
  have zh : hi=0 := carry_zero x.2 y.2 z.2 hh
  rw [zh,zero_add] at last
  have l : X+Z-2*Y=0 := by
    rw [←cast_delta]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨lo,hl⟩
  have m : U+W-2*V=0 := by
    rw [←cast_delta]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨hi,hh⟩
  have u : a+c-2*b=0 := by rw [←cast_delta]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr last
  have de : Z=2*Y-X := by linear_combination l
  have dw : W=2*V-U := by linear_combination m
  dsimp only [a,b,c,form] at u
  rw [de,dw] at u
  have d : 2*((X-Y)^2-ν*(U-V)^2)=0 := by linear_combination u
  have f := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (odd_two odd))
  have dv : U-V=0 := by
    by_contra ne
    apply non
    refine ⟨(X-Y)/(U-V),?_⟩
    field_simp
    linear_combination -f
  have dx : X-Y=0 := by
    rw [dv,zero_pow (by decide : 2≠0),mul_zero] at f
    exact eq_zero_of_pow_eq_zero f
  have xy := sub_eq_zero.mp dx
  have uv := sub_eq_zero.mp dv
  refine ⟨Prod.ext (embed_injective xy) (embed_injective uv),Prod.ext (embed_injective ?_) (embed_injective ?_)⟩
  · change Z=Y
    rw [de,xy]; ring
  · change W=V
    rw [dw,uv]; ring

/-- Joining width-w base-q blocks gives the base-q digit map in dimension r*w. -/
private def flatten {α : Type*} {w r : ℕ} (e : α → Fin w → ZMod q) (x : Fin r → α) :
    Fin (r*w) → ZMod q := fun i => e (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

omit [Fact q.Prime] in
private theorem digit_flatten {α : Type*} {w r : ℕ} (e : α → Fin w → ZMod q) (x : Fin r → α) :
    digit (flatten e x) = word (q^w) (fun a => digit (e a)) x := by
  simp only [digit, Behrend.map_apply,word]
  rw [←Equiv.sum_comp (finProdFinEquiv : Fin r × Fin w ≃ _) (fun i => ((flatten e x i).val)*q^i.val), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [flatten,Equiv.symm_apply_apply]
  change _*q^(j.val+w*i.val) = _
  rw [pow_add,pow_mul]
  ring

omit [Fact q.Prime] in
private theorem flatten_apply {α : Type*} {w r : ℕ} (e : α → Fin w → ZMod q) (x : Fin r → α)
    (i : Fin r) (j : Fin w) : flatten e x (finProdFinEquiv (i,j)) = e (x i) j := by simp [flatten]

/-- The polynomial in each two-digit block is the upper digit minus the square of the lower one. -/
def graphEquations (q r : ℕ) (i : Fin r) : MvPolynomial (Fin (r*2)) (ZMod q) :=
  X (finProdFinEquiv (i,(1:Fin 2))) - X (finProdFinEquiv (i,(0:Fin 2)))^2

private def graphDigits (x : ZMod q) : Fin 2 → ZMod q := ![x,x^2]

private theorem graph_read (x : ZMod q) : digit (graphDigits x)=parabola x := by
  simp [digit, Behrend.map_apply,Fin.sum_univ_two,graphDigits,parabola,mul_comm]

private theorem graph_eq {r : ℕ} (v : Fin (r*2) → ZMod q)
    (hv : v∈atom (graphEquations q r) 0) :
    v=flatten graphDigits (fun i => v (finProdFinEquiv (i,(0:Fin 2)))) := by
  funext j
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [flatten_apply]
  fin_cases j
  · rfl
  · have h := (mem_filter.mp hv).2 i
    simpa [graphEquations,graphDigits,sub_eq_zero] using h

/-- The whole exact simultaneous quadratic fiber in dimension 2r is a cyclic cap. -/
theorem whole_fiber_cyclic (r : ℕ) (mod8 : q%8=5) :
    CyclicCap (q^(r*2)) (fun x : atom (graphEquations q r) 0 => digit x.val) := by
  intro x y z h
  let low (v : atom (graphEquations q r) 0) := fun i => v.val (finProdFinEquiv (i,(0:Fin 2)))
  have coded (v : atom (graphEquations q r) 0) : digit v.val=word (q^2) parabola (low v) := by
    have e : digit v.val=digit (flatten graphDigits (low v)) := congrArg digit (graph_eq v.val v.property)
    simpa only [digit_flatten, graph_read] using e
  have ct := words (p:=q^2) (pow_pos (Fact.out : q.Prime).pos _) (parabola_cap mod8) r
  obtain ⟨a,b⟩ := ct (low x) (low y) (low z) (by
    rw [←pow_mul, Nat.mul_comm 2 r, ←coded, ←coded, ←coded]
    exact h)
  have inj : Function.Injective low := by
    intro u v ev
    apply Subtype.ext
    exact (graph_eq _ u.property).trans ((congrArg (flatten graphDigits) ev).trans (graph_eq _ v.property).symm)
  exact ⟨inj a,inj b⟩

/-- Every cyclic cap gives an ordinary k-progression-free set for all k at least three. -/
theorem image_free {α : Type*} [Fintype α] {p k : ℕ} (hk : 3≤k) (f : α→ℕ) (cap : CyclicCap p f) :
    APFree k (univ.image f) := by
  intro a d hits
  obtain ⟨x,_,hx⟩ := mem_image.mp (hits 0 (by omega))
  obtain ⟨y,_,hy⟩ := mem_image.mp (hits 1 (by omega))
  obtain ⟨z,_,hz⟩ := mem_image.mp (hits 2 (by omega))
  obtain ⟨xy,_⟩ := cap x y z (by rw [hx,hy,hz]; push_cast; refine ⟨0,?_⟩; ring)
  rw [xy] at hx
  omega

/-- The graph in each block of three digits is z=x²−νy². -/
def surfaceEquations {q : ℕ} (ν : ZMod q) (r : ℕ) (i : Fin r) : MvPolynomial (Fin (r*3)) (ZMod q) :=
  X (finProdFinEquiv (i,(2:Fin 3))) -
    (X (finProdFinEquiv (i,(0:Fin 3)))^2-C ν*X (finProdFinEquiv (i,(1:Fin 3)))^2)

private def surfaceDigits (ν : ZMod q) (x : ZMod q × ZMod q) : Fin 3 → ZMod q :=
  ![x.1,x.2,form ν x.1 x.2]

private def halfPair (x : Half q × Half q) : ZMod q × ZMod q := (embed x.1,embed x.2)

private theorem surface_read (ν : ZMod q) (x : Half q × Half q) :
    digit (surfaceDigits ν (halfPair x))=restrictedBlock ν x := by
  simp [digit, Behrend.map_apply, Fin.sum_univ_three,surfaceDigits,halfPair,restrictedBlock,embed_val]
  ring

private def surfaceIndex (ν : ZMod q) (r : ℕ) (x : Fin r → ZMod q × ZMod q) := flatten (surfaceDigits ν) x

private theorem surfaceIndex_inj (ν : ZMod q) (r : ℕ) : Function.Injective (surfaceIndex ν r) := by
  intro x y h
  funext i
  exact Prod.ext (by simpa [surfaceIndex,surfaceDigits,flatten_apply] using congrFun h (finProdFinEquiv (i,(0:Fin 3))))
    (by simpa [surfaceIndex,surfaceDigits,flatten_apply] using congrFun h (finProdFinEquiv (i,(1:Fin 3))))

private theorem surface_set (ν : ZMod q) (r : ℕ) :
    atom (surfaceEquations ν r) 0 = univ.image (surfaceIndex ν r) := by
  classical
  ext v
  constructor
  · intro hv
    let input (i : Fin r) := (v (finProdFinEquiv (i,(0:Fin 3))), v (finProdFinEquiv (i,(1:Fin 3))))
    refine mem_image.mpr ⟨input, mem_univ _, ?_⟩
    funext h
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective h
    change flatten (surfaceDigits ν) input (finProdFinEquiv (i,j))=v (finProdFinEquiv (i,j))
    rw [flatten_apply]
    fin_cases j
    · rfl
    · rfl
    · have h := (mem_filter.mp hv).2 i
      simp [surfaceEquations,sub_eq_zero] at h
      exact h.symm
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    simp [surfaceEquations,surfaceIndex,flatten_apply,surfaceDigits,form]

/-- At rank r in dimension 3r, a genuine quadratic fiber of size q^(2r) contains an
integer cap of relative density at least 4^(-r), uniformly over all odd prime alphabets. -/
theorem surface_obstruction (r k : ℕ) (hk : 3≤k) (odd : q≠2) :
    ∃ (P : Fin r → MvPolynomial (Fin (r*3)) (ZMod q)) (A : Finset ℕ),
      (∀ i, (P i).totalDegree ≤ 2) ∧ APFree k A ∧ (atom P 0).card = q^(2*r) ∧
        (atom P 0).card ≤ 4^r*((atom P 0).filter (fun x => digit x∈A)).card := by
  classical
  obtain ⟨ν,non⟩ := FiniteField.exists_nonsquare (F:=ZMod q) (by simpa only [ZMod.ringChar_zmod_n] using odd)
  let v (u : Fin r → Half q × Half q) := surfaceIndex ν r (fun i => halfPair (u i))
  let read (u : Fin r → Half q × Half q) := word (q^3) (restrictedBlock ν) u
  have code (u) : digit (v u)=read u := by
    simp only [read,v,surfaceIndex,digit_flatten,word,surface_read]
  have inj : Function.Injective v := by
    intro u w h
    have e := surfaceIndex_inj ν r h
    funext j
    have f := congrFun e j
    exact Prod.ext (embed_injective (congrArg Prod.fst f)) (embed_injective (congrArg Prod.snd f))
  let A := univ.image read
  have base := surface_cap ν non odd
  have cap : CyclicCap ((q^3)^r) read := words (pow_pos (Fact.out : q.Prime).pos _) base r
  let X := atom (surfaceEquations ν r) 0
  have mass : X.card=q^(2*r) := by
    simp [X,surface_set,card_image_of_injective _ (surfaceIndex_inj ν r),Fintype.card_prod]
    rw [pow_mul,pow_two]
  have sub : univ.image v ⊆ X.filter (fun x => digit x∈A) := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨?_,by rw [code]; exact mem_image_of_mem _ (mem_univ _)⟩
    rw [show X=univ.image (surfaceIndex ν r) from surface_set ν r]
    exact mem_image_of_mem _ (mem_univ _)
  refine ⟨surfaceEquations ν r,A,fun i=>?_,image_free hk read cap,mass,?_⟩
  · apply (totalDegree_sub _ _).trans
    apply max_le (by simp)
    apply (totalDegree_sub _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by simp)
  · have size := card_le_card sub
    rw [card_image_of_injective _ inj] at size
    have card : ((q+1)/2*((q+1)/2))^r ≤ (X.filter (fun x => digit x∈A)).card := by
      simpa [Half,Fintype.card_prod] using size
    change X.card ≤ _
    rw [mass,pow_mul]
    have d : q≤2*((q+1)/2) := by omega
    have hsq : q^2 ≤ 4*(((q+1)/2)*((q+1)/2)) := by nlinarith [Nat.mul_le_mul d d]
    calc
      _ ≤ _ := Nat.pow_le_pow_left hsq r
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ card

end Erdos142QuadraticObstructions
